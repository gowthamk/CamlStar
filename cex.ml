(* cex.ml — see cex.mli. *)

open Ast

type value =
  | Scalar  of string
  | SetOf   of value list
  | Entries of (value list * value) list

type t = (string * value) list

(* ===== small string helpers ===== *)

let starts_with pre s =
  String.length s >= String.length pre && String.sub s 0 (String.length pre) = pre

(* SMT quoted symbols come back either as [i'] or [|i'|] depending on Z3; normalise
   so the naming's symbol and the model's symbol compare equal. *)
let unquote (s : string) : string =
  let n = String.length s in
  if n >= 2 && s.[0] = '|' && s.[n - 1] = '|' then String.sub s 1 (n - 2) else s

(* [(- 2)] -> [-2] for numeric literals; leave everything else as-is *)
let clean_lit (s : string) : string =
  let n = String.length s in
  if n > 4 && String.sub s 0 3 = "(- " && s.[n - 1] = ')'
  then "-" ^ String.trim (String.sub s 3 (n - 4))
  else s

let ends_rel s =
  let n = String.length s in n >= 4 && String.sub s (n - 4) 4 = "_rel"

(* ===== sort classification ===== *)

let is_ui_sort (s : string) : bool = starts_with "UI_" s
let sort_label (s : string) : string =        (* "UI_nat" -> "nat" *)
  if starts_with "UI_" s then String.sub s 3 (String.length s - 3) else s

let is_builtin_sort_name = function
  | "Int" | "Bool" | "Real" | "String" -> true | _ -> false

(* all combinations picking one element from each list, in order *)
let rec cartesian = function
  | [] -> [ [] ]
  | xs :: rest ->
    let tails = cartesian rest in
    List.concat_map (fun x -> List.map (fun t -> x :: t) tails) xs

(* ===== reconstruction ===== *)

let of_model (m : modul) (vc : Vc.t) (naming : Smtlib.naming) (model : Smodel.t) : t =
  let open Smodel in
  (* SMT const name -> source name, for every 0-ary constructor of the module *)
  let nullary : (string, string) Hashtbl.t = Hashtbl.create 16 in
  List.iter
    (fun se -> match se.sig_el with
       | Sig_inductive ind ->
         List.iter
           (fun dc -> match dc.dc_typ.ts_typ with
              | T_refine _ -> Hashtbl.replace nullary (Smtlib.sanitize dc.dc_name.bname) dc.dc_name.bname
              | T_arrow _ -> ())
           ind.ind_ctors
       | _ -> ())
    m.mod_decls;

  (* element display table, keyed by the element's identity. 0-ary constructor
     elements win their source name; the rest get the backend's per-sort tag. *)
  let elem_tbl : (string, string) Hashtbl.t = Hashtbl.create 64 in
  List.iter
    (fun (name, e) ->
       match Hashtbl.find_opt nullary name with
       | Some src -> Hashtbl.replace elem_tbl e.key src
       | None -> ())
    model.consts;
  List.iter
    (fun srt ->
       if is_ui_sort srt then
         List.iter
           (fun e -> if not (Hashtbl.mem elem_tbl e.key) then Hashtbl.replace elem_tbl e.key e.tag)
           (model.universe srt))
    model.sorts;

  let render (e : elem) : value =
    if is_builtin_sort_name e.sort then Scalar (clean_lit e.text)
    else if e.sort = "Unit" then Scalar "()"
    else Scalar (match Hashtbl.find_opt elem_tbl e.key with Some d -> d | None -> e.tag)
  in

  (* section 1: sort universes *)
  let universes =
    List.filter_map
      (fun srt ->
         if is_ui_sort srt then Some (sort_label srt, SetOf (List.map render (model.universe srt)))
         else None)
      model.sorts
  in

  (* section 2: source program variables (vc.scope is pre-skolem: program vars only) *)
  let const_val : (string, elem) Hashtbl.t = Hashtbl.create 32 in
  List.iter (fun (name, e) -> Hashtbl.replace const_val name e) model.consts;
  let display = Vc.display_names vc in        (* the names the hypotheses print *)
  let progvars =
    List.filter_map
      (fun (v, b) ->
         if b = B_unit then None
         else match Hashtbl.find_opt const_val (unquote (Smtlib.smt_var naming v)) with
           | Some e -> Some (display v, render e)
           | None -> None)
      vc.Vc.scope
  in

  (* section 3: function maps (each f_rel under source name f).
     A solver may hand back a relation's interpretation as a formula rather than a
     finite entry table, so rather than reading entries we enumerate the (finite)
     argument space over the sort universes and evaluate the relation at each point.
     This is correct regardless of how the solver chose to present the interpretation.
     A relation is skipped unless every column is a finite uninterpreted sort (so
     Int-domain or Unit-valued relations, whose maps are not finite/informative, are
     omitted). *)
  let univ_of (srt : string) : elem list option =
    if is_ui_sort srt then Some (model.universe srt) else None
  in
  let bool_fns = List.map Smtlib.sanitize (Axioms.bool_fn_names m) in
  let funcs =
    List.filter_map
      (fun (raw, doms) ->
         let col_univs = List.map univ_of doms in
         if doms = [] || List.mem None col_univs then None   (* need finite (UI) columns *)
         else
           let univs = List.map (function Some u -> u | None -> []) col_univs in
           if ends_rel raw then
             (* data relation f_rel(args, result): keep the true tuples, last column is
                the result *)
             (if List.length doms < 2 then None
              else
                let entries =
                  List.filter_map
                    (fun tup ->
                       match model.eval raw tup with
                       | Some e when e.text = "true" ->
                         (match List.rev tup with
                          | result :: rev_key -> Some (List.rev_map render rev_key, render result)
                          | [] -> None)
                       | _ -> None)
                    (cartesian univs)
                in
                if entries = [] then None
                else Some (String.sub raw 0 (String.length raw - 4), Entries entries))
           else if List.mem raw bool_fns then
             (* bool predicate f(args): key is the argument tuple, value is the
                evaluated boolean f(args) *)
             let entries =
               List.filter_map
                 (fun tup ->
                    match model.eval raw tup with
                    | Some e -> Some (List.map render tup, render e)
                    | None -> None)
                 (cartesian univs)
             in
             if entries = [] then None else Some (raw, Entries entries)
           else None)
      model.funcs
  in
  universes @ progvars @ funcs

(* ===== JSON ===== *)

let escape (s : string) : string =
  let b = Buffer.create (String.length s + 2) in
  String.iter
    (fun c -> match c with
       | '"' -> Buffer.add_string b "\\\""
       | '\\' -> Buffer.add_string b "\\\\"
       | '\n' -> Buffer.add_string b "\\n"
       | c -> Buffer.add_char b c)
    s;
  Buffer.contents b

(* keys are always scalars; render a tuple as "(a, b)" and a singleton as "a" *)
let key_string (k : value list) : string =
  let part = function Scalar s -> s | _ -> "?" in
  match k with
  | [ x ] -> part x
  | xs -> "(" ^ String.concat ", " (List.map part xs) ^ ")"

let rec json_of_value (indent : int) (v : value) : string =
  let pad n = String.make n ' ' in
  match v with
  | Scalar s -> "" ^ escape s ^ ""
  | SetOf vs -> "[" ^ String.concat ", " (List.map (json_of_value indent) vs) ^ "]"
  | Entries [] -> "{}"
  | Entries es ->
    let items =
      List.map
        (fun (k, v) ->
           Printf.sprintf "%s%s ↦ %s" (pad (indent + 2)) (escape (key_string k)) (json_of_value (indent + 2) v))
        es
    in
    "{\n" ^ String.concat ",\n" items ^ "\n" ^ pad indent ^ "}"

let to_json (c : t) : string =
  if c = [] then "{}"
  else
    let items =
      List.map (fun (label, v) -> Printf.sprintf "    %s: %s" (escape label) (json_of_value 4 v)) c
    in
      String.concat ",    \n" items
