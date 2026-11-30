(* vc.ml — see vc.mli. Type definitions plus a debug printer; building and solving
   VCs lives in later modules (the checker and the SMT backend). *)

type decl =
  | Dec_sort of Ast.lid
  | Dec_fun  of Ast.lid * Ast.base_typ list * Ast.base_typ

type t = {
  decls  : decl list;
  axioms : Ast.term list;
  scope  : (Ast.var * Ast.base_typ) list;
  hyps   : Ast.term list;
  goal   : Ast.term;
  instantiations : Ast.term list;
  range  : Ast.range;
  reason : string;
  as_written : (Ast.term * Ast.term) list;
  goal_as_written : Ast.term option;
}

let lid_str (l : Ast.lid) = String.concat "." (l.Ast.ns @ [ l.Ast.bname ])

(* Render a sort by reusing the Ast type printer (which resugars {v:B|true} ⇒ B). *)
let sort_str (b : Ast.base_typ) = Ast.string_of_typ (Ast.mk_base b)

let string_of_decl = function
  | Dec_sort l -> Printf.sprintf "sort %s" (lid_str l)
  | Dec_fun (l, args, res) ->
    let dom = match args with
      | [] -> "()"
      | _ -> String.concat " * " (List.map sort_str args)
    in
    Printf.sprintf "fun  %s : %s -> %s" (lid_str l) dom (sort_str res)

(* Display names for a VC's variables: the first scope variable with a given source
   name keeps it, and each later one with the same name gets `#2`, `#3`, … in scope
   order (`#` cannot occur in an identifier, so the result never coincides with a real
   name). Scope order is binding order, so a lemma's parameters stay bare and the
   variables the checker introduces later are the ones suffixed. Skolemization only
   appends to the scope, so the table for the solved query agrees with this one on
   every variable shown here. Variables outside the scope (bound ones) keep their
   source name. *)
let display_names (v : t) : Ast.var -> string =
  let tbl : (int, string) Hashtbl.t = Hashtbl.create 16 in
  let count : (string, int) Hashtbl.t = Hashtbl.create 16 in
  List.iter
    (fun ((x : Ast.var), _) ->
      if not (Hashtbl.mem tbl x.vid) then begin
        let n = 1 + Option.value ~default:0 (Hashtbl.find_opt count x.vname) in
        Hashtbl.replace count x.vname n;
        Hashtbl.replace tbl x.vid (if n = 1 then x.vname else Printf.sprintf "%s#%d" x.vname n)
      end)
    v.scope;
  fun x -> match Hashtbl.find_opt tbl x.Ast.vid with Some s -> s | None -> x.Ast.vname

let string_of_t (v : t) : string =
  let names = display_names v in
  Ast.with_var_display names @@ fun () ->
  let buf = Buffer.create 256 in
  let line s = Buffer.add_string buf s; Buffer.add_char buf '\n' in
  line (Printf.sprintf "(* VC: %s  @ %s *)" v.reason (Ast.string_of_range v.range));
  List.iter (fun d -> line ("  decl  " ^ string_of_decl d)) v.decls;
  List.iter (fun a -> line ("  axiom " ^ Ast.string_of_term a)) v.axioms;
  List.iter
    (fun (x, s) -> line (Printf.sprintf "  var   %s : %s" (names x) (sort_str s)))
    v.scope;
  List.iter (fun h -> line ("  hyp   " ^ Ast.string_of_term h)) v.hyps;
  List.iter (fun e -> line ("  inst  " ^ Ast.string_of_term e)) v.instantiations;
  line ("  ⊢     " ^ Ast.string_of_term v.goal);
  Buffer.contents buf
