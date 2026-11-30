(* cvc5_backend.ml — see cvc5_backend.mli. *)

open Cvc5

(* ===== SMT-LIB2 reading =====
   The bindings build terms through the API only (there is no text parser), so the
   query text is read here: the fragment the query builder emits — declare-sort /
   declare-const / declare-fun / assert over the core, Int/Real/String literals,
   arithmetic and quantifiers. Anything outside it is an error, not a silent
   misreading. *)

type sexp = Atom of string | Str of string | List of sexp list

exception Parse_error of string

let parse_sexps (src : string) : sexp list =
  let n = String.length src in
  let pos = ref 0 in
  let peek () = if !pos < n then Some src.[!pos] else None in
  let rec skip () =
    match peek () with
    | Some (' ' | '\t' | '\n' | '\r') -> incr pos; skip ()
    | Some ';' ->
      while !pos < n && src.[!pos] <> '\n' do incr pos done;
      skip ()
    | _ -> ()
  in
  let rec sexp () =
    skip ();
    match peek () with
    | None -> raise (Parse_error "unexpected end of input")
    | Some '(' ->
      incr pos;
      let items = ref [] in
      let rec loop () =
        skip ();
        match peek () with
        | Some ')' -> incr pos
        | None -> raise (Parse_error "unclosed (")
        | _ -> items := sexp () :: !items; loop ()
      in
      loop ();
      List (List.rev !items)
    | Some ')' -> raise (Parse_error "unexpected )")
    | Some '"' ->
      (* string literal; "" is an escaped quote *)
      incr pos;
      let b = Buffer.create 16 in
      let rec loop () =
        if !pos >= n then raise (Parse_error "unclosed string literal")
        else if src.[!pos] = '"' then
          if !pos + 1 < n && src.[!pos + 1] = '"' then (Buffer.add_char b '"'; pos := !pos + 2; loop ())
          else incr pos
        else (Buffer.add_char b src.[!pos]; incr pos; loop ())
      in
      loop ();
      Str (Buffer.contents b)
    | Some '|' ->
      incr pos;
      let start = !pos in
      while !pos < n && src.[!pos] <> '|' do incr pos done;
      if !pos >= n then raise (Parse_error "unclosed |symbol|");
      let s = String.sub src start (!pos - start) in
      incr pos;
      Atom s
    | Some _ ->
      let start = !pos in
      let stop c = c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '(' || c = ')' || c = ';' || c = '"' in
      while !pos < n && not (stop src.[!pos]) do incr pos done;
      Atom (String.sub src start (!pos - start))
  in
  let out = ref [] in
  let rec top () =
    skip ();
    if !pos < n then (out := sexp () :: !out; top ())
  in
  top ();
  List.rev !out

let is_numeral s = s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s
let is_decimal s =
  match String.index_opt s '.' with
  | Some i -> is_numeral (String.sub s 0 i) && is_numeral (String.sub s (i + 1) (String.length s - i - 1))
  | None -> false

(* The declarations a query makes, in order, so a model can be read back. Sort names
   are kept beside the sorts because the binding's [Sort.to_string] is unsafe: its stub
   leaves through a plain [return] after [CAMLparam], so the GC later scans a dead stack
   frame as roots and corrupts the heap ("allocation failure during minor GC"). The
   backend never calls it. *)
type decls = {
  sorts : (string, Sort.sort) Hashtbl.t;
  mutable sort_order : string list;              (* uninterpreted sorts, declaration order *)
  syms : (string, Term.term * string list * string) Hashtbl.t;  (* symbol, domain/codomain sort names *)
  mutable sym_order : string list;               (* constants and functions, declaration order *)
}

(* Assert the query's formulas into [solver], recording its declarations. *)
let load (tm : TermManager.tm) (solver : Solver.solver) (query : string) : decls =
  let d = { sorts = Hashtbl.create 16; sort_order = []; syms = Hashtbl.create 64; sym_order = [] } in
  List.iter (fun (n, s) -> Hashtbl.replace d.sorts n s)
    [ ("Bool", Sort.mk_bool_sort tm); ("Int", Sort.mk_int_sort tm);
      ("Real", Sort.mk_real_sort tm); ("String", Sort.mk_string_sort tm) ];
  let sort_name = function
    | Atom s when Hashtbl.mem d.sorts s -> s
    | Atom s -> raise (Parse_error ("unknown sort " ^ s))
    | _ -> raise (Parse_error "unsupported sort expression")
  in
  let sort_of e = Hashtbl.find d.sorts (sort_name e) in
  let declare name doms codom =
    let t = Solver.declare_fun solver name
        (Array.of_list (List.map (Hashtbl.find d.sorts) doms)) (Hashtbl.find d.sorts codom) in
    Hashtbl.replace d.syms name (t, doms, codom);
    d.sym_order <- d.sym_order @ [ name ]
  in
  let mk k args = Term.mk_term tm k (Array.of_list args) in
  let rec term (bound : (string * Term.term) list) (e : sexp) : Term.term =
    match e with
    | Atom "true" -> Term.mk_true tm
    | Atom "false" -> Term.mk_false tm
    | Atom s when is_numeral s -> Term.mk_int tm (int_of_string s)
    | Atom s when is_decimal s -> Term.mk_real_s tm s
    | Atom s ->
      (match List.assoc_opt s bound with
       | Some v -> v
       | None ->
         match Hashtbl.find_opt d.syms s with
         | Some (t, [], _) -> t
         | Some _ -> raise (Parse_error ("function symbol used as a constant: " ^ s))
         | None -> raise (Parse_error ("unknown symbol " ^ s)))
    | Str s -> Term.mk_string tm ~useEscSequences:false s
    | List [] -> raise (Parse_error "empty application")
    | List (Atom ("forall" | "exists" as q) :: List binders :: [ body ]) ->
      let vars =
        List.map
          (function
            | List [ Atom v; srt ] -> (v, Term.mk_var_s tm (sort_of srt) v)
            | _ -> raise (Parse_error "malformed quantifier binder"))
          binders
      in
      let body = term (List.rev_append vars bound) body in
      mk (if q = "forall" then Kind.Forall else Kind.Exists)
        [ mk Kind.Variable_list (List.map snd vars); body ]
    | List (Atom "!" :: t :: _) -> term bound t           (* annotations: drop them *)
    | List (Atom op :: args) ->
      let args = List.map (term bound) args in
      (match op, args with
       | "-", [ a ] -> mk Kind.Neg [ a ]
       | _ ->
         let kind = match op with
           | "and" -> Some Kind.And | "or" -> Some Kind.Or | "not" -> Some Kind.Not
           | "=>" -> Some Kind.Implies | "=" -> Some Kind.Equal | "distinct" -> Some Kind.Distinct
           | "ite" -> Some Kind.Ite
           | "+" -> Some Kind.Add | "-" -> Some Kind.Sub | "*" -> Some Kind.Mult
           | "div" -> Some Kind.Ints_division | "mod" -> Some Kind.Ints_modulus
           | "/" -> Some Kind.Division
           | "<" -> Some Kind.Lt | "<=" -> Some Kind.Leq | ">" -> Some Kind.Gt | ">=" -> Some Kind.Geq
           | _ -> None
         in
         match kind with
         | Some k -> mk k args
         | None ->
           match Hashtbl.find_opt d.syms op with
           | Some (f, _ :: _, _) -> mk Kind.Apply_uf (f :: args)
           | Some _ -> raise (Parse_error ("constant applied to arguments: " ^ op))
           | None -> raise (Parse_error ("unknown function " ^ op)))
    | List _ -> raise (Parse_error "unsupported application head")
  in
  List.iter
    (function
      | List [ Atom "declare-sort"; Atom s; Atom "0" ] ->
        Hashtbl.replace d.sorts s (Sort.mk_uninterpreted_sort tm s);
        d.sort_order <- d.sort_order @ [ s ]
      | List [ Atom "declare-const"; Atom c; srt ] -> declare c [] (sort_name srt)
      | List [ Atom "declare-fun"; Atom f; List doms; codom ] ->
        declare f (List.map sort_name doms) (sort_name codom)
      | List [ Atom "assert"; t ] -> Solver.assert_formula solver (term [] t)
      | List (Atom ("set-logic" | "set-info" | "check-sat" | "get-model" | "get-info" | "exit") :: _) -> ()
      | List [ Atom "set-option"; Atom k; Atom v ] when String.length k > 1 && k.[0] = ':' ->
        Solver.set_option solver (String.sub k 1 (String.length k - 1)) v
      | List (Atom c :: _) -> raise (Parse_error ("unsupported command " ^ c))
      | _ -> raise (Parse_error "malformed command"))
    (parse_sexps query);
  d

(* ===== the model ===== *)

let smodel_of (tm : TermManager.tm) (solver : Solver.solver) (d : decls) : Smodel.t =
  let terms : (string, Term.term) Hashtbl.t = Hashtbl.create 64 in
  (* per-sort display tags, numbered in the order the model lists the elements *)
  let tags : (string, string) Hashtbl.t = Hashtbl.create 64 in
  let universes : (string, Smodel.elem list) Hashtbl.t = Hashtbl.create 16 in
  (* [sort]: the value's sort name, known from the declaration it came through *)
  let elem ~(sort : string) (t : Term.term) : Smodel.elem =
    let key = Term.to_string t in
    Hashtbl.replace terms key t;
    { key; sort; text = key; tag = Option.value ~default:key (Hashtbl.find_opt tags key) }
  in
  let universe name =
    match Hashtbl.find_opt universes name with
    | Some es -> es
    | None ->
      let es =
        match Hashtbl.find_opt d.sorts name with
        | None -> []
        | Some srt ->
          let label =
            if String.length name > 3 && String.sub name 0 3 = "UI_"
            then String.sub name 3 (String.length name - 3) else name in
          Array.to_list (Solver.get_model_domain_elements solver srt)
          |> List.mapi (fun i t ->
              Hashtbl.replace tags (Term.to_string t) (Printf.sprintf "%s!%d" label i);
              elem ~sort:name t)
      in
      Hashtbl.replace universes name es;
      es
  in
  (* number every sort's elements first, so values read below carry their tags *)
  List.iter (fun s -> ignore (universe s)) d.sort_order;
  let consts =
    List.filter_map
      (fun name -> match Hashtbl.find_opt d.syms name with
         | Some (t, [], codom) -> Some (name, elem ~sort:codom (Solver.get_value solver t))
         | _ -> None)
      d.sym_order
  in
  let funcs =
    List.filter_map
      (fun name -> match Hashtbl.find_opt d.syms name with
         | Some (_, (_ :: _ as doms), _) -> Some (name, doms)
         | _ -> None)
      d.sym_order
  in
  let eval name (args : Smodel.elem list) =
    match Hashtbl.find_opt d.syms name with
    | Some (f, _ :: _, codom) ->
      let args = List.filter_map (fun (a : Smodel.elem) -> Hashtbl.find_opt terms a.key) args in
      let app = Term.mk_term tm Kind.Apply_uf (Array.of_list (f :: args)) in
      Some (elem ~sort:codom (Solver.get_value solver app))
    | _ -> None
  in
  { Smodel.sorts = d.sort_order; universe; consts; funcs; eval }

(* ===== one cvc5 run ===== *)

(* Solve [query] with cvc5 under [options] (extra solver options, name/value). *)
let solve ~(timeout_ms : int) ~(to_cex : Smodel.t -> Cex.t) (options : (string * string) list)
    (query : string) : Answer.t =
  let tm = TermManager.mk_tm () in
  (* The binding constructs the C++ TermManager *inside* its OCaml custom block, and a
     small block is born in the minor heap and copied to the major heap by the next
     minor collection. The solver keeps the address it was created with, so a sort or
     term made after that move "is not associated with the term manager of this
     solver" (an Invalid_argument from declare_fun). Promoting the block now, before
     anything takes its address, pins it: OCaml 5's major heap does not move blocks
     unless Gc.compact is called. *)
  Gc.minor ();
  let solver = Solver.mk_solver ~logic:"ALL" tm in
  try
    Solver.set_option solver "produce-models" "true";
    Solver.set_option solver "tlimit-per" (string_of_int timeout_ms);
    List.iter (fun (k, v) -> Solver.set_option solver k v) options;
    let d = load tm solver query in
    let r = Solver.check_sat solver in
    if Result.is_unsat r then Answer.Unsat
    else if Result.is_sat r then Answer.Sat (to_cex (smodel_of tm solver d))
    else Answer.Unknown
  with
  | Parse_error msg -> Answer.Error ("cvc5 backend: cannot read the query: " ^ msg)
  | e -> Answer.Error ("cvc5: " ^ Printexc.to_string e)

(* ===== racing configurations in child processes ===== *)

(* Run each attempt in a forked child and return the first [Sat]/[Unsat]; if none
   gives one, [Unknown] (or the first [Error] when every attempt failed). A child
   sends its [Answer.t] (plain data: the counterexample is already built) back over a
   pipe, so no solver object crosses the process boundary. The losers are killed.
   [deadline_s] bounds the wait in case a child overruns its own time limit. *)
let race ~(deadline_s : float) (attempts : (unit -> Answer.t) list) : Answer.t =
  let children =
    List.map
      (fun attempt ->
         let rd, wr = Unix.pipe ~cloexec:true () in
         match Unix.fork () with
         | 0 ->
           Unix.close rd;
           let a = try attempt () with e -> Answer.Error ("cvc5: " ^ Printexc.to_string e) in
           let msg = Marshal.to_bytes (a : Answer.t) [] in
           let rec send off =
             if off < Bytes.length msg then send (off + Unix.write wr msg off (Bytes.length msg - off))
           in
           (try send 0 with _ -> ());
           Unix._exit 0
         | pid -> Unix.close wr; (pid, rd))
      attempts
  in
  let read_all fd =
    let b = Buffer.create 4096 and chunk = Bytes.create 65536 in
    let rec loop () =
      match Unix.read fd chunk 0 (Bytes.length chunk) with
      | 0 -> ()
      | k -> Buffer.add_subbytes b chunk 0 k; loop ()
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> loop ()
    in
    loop ();
    Buffer.contents b
  in
  let finish pending =
    List.iter (fun (pid, fd) ->
        (try Unix.kill pid Sys.sigkill with _ -> ());
        (try Unix.close fd with _ -> ())) pending;
    List.iter (fun (pid, _) -> try ignore (Unix.waitpid [] pid) with _ -> ()) children
  in
  let start = Unix.gettimeofday () in
  (* [unknown]: some attempt gave up; [error]: the first attempt that failed *)
  let rec wait pending ~unknown ~error =
    let give_up () =
      finish pending;
      if unknown then Answer.Unknown
      else match error with Some e -> e | None -> Answer.Unknown
    in
    if pending = [] then give_up ()
    else
      let left = deadline_s -. (Unix.gettimeofday () -. start) in
      if left <= 0. then (finish pending; Answer.Unknown)
      else
        match Unix.select (List.map snd pending) [] [] left with
        | exception Unix.Unix_error (Unix.EINTR, _, _) -> wait pending ~unknown ~error
        | [], _, _ -> (finish pending; Answer.Unknown)
        | fd :: _, _, _ ->
          let data = read_all fd in
          Unix.close fd;
          let pending = List.filter (fun (_, f) -> f <> fd) pending in
          let a : Answer.t =
            if data = "" then Answer.Error "cvc5 process ended without an answer"
            else Marshal.from_string data 0
          in
          match a with
          | Answer.Sat _ | Answer.Unsat -> finish pending; a
          | Answer.Unknown -> wait pending ~unknown:true ~error
          | Answer.Error _ ->
            wait pending ~unknown ~error:(if error = None then Some a else error)
  in
  wait children ~unknown:false ~error:None

let run ~(timeout_ms : int) ~(to_cex : Smodel.t -> Cex.t) (query : string) : Answer.t =
  (* Two cvc5 configurations, raced:
     - [mbqi] (model-based quantifier instantiation): proves [unsat] queries, and finds
       countermodels even when a quantifier ranges over an interpreted sort such as
       String, where finite model finding must report "incomplete";
     - [finite-model-find]: builds a finite model for the uninterpreted sorts, often
       several times faster than [mbqi] when no quantifier ranges over a theory sort.
     cvc5's default mode (E-matching) only ever proves [unsat] here, and [mbqi] covers
     those, so it is not raced. Measured on the test suite: the same verdicts as Z3
     (262 verified / 44 failed / 2 unknown / 2 errors of 310 VCs) where default+fmf
     missed a countermodel over String and default+mbqi lost a proof. *)
  race ~deadline_s:(float_of_int timeout_ms /. 1000. +. 5.)
    [ (fun () -> solve ~timeout_ms ~to_cex [ ("mbqi", "true") ] query);
      (fun () -> solve ~timeout_ms ~to_cex [ ("finite-model-find", "true") ] query) ]
