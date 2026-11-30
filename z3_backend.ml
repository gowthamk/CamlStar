(* z3_backend.ml — see z3_backend.mli. *)

module M   = Z3.Model
module FD  = Z3.FuncDecl
module E   = Z3.Expr
module Srt = Z3.Sort
module Sym = Z3.Symbol

let starts_with pre s =
  String.length s >= String.length pre && String.sub s 0 (String.length pre) = pre

(* a Z3 universe element name -> a per-sort tag: [UI_nat!val!1] -> [nat!1] *)
let elem_tag (z3name : string) : string =
  let s = if starts_with "UI_" z3name then String.sub z3name 3 (String.length z3name - 3) else z3name in
  match String.split_on_char '!' s with
  | [ name; "val"; idx ] -> name ^ "!" ^ idx
  | _ -> s

(* The Z3 model as an [Smodel.t]. Element keys are [Expr.to_string] (Z3 prints universe
   elements as stable, unique names); [exprs] remembers each element's expression so
   [eval] can apply a function symbol to elements. *)
let smodel_of (ctx : Z3.context) (model : M.model) : Smodel.t =
  let exprs : (string, E.expr) Hashtbl.t = Hashtbl.create 64 in
  let elem (e : E.expr) : Smodel.elem =
    let key = E.to_string e in
    Hashtbl.replace exprs key e;
    { key; sort = Srt.to_string (E.get_sort e); text = key; tag = elem_tag key }
  in
  let sorts = M.get_sorts model in
  let universe name =
    match List.find_opt (fun s -> Srt.to_string s = name) sorts with
    | Some s -> List.map elem (M.sort_universe model s)
    | None -> []
  in
  let name_of decl = Cex.unquote (Sym.to_string (FD.get_name decl)) in
  let consts =
    List.filter_map
      (fun decl -> match M.get_const_interp model decl with
         | Some e -> Some (name_of decl, elem e)
         | None -> None)
      (M.get_const_decls model)
  in
  let decls : (string, FD.func_decl) Hashtbl.t = Hashtbl.create 32 in
  let funcs =
    List.map
      (fun decl ->
         let n = name_of decl in
         Hashtbl.replace decls n decl;
         (n, List.map Srt.to_string (FD.get_domain decl)))
      (M.get_func_decls model)
  in
  let eval name args =
    match Hashtbl.find_opt decls name with
    | None -> None
    | Some decl ->
      let args = List.filter_map (fun (a : Smodel.elem) -> Hashtbl.find_opt exprs a.key) args in
      (match M.eval model (E.mk_app ctx decl args) true with
       | Some e -> Some (elem e)
       | None -> None)
  in
  { Smodel.sorts = List.map Srt.to_string sorts; universe; consts; funcs; eval }

let run ~(timeout_ms : int) ~(to_cex : Smodel.t -> Cex.t) (query : string) : Answer.t =
  (* A fresh context per VC: each query redeclares its own sorts/relations/consts, so
     an isolated context avoids cross-VC symbol clashes.

     [timeout] matters because the EPR argument only bounds queries whose sorts are
     uninterpreted: a definitional axiom with no constructor pattern on its argument
     triggers on every term of its sort, so instantiating more terms can make a single
     query blow up in E-matching. Without a timeout the tool would simply hang; with one,
     such a query reports [unknown] and we move on. *)
  let ctx = Z3.mk_context [ ("model", "true"); ("timeout", string_of_int timeout_ms) ] in
  try
    (* [parse_smtlib2_string] processes the declarations and returns the assertions
       as an AST vector; it does not execute [(check-sat)] — we drive that ourselves.
       All symbols are declared inline in [query], so the four decl/sort arrays are
       empty. *)
    let asts = Z3.SMT.parse_smtlib2_string ctx query [] [] [] [] in
    let exprs = Z3.AST.ASTVector.to_expr_list asts in
    (* Race two configurations of the [smt] tactic on two threads with [par-or]; the
       first to answer wins, and its model is the one returned:
       - MBQI only (E-matching off): finds countermodels fast. With E-matching on, the
         search between MBQI rounds churns through matches of the definitional axioms
         against relation atoms, and a [sat] query that MBQI alone answers in under a
         second can time out.
       - Z3's default (E-matching + MBQI): needed for most [unsat] proofs, which rely on
         E-matching over the functionality/injectivity axioms; MBQI alone times out on
         them.
       Measured on the test suite plus a development-state compiler proof: no verdict
       lost, and countermodels instead of timeouts during development (see
       caml-star-z3-findings.md). The E-matching switch must be set through the tactic's
       params: [Solver.set_parameters] on an incremental solver silently ignores it. *)
    let smt = Z3.Tactic.mk_tactic ctx "smt" in
    let no_ematching = Z3.Params.mk_params ctx in
    Z3.Params.add_bool no_ematching (Z3.Symbol.mk_string ctx "ematching") false;
    let mbqi_only = Z3.Tactic.using_params ctx smt no_ematching in
    let solver = Z3.Solver.mk_solver_t ctx (Z3.Tactic.par_or ctx [ mbqi_only; smt ]) in
    Z3.Solver.add solver exprs;
    match Z3.Solver.check solver [] with
    | Z3.Solver.UNSATISFIABLE -> Answer.Unsat
    | Z3.Solver.SATISFIABLE ->
      (match Z3.Solver.get_model solver with
       | Some m -> Answer.Sat (to_cex (smodel_of ctx m))
       | None -> Answer.Error "solver returned sat but produced no model")
    | Z3.Solver.UNKNOWN -> Answer.Unknown
  with Z3.Error msg -> Answer.Error msg
