(* infer.mli — Hindley–Milner shape inference for Caml*.

   Works on erased shapes (refinements dropped) using Unify. Fills the optional type
   holes in the Ast in place: unannotated lambda/quantifier binders (`xtyp`/`qty`) and
   let bindings (`lb_scheme`) come back annotated with their inferred (generalized)
   types. Raises Type_error_in on any ill-typed program. *)

exception Type_error of string

(* A Type_error located at the top-level declaration it was raised in: that
   declaration's source range, the names it introduces, and the message. This is what
   [infer_module] raises. *)
exception Type_error_in of Ast.range * string * string

val infer_module : Ast.modul -> Ast.modul
