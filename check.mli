(* check.mli — the dependent/refinement type checker as a VC generator.

   [check_module] runs over an *inference-filled* module (every binder type and
   let scheme already populated by [Infer.infer_module]) and emits the subtyping
   verification conditions [Vc.t] the definitions give rise to. It does NOT call a
   solver — discharging the VCs is a later phase. Obligations whose goal is
   syntactically [true] are elided. *)

exception Check_error of string

(* A Check_error located at the top-level declaration it was raised in: that
   declaration's source range, the names it introduces, and the message. Errors raised
   while checking a declaration come out of [check_module] in this form. *)
exception Check_error_in of Ast.range * string * string

val check_module : Ast.modul -> Vc.t list
