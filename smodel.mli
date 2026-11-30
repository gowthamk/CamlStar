(* smodel.mli — a solver-independent view of a model.

   What [Cex.of_model] needs from a [sat] answer, as plain values and closures, so the
   counterexample (and through it CEGQI) does not depend on which solver produced the
   model. Each backend (Z3_backend, Cvc5_backend) fills one in from its own model; the
   closures are only valid until that backend's call returns, so a model is consumed
   (turned into a [Cex.t]) inside it.

   Names are SMT symbols as the query declares them, without |quotes|. *)

(* a model value *)
type elem = {
  key : string;   (* identity: two values are equal iff their keys are *)
  sort : string;  (* its SMT sort: "Int", "Bool", "String", "Real", "Unit", "UI_nat", … *)
  text : string;  (* its printed form, for an interpreted sort: "3", "(- 2)", "true", "\"a\"" *)
  tag : string;   (* its display name, for an element of an uninterpreted sort: "nat!1" *)
}

type t = {
  sorts : string list;                   (* the sorts the model interprets *)
  universe : string -> elem list;        (* the finite element set of an uninterpreted sort *)
  consts : (string * elem) list;         (* each declared constant's value *)
  funcs : (string * string list) list;   (* each declared function symbol, with its domain sorts *)
  eval : string -> elem list -> elem option;   (* the value of [f args], args model values *)
}
