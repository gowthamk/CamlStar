(* cex.mli — reconstruct a succinct counterexample from a solver's model.

   A [sat] result means the (negated) VC has a model: a counterexample. We turn the
   solver's model ([Smodel.t]) into a small, JSON-able tree tied back to the source
   program.

   Three sections, in order:
   - sort universes: for each uninterpreted sort, the finite set of its elements;
   - program-variable assignments: each source scope variable's value;
   - function maps: each user function/constructor relation [f_rel], shown under its
     source name [f] as a map from argument-tuple to result.

   Datatype elements are kept symbolic (the constructors are only partially defined
   in the model, so they cannot in general be written as constructor applications).
   An element is rendered as its 0-ary constructor when it equals one (e.g. [Z]),
   otherwise as the backend's per-sort tag ([nat!1]).
   Unit-valued relations and the Unit sort are omitted. *)

type value =
  | Scalar  of string                      (* "Z", "nat!1", "3", "true", "-2" *)
  | SetOf   of value list                  (* a sort universe *)
  | Entries of (value list * value) list   (* function: argument-tuple |-> result *)

type t = (string * value) list             (* top level: label |-> value *)

(* Build the counterexample from a solver's model. Needs the module (to identify 0-ary
   constructors and source names), the VC (its [scope] gives the source program
   variables), and the [naming] the query used (to find each variable's model
   constant). Each relation is evaluated over the finite universe rather than read
   from an entry table, since a solver may return an interpretation as a formula.
   Relations with a non-finite (interpreted) or Unit column are omitted from the
   function maps. *)
val of_model : Ast.modul -> Vc.t -> Smtlib.naming -> Smodel.t -> t

(* SMT quoted symbols can come back as [i'] or [|i'|]: strip the bars *)
val unquote : string -> string

val to_json : t -> string
