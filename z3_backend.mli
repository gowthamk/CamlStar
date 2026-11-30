(* z3_backend.mli — discharge one SMT-LIB2 query with Z3, in-process via the OCaml API.

   The query text is handed to Z3 with [parse_smtlib2_string] (so [--dump-smt] shows
   exactly what was solved). Z3 must be 4.13.3, matching the [z3.4.13.3] opam bindings
   and the solver F* itself uses. *)

(* [run ~timeout_ms ~to_cex query]: solve [query] (two Z3 configurations raced with
   [par-or], see the implementation); on [sat], [to_cex] turns the model into the
   counterexample before the solver goes away. *)
val run : timeout_ms:int -> to_cex:(Smodel.t -> Cex.t) -> string -> Answer.t
