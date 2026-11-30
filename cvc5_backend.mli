(* cvc5_backend.mli — discharge one SMT-LIB2 query with cvc5, via its OCaml bindings
   (opam package [cvc5]).

   The bindings have no SMT-LIB parser, so the query text is read here into API terms:
   exactly the fragment the query builder emits (declare-sort/-const/-fun, assert,
   core connectives and quantifiers, Int/Real/String literals and arithmetic). A query
   outside it gives [Answer.Error], never a silent misreading. *)

(* [run ~timeout_ms ~to_cex query]: solve [query], racing cvc5's [mbqi] and
   [finite-model-find] configurations in two child processes (the bindings cannot
   interrupt a check, so the loser is killed); on [sat], [to_cex] turns the model into
   the counterexample inside the child that found it, and only that plain data comes
   back. *)
val run : timeout_ms:int -> to_cex:(Smodel.t -> Cex.t) -> string -> Answer.t
