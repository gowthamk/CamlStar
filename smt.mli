(* smt.mli — discharge verification conditions with Z3 or cvc5 (in-process via their
   OCaml APIs).

   Each VC becomes a self-contained SMT-LIB2 query: declare the sorts/relations it
   needs, assert the global axioms (datatype + function encodings) and the negated
   sequent [(/\ hyps) /\ ~goal]. The query text is handed to the chosen backend
   ([Z3_backend], [Cvc5_backend]). [unsat] ⇒ the VC is valid; [sat] yields a model,
   reconstructed into a [Cex.t] counterexample. *)

type verdict =
  | Verified
  | Saturated of Cex.t          (* sat and instantiation is exhausted: needs a lemma *)
  | Fuel_exhausted of Cex.t     (* sat and unrolling was cut off: effectively "unknown" *)
  | Unknown
  | Solver_error of string

val string_of_verdict : verdict -> string

(* the SMT solver that discharges each query (--solver) *)
type solver = Z3 | Cvc5

val string_of_solver : solver -> string
val solver_of_string : string -> solver option

(* Solve every VC of [m], running the CEGQI loop (see [Cegqi]): on [sat] or [unknown],
   materialise the next layer of one-step unfoldings and solve again. The unfoldings are
   computed from the VC alone, not from the model, so a round also follows a solver that
   gave up; a VC that never yields a model ends [Unknown].

   - [cegqi] (default true): false restores a single solve per VC, so every [sat] is
     reported as [Saturated] and only hand-written [instantiate!] hints apply.
   - [fuel] (default 3): maximum rounds, equivalently maximum unrolling depth. Reaching it
     gives [Fuel_exhausted], which — unlike [Saturated] — is not evidence that a lemma is
     needed.
   - [solver] (default [Z3]): the backend each query is sent to.
   - [trace]: print each round's added instantiations.
   - [timeout_ms] (default 10000): per-query solver timeout. Needed because EPR only bounds
     queries over uninterpreted sorts: an equation with no constructor pattern on its
     argument triggers on every term of its sort, so adding instantiations can make one
     query blow up. Such a query reports [Unknown] instead of hanging.

   Each backend races two configurations of its solver — one tuned to find countermodels,
   one to prove [unsat] — and takes the first answer (see each backend).

   The returned [Vc.t] is the *final* one, so its [instantiations] include everything CEGQI
   added. With [dump_dir], each round's query is written to <dir>/<reason>_<i>.smt2, with a
   _r<round> suffix after the first.

   [on_result i r] is called with each result as soon as it is decided, in order, [i]
   counting from 0 — the index of [r] in the returned list — so a caller can report
   progress on a file whose VCs take minutes in total. *)
val solve_module :
  ?dump_dir:string -> ?solver:solver -> ?cegqi:bool -> ?fuel:int -> ?trace:bool -> ?timeout_ms:int ->
  ?on_result:(int -> Vc.t * verdict -> unit) ->
  Ast.modul -> Vc.t list -> (Vc.t * verdict) list

(* queries sent to z3 by the last [solve_module] *)
val solver_calls : unit -> int
