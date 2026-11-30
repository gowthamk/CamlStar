(* answer.mli — a solver backend's answer to one query.

   On [sat] the backend has already turned its model into a [Cex.t] (through the
   [to_cex] function it is given), because a model only lives as long as the backend's
   solver does, and a cvc5 answer may come from another process. *)

type t =
  | Unsat              (* the VC is valid *)
  | Sat of Cex.t       (* a countermodel *)
  | Unknown            (* the solver gave up or timed out *)
  | Error of string    (* the solver rejected the query or failed *)
