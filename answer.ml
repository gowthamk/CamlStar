(* answer.ml — see answer.mli. *)

type t = Unsat | Sat of Cex.t | Unknown | Error of string
