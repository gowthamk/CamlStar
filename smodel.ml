(* smodel.ml — see smodel.mli. *)

type elem = { key : string; sort : string; text : string; tag : string }

type t = {
  sorts : string list;
  universe : string -> elem list;
  consts : (string * elem) list;
  funcs : (string * string list) list;
  eval : string -> elem list -> elem option;
}
