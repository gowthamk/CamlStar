(* parse.mli — driver: turn Caml* source text into an Ast.modul. *)

(* Raised on lexical or syntactic errors, or on ill-formed constructs detected in
   semantic actions (e.g. refining a function type). Carries a message and the
   source range where the problem was detected. *)
exception Parse_error of string * Ast.range

(* The source line of a Parse_error's range with a marker under the offending token
   (two lines of text, each ending in a newline), to print below the message. "" when
   the source is not a file that can be read. *)
val show_source : Ast.range -> string

val parse_string : string -> Ast.modul
val parse_file   : string -> Ast.modul
