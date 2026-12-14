(* parse.ml — driver around the ocamllex lexer and Menhir parser. *)

exception Parse_error of string * Ast.range

let range_of (s : Lexing.position) (e : Lexing.position) : Ast.range =
  { Ast.file = s.pos_fname;
    rstart = (s.pos_lnum, s.pos_cnum - s.pos_bol);
    rend   = (e.pos_lnum, e.pos_cnum - e.pos_bol) }

let parse_lexbuf (lexbuf : Lexing.lexbuf) : Ast.modul =
  try Parser.modul Lexer.token lexbuf with
  | Lexer.Lex_error (msg, pos) ->
    raise (Parse_error (msg, range_of pos pos))
  | Parser.Error ->
    let s = Lexing.lexeme_start_p lexbuf and e = Lexing.lexeme_end_p lexbuf in
    raise (Parse_error
             (Printf.sprintf "syntax error at %S" (Lexing.lexeme lexbuf), range_of s e))
  | Failure msg ->
    (* ill-formed construct raised from a semantic action *)
    let s = Lexing.lexeme_start_p lexbuf and e = Lexing.lexeme_end_p lexbuf in
    raise (Parse_error (msg, range_of s e))

(* The source line of a parse error, with its line number, and below it a marker under
   the offending token; to print below the message. An error at the end of the file
   shows the last line, marked just past its end. The result is "" when the source is
   not a file that can be read. *)
let show_source (r : Ast.range) : string =
  let line, col = r.Ast.rstart in
  match open_in r.Ast.file with
  | exception Sys_error _ -> ""
  | ic ->
    Fun.protect ~finally:(fun () -> close_in ic) (fun () ->
      (* line [line] with its number, or the last line when the file ends before it *)
      let rec find n last =
        match input_line ic with
        | exception End_of_file -> last
        | text -> if n = line then Some (n, text) else find (n + 1) (Some (n, text))
      in
      match find 1 None with
      | None -> ""
      | Some (n, text) ->
        let len = String.length text in
        let col = if n = line then min col len else len in
        let width =
          if n = line && fst r.Ast.rend = line then max 1 (snd r.Ast.rend - snd r.Ast.rstart)
          else 1
        in
        (* a tab stays a tab in the padding, so the marker is under its character
           however wide a tab is shown *)
        let pad = String.map (fun c -> if c = '\t' then '\t' else ' ') (String.sub text 0 col) in
        Printf.sprintf "%5d | %s\n      | %s%s\n" n text pad (String.make width '^'))

let parse_string (src : string) : Ast.modul =
  let lexbuf = Lexing.from_string src in
  lexbuf.lex_curr_p <- { lexbuf.lex_curr_p with pos_fname = "<string>" };
  parse_lexbuf lexbuf

let parse_file (fn : string) : Ast.modul =
  let ic = open_in fn in
  Fun.protect ~finally:(fun () -> close_in ic) (fun () ->
    let lexbuf = Lexing.from_channel ic in
    lexbuf.lex_curr_p <- { lexbuf.lex_curr_p with pos_fname = fn };
    parse_lexbuf lexbuf)
