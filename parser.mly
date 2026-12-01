/* parser.mly — Menhir grammar for Caml*. Builds Ast directly, resolving names to
   vids and desugaring surface sugar (Lemma/requires/ensures, assert/assume,
   if/then/else, unrefined base types) inline in the semantic actions.

   Term/type nonterminals are synthesized as functions `scope -> Ast.x`, so binders
   can extend the scope for their bodies despite LR's bottom-up reductions. */
%{
open Ast

(* Parse-time scope: local term vars resolved to `var`; type vars generalized
   per top-level declaration. *)
type scope = {
  tm   : (string * var) list;              (* innermost first *)
  ty   : (string, tyvar) Hashtbl.t;        (* one table per top-level decl *)
  tord : string list ref;                  (* tyvar names, first-seen order *)
}
let empty_scope () = { tm = []; ty = Hashtbl.create 8; tord = ref [] }
let bind_tm sc name v = { sc with tm = (name, v) :: sc.tm }

(* Records. `type R = { f1 : t1; …; fn : tn }` is the datatype a user would write by
   hand — one constructor `MkR : t1 -> … -> tn -> R` (F*'s name) — plus one projection
   per field, `let fi (s:R) = match s with | MkR _ … xi … _ -> xi`, so the checker, the
   axioms and the countermodel see an ordinary datatype and ordinary functions. The
   table records each field's record, position and the record's arity for the term and
   pattern sugar. *)
let record_fields : (string, string * int * int) Hashtbl.t = Hashtbl.create 16
let resolve_tm sc name =
  match List.assoc_opt name sc.tm with
  | Some v -> Tm_var v
  | None   -> Tm_fvar (lid_of_str name)     (* free name ⇒ top-level symbol *)

(* Or-pattern `| p1 | p2 -> e`: elaborate every alternative from the branch's outer
   scope and return them all; the caller builds one branch per alternative, with the
   guard and body elaborated once in each alternative's own scope. As in F*, the
   alternatives must bind the same names. *)
let or_alternatives sc (alts : (scope -> 'a * scope) list) : ('a * scope) list =
  let bound sc' =
    List.sort compare
      (List.filteri (fun i _ -> i < List.length sc'.tm - List.length sc.tm)
         (List.map fst sc'.tm))
  in
  let rs = List.map (fun f -> f sc) alts in
  (match rs with
   | (_, s0) :: rest ->
     List.iter (fun (_, s) -> if bound s <> bound s0 then
                  failwith "or-pattern: every alternative must bind the same variables")
       rest
   | [] -> ());
  rs
let get_tyvar sc name =
  match Hashtbl.find_opt sc.ty name with
  | Some tv -> tv
  | None ->
    let tv = fresh_tyvar name in
    Hashtbl.add sc.ty name tv;
    sc.tord := name :: !(sc.tord);
    tv
let scope_tyvars sc = List.rev_map (fun n -> Hashtbl.find sc.ty n) !(sc.tord)

let mk_iff a b = mk_app (Tm_fvar iff_lid) [a; b]

(* Lexing positions (from Menhir's $startpos/$endpos) to an Ast.range. *)
let mk_range (s : Lexing.position) (e : Lexing.position) : range =
  { file = s.Lexing.pos_fname;
    rstart = (s.Lexing.pos_lnum, s.Lexing.pos_cnum - s.Lexing.pos_bol);
    rend   = (e.Lexing.pos_lnum, e.Lexing.pos_cnum - e.Lexing.pos_bol) }

let prim_base = function
  | "int" -> Some B_int | "bool" -> Some B_bool | "float" -> Some B_float
  | "unit" -> Some B_unit | "string" -> Some B_string | _ -> None

(* Unwrap an unrefined base type from a `typ`; refinements only apply to bases. *)
let base_of (t : typ) : base_typ =
  match t with
  | T_refine { rphi = Tm_const (C_bool true); rbase; _ } -> rbase
  | T_refine _ -> failwith "cannot refine an already-refined type"
  | T_arrow _  -> failwith "cannot refine a function type"

(* Arrow-domain descriptor: the binder, its type, and the scope for the codomain. *)
type domd = { d_binder : var; d_typ : typ; d_scope : scope }

(* Surface let-binding, before scope is applied. *)
type lb_syntax = { s_name : string; s_typ : (scope -> typ) option; s_def : scope -> term }

(* Attributes we care about (only expect_failure for now). *)
type attr = A_expect_failure of int list | A_other of string

let rec build_abs binders body sc =
  match binders with
  | [] -> body sc
  | b :: rest ->
    let (v, tyo, sc') = b sc in
    Tm_abs { xbinder = v; xtyp = tyo; xbody = build_abs rest body sc' }

let rec build_quant qk binders body sc =
  match binders with
  | [] -> body sc
  | b :: rest ->
    let (v, tyo, sc') = b sc in
    Tm_quant { qk; qv = v; qty = tyo; qbody = build_quant qk rest body sc' }

(* The equation generator (axioms.ml) reads a match only on a *variable*. Bind any other
   scrutinee or guard to a fresh variable first, as the hand-written sources do with
   `let p = g in if p`; inference gives the let its scheme like a user-written one. *)
let bind_scrut (e : term) (k : term -> term) : term =
  match e with
  | Tm_var _ -> k e
  | _ ->
    let v = fresh_var "s" in
    Tm_let ({ lb_rec = false;
              lbs = [ { lb_name = v; lb_scheme = None; lb_def = e; lb_measure = None } ] },
            k (Tm_var v))

let rec bind_scruts (es : term list) (k : term list -> term) : term =
  match es with
  | [] -> k []
  | e :: rest -> bind_scrut e (fun e' -> bind_scruts rest (fun rest' -> k (e' :: rest')))

let mk_if c a b =
  bind_scrut c (fun c ->
    Tm_match (c, [ { br_pat = P_const (C_bool true);  br_when = None; br_body = a };
                   { br_pat = P_const (C_bool false); br_when = None; br_body = b } ]))

(* ===== multi-scrutinee match: desugar to nested single-scrutinee matches =====
   A row is (patterns, when-guard, body); [desugar_match scruts rows] compiles the
   pattern matrix column-by-column. Every emitted constructor pattern has only fresh
   variable sub-binders, so the result stays inside the fragment check.ml/axioms.ml
   accept (var/wild constructor fields only); original sub-patterns become new columns
   matched against those fresh vars. *)
type mrow = { r_pats : pat list; r_when : term option; r_body : term }

let pat_head = function P_cons (l, _) -> Some (`Cons l) | P_const c -> Some (`Const c)
                      | P_var _ | P_wild _ -> None

(* substitute [v := s] (v a pattern-bound variable, s the scrutinee) in a row's
   guard and body; a wildcard binds nothing *)
let bind_col (p : pat) (s : term) (r : mrow) (rest_pats : pat list) : mrow =
  match p with
  | P_var v -> { r_pats = rest_pats;
                 r_when = Option.map (Subst.subst_term [ (v, s) ]) r.r_when;
                 r_body = Subst.subst_term [ (v, s) ] r.r_body }
  | _ -> { r with r_pats = rest_pats }        (* P_wild / (handled elsewhere) *)

let rec desugar_rows (scruts : term list) (rows : mrow list) : term =
  match scruts with
  | [] ->
    (* no columns: first row wins; when-guards fall through to later rows *)
    let rec fold = function
      | [] -> failwith "match: non-exhaustive (no branch matched)"
      | r :: rs -> (match r.r_when with None -> r.r_body | Some g -> mk_if g r.r_body (fold rs))
    in
    fold rows
  | s :: rest_scruts ->
    let col r = match r.r_pats with p :: _ -> p | [] -> failwith "match: arity mismatch" in
    let tl  r = match r.r_pats with _ :: ps -> ps | [] -> failwith "match: arity mismatch" in
    if List.for_all (fun r -> pat_head (col r) = None) rows then
      (* whole column is variables/wildcards: bind and drop it, no match node *)
      desugar_rows rest_scruts (List.map (fun r -> bind_col (col r) s r (tl r)) rows)
    else begin
      (* split on the constructors/constants appearing in this column, in first-seen order *)
      let heads = ref [] in
      List.iter (fun r -> match pat_head (col r) with
        | Some h when not (List.mem h !heads) -> heads := h :: !heads | _ -> ()) rows;
      let has_default = List.exists (fun r -> pat_head (col r) = None) rows in
      let branch_for h =
        (* fresh field binders for this head; arity read off a matching row's sub-patterns *)
        let arity = List.fold_left (fun acc r -> match col r, h with
                      | P_cons (l', qs), `Cons l when lid_eq l l' -> List.length qs
                      | _ -> acc) 0 rows in
        (* Each field is bound by the first row's own variable at that position (the
           source's `a` in `Num a`), so the VC keeps the name and identity the user
           wrote; another row's variable there is substituted by it through
           [bind_col]. A field no row names (only wildcards or nested patterns)
           gets a fresh `m`. *)
        let fields = List.init arity (fun i ->
          let named = List.find_map (fun r -> match col r, h with
              | P_cons (l', qs), `Cons l when lid_eq l l' ->
                (match List.nth_opt qs i with Some (P_var v) -> Some v | _ -> None)
              | _ -> None) rows in
          match named with Some v -> v | None -> fresh_var "m") in
        let sub_scruts = List.map (fun v -> Tm_var v) fields in
        let mk_pat = match h with
          | `Const c -> P_const c
          | `Cons l  -> P_cons (l, List.map (fun v -> P_var v) fields) in
        let rows' =
          List.filter_map (fun r ->
            match pat_head (col r) with
            | Some h' when h' = h ->            (* constructor row: sub-patterns become columns *)
              let qs = match col r with P_cons (_, qs) -> qs | _ -> [] in
              Some { r with r_pats = qs @ tl r }
            | None ->                            (* a var/wild row matches this head too *)
              let wilds = List.map (fun _ -> P_wild (fresh_var "_")) fields in
              Some (bind_col (col r) s r (wilds @ tl r))
            | _ -> None) rows
        in
        { br_pat = mk_pat; br_when = None;
          br_body = desugar_rows (sub_scruts @ rest_scruts) rows' }
      in
      let cbranches = List.rev_map branch_for !heads in
      let default =
        if not has_default then []
        else
          let dflt = fresh_var "_" in
          let rows' = List.filter_map (fun r ->
            if pat_head (col r) = None then Some (bind_col (col r) s r (tl r)) else None) rows in
          [ { br_pat = P_wild dflt; br_when = None;
              br_body = desugar_rows rest_scruts rows' } ]
      in
      Tm_match (s, cbranches @ default)
    end

let desugar_match (scruts : term list) (rows : mrow list) : term =
  let n = List.length scruts in
  List.iter (fun r -> if List.length r.r_pats <> n then
                failwith "match: a branch has the wrong number of patterns") rows;
  desugar_rows scruts rows

(* A single-scrutinee match with a nested constructor pattern goes through the same
   pattern-matrix compiler as a multi-scrutinee one; a flat match is left as it is. *)
let single_match (e : term) (brs : branch list) : term =
  let nested = function
    | P_cons (_, qs) -> List.exists (function P_cons _ | P_const _ -> true | _ -> false) qs
    | _ -> false in
  if List.exists (fun b -> nested b.br_pat) brs then
    desugar_rows [ e ] (List.map (fun b ->
      { r_pats = [ b.br_pat ]; r_when = b.br_when; r_body = b.br_body }) brs)
  else Tm_match (e, brs)

(* Build a (possibly recursive, possibly mutual) let group. `outer` is the scope
   outside the let; returns (letbindings, scope-for-body). *)
(* `e1; e2` is `let _ = e1 in e2`: e1 is evaluated (and type-checked, its VCs and any
   `assume`/Lemma facts flowing to e2) for effect only *)
let mk_seq (e1 : term) (e2 : term) : term =
  Tm_let ({ lb_rec = false;
            lbs = [ { lb_name = fresh_var "_"; lb_scheme = None; lb_def = e1;
                      lb_measure = None } ] },
          e2)

let build_lets is_rec (lbs : lb_syntax list) outer =
  let named = List.map (fun lb -> (lb, fresh_var lb.s_name)) lbs in
  let body_scope = List.fold_left (fun s (lb, v) -> bind_tm s lb.s_name v) outer named in
  let def_scope = if is_rec then body_scope else outer in
  let lbs' =
    List.map (fun (lb, v) ->
      let scheme = match lb.s_typ with
        | Some t -> let tt = t def_scope in Some { ts_vars = scope_tyvars outer; ts_typ = tt }
        | None   -> None
      in
      { lb_name = v; lb_scheme = scheme; lb_def = lb.s_def def_scope; lb_measure = None })
      named
  in
  ({ lb_rec = is_rec; lbs = lbs' }, body_scope)

(* the record declaration (see record_fields): the datatype, then one projection per field *)
let record_decl (name : string) (fs : (string * typ) list) (sc : scope)
    : (sigelt' * qualifier list) list =
  let rname = lid_of_str name in
  let rtyp = mk_base (B_app (rname, [])) in
  let mk = lid_of_str ("Mk" ^ name) in
  let n = List.length fs in
  let ctyp = List.fold_right (fun (_, t) cod -> mk_arrow (fresh_var "_") t cod) fs rtyp in
  let ind =
    Sig_inductive
      { ind_name = rname; ind_params = [];
        ind_ctors = [ { dc_name = mk; dc_typ = { ts_vars = []; ts_typ = ctyp } } ] }
  in
  List.iteri (fun i (f, _) -> Hashtbl.replace record_fields f (name, i, n)) fs;
  let proj i (f, _) =
    let sv = fresh_var "s" in
    let xi = fresh_var f in
    let pats = List.init n (fun j -> if j = i then P_var xi else P_wild (fresh_var "_")) in
    let body =
      Tm_abs { xbinder = sv; xtyp = Some rtyp;
               xbody = Tm_match (Tm_var sv,
                                 [ { br_pat = P_cons (mk, pats); br_when = None;
                                     br_body = Tm_var xi } ]) }
    in
    let lbs, _ = build_lets false [ { s_name = f; s_typ = None; s_def = (fun _ -> body) } ] sc in
    (Sig_let lbs, [])
  in
  (ind, []) :: List.mapi proj fs

let lookup_field (f : string) : string * int * int =
  match Hashtbl.find_opt record_fields f with
  | Some r -> r
  | None -> failwith (Printf.sprintf "%s is not a record field" f)

(* the given fields placed by declared position: (record, arity, slot array), every
   field of one record, none twice *)
let field_slots (what : string) (fs : (string * 'a) list) : string * int * 'a option array =
  match fs with
  | [] -> failwith (Printf.sprintf "empty %s" what)
  | (f0, _) :: _ ->
    let rname, _, n = lookup_field f0 in
    let slots = Array.make n None in
    List.iter
      (fun (f, e) ->
        let r, i, _ = lookup_field f in
        if r <> rname then
          failwith (Printf.sprintf "%s is a field of %s, not of %s" f r rname);
        if slots.(i) <> None then failwith (Printf.sprintf "field %s given twice" f);
        slots.(i) <- Some e)
      fs;
    (rname, n, slots)

(* `{ f1 = e1; …; fn = en }` → `MkR e1 … en`: every field required, any order *)
let record_literal (fs : (string * term) list) : term =
  let rname, _, slots = field_slots "record literal" fs in
  let args =
    Array.to_list
      (Array.mapi
         (fun i s ->
           match s with
           | Some e -> e
           | None ->
             let missing =
               Hashtbl.fold (fun f (r, j, _) acc -> if r = rname && j = i then f else acc)
                 record_fields "?" in
             failwith (Printf.sprintf "record literal of %s is missing field %s" rname missing))
         slots)
  in
  mk_app (Tm_fvar (lid_of_str ("Mk" ^ rname))) args

(* `{ e with f = v; … }` → `MkR (f1 e) … v … (fn e)`: the updated fields' values, the
   others read back through their projections. A value, so it is allowed wherever a
   term is — in a function body and inside `ensures` alike (a `match` form would be a
   match in value position, which the formula pipeline rejects) — and a proof about
   it needs no case split on the record. A non-variable `e` is let-bound first. *)
let field_at (rname : string) (i : int) : string =
  Hashtbl.fold (fun f (r, j, _) acc -> if r = rname && j = i then f else acc) record_fields "?"

let record_update (e : term) (fs : (string * term) list) : term =
  let rname, n, slots = field_slots "record update" fs in
  bind_scrut e (fun e ->
      mk_app (Tm_fvar (lid_of_str ("Mk" ^ rname)))
        (List.init n (fun i ->
             match slots.(i) with
             | Some v -> v
             | None -> mk_app (Tm_fvar (lid_of_str (field_at rname i))) [ e ])))

(* `{ f1 = p1; f2; … }` → `MkR p1 _ p2 _ …`: a named sub-pattern, a punned field (`f2`
   binds the variable `f2`), and a wildcard for every field not mentioned; the scope is
   threaded through the sub-patterns in declared order *)
let record_pattern (fs : (string * (scope -> pat * scope) option) list) (sc : scope)
    : pat * scope =
  let rname, n, slots = field_slots "record pattern" fs in
  let sc', rpats =
    List.fold_left
      (fun (s, acc) i ->
        match slots.(i) with
        | Some (Some pf) -> let p, s' = pf s in (s', p :: acc)
        | Some None ->
          let f = field_at rname i in
          let v = fresh_var f in
          (bind_tm s f v, P_var v :: acc)
        | None -> (s, P_wild (fresh_var "_") :: acc))
      (sc, []) (List.init n Fun.id)
  in
  (P_cons (lid_of_str ("Mk" ^ rname), List.rev rpats), sc')

(* A record pattern as a parameter, F*'s `let f {a; b = x; c = _} = e`: the parameter
   is a fresh variable `s` of the record type, and each field the pattern names is a
   variable that the body's field projection replaces, `a` ↦ `a s`, `x` ↦ `b s`. A
   substitution, not a `match`, so the body keeps its shape: a quantified predicate
   (`let inv {msgs} = forall n. …`) stays a plain formula. Sub-patterns other than a
   variable or `_` would need a match and are rejected. Returns the binder and the
   substitution the body needs. *)
let record_param (fs : (string * (scope -> pat * scope) option) list) (sc : scope)
    : var * typ option * scope * (var * term) list =
  let rname, n, slots = field_slots "record parameter" fs in
  let sv = fresh_var "s" in
  let proj i = mk_app (Tm_fvar (lid_of_str (field_at rname i))) [ Tm_var sv ] in
  let sc', subst =
    List.fold_left
      (fun (s, acc) i ->
        match slots.(i) with
        | None -> (s, acc)
        | Some None ->
          let f = field_at rname i in
          let v = fresh_var f in
          (bind_tm s f v, (v, proj i) :: acc)
        | Some (Some pf) ->
          (match pf s with
           | P_var v, s' -> (s', (v, proj i) :: acc)
           | P_wild _, s' -> (s', acc)
           | _ ->
             failwith
               (Printf.sprintf
                  "record parameter: field %s must bind a variable or _" (field_at rname i))))
      (sc, []) (List.init n Fun.id)
  in
  (sv, Some (mk_base (B_app (lid_of_str rname, []))), sc', subst)

(* After a record parameter's substitution a match on one of its fields has an
   application as scrutinee (`match seen with` became `match seen s with`); bind it to
   a variable again, as the parser does for a written one, since the equation generator
   matches only on variables. *)
let rec rebind_scruts (t : term) : term =
  match t with
  | Tm_match (s, brs) ->
    let brs =
      List.map
        (fun br -> { br with br_when = Option.map rebind_scruts br.br_when;
                             br_body = rebind_scruts br.br_body })
        brs
    in
    bind_scrut (rebind_scruts s) (fun s' -> Tm_match (s', brs))
  | Tm_app (f, a) -> Tm_app (rebind_scruts f, rebind_scruts a)
  | Tm_abs a -> Tm_abs { a with xbody = rebind_scruts a.xbody }
  | Tm_let (lbs, b) ->
    Tm_let ({ lbs with lbs = List.map (fun lb -> { lb with lb_def = rebind_scruts lb.lb_def }) lbs.lbs },
            rebind_scruts b)
  | Tm_quant q -> Tm_quant { q with qbody = rebind_scruts q.qbody }
  | Tm_ascribed (e, ty) -> Tm_ascribed (rebind_scruts e, ty)
  | Tm_var _ | Tm_fvar _ | Tm_const _ -> t

(* `let f p1 .. pn = e` with ordinary and record parameters: the lambdas as build_abs
   makes them, and the record parameters' substitutions applied to the body. A body with
   no record parameter is returned exactly as build_abs would. *)
let build_abs_params params body sc =
  let rec go ps sc substs =
    match ps with
    | [] ->
      let b = body sc in
      if substs = [] then b else rebind_scruts (Subst.subst_term substs b)
    | p :: rest ->
      let (v, tyo, sc', s) = p sc in
      Tm_abs { xbinder = v; xtyp = tyo; xbody = go rest sc' (substs @ s) }
  in
  go params sc []
%}

/* ===== Tokens ===== */
%token <string> IDENT UIDENT TYVAR STRING
%token <int> INT
%token <float> FLOAT

%token MODULE LET REC AND IN VAL ASSUME AXIOM TYPE MATCH WITH FUN IF THEN ELSE
%token FORALL EXISTS REQUIRES ENSURES ASSERT WHEN TRUE FALSE LEMMA INSTANTIATE
%token PRIVATE IRREDUCIBLE UNFOLD NOEQ LOGIC

%token LPAREN RPAREN LBRACE RBRACE LBRACK RBRACK LBRACK_AT_AT
%token COLON SEMICOLON COMMA DOT BAR ARROW SUBTYPE EQUALS
%token IMPLIES IFF CONJ DISJ TILDE
%token EQEQ NEQ LT LE GT GE PLUS MINUS STAR SLASH PERCENT

%token PRAGMA_SET_OPTIONS PRAGMA_PUSH_OPTIONS PRAGMA_POP_OPTIONS
%token PRAGMA_CHECK PRAGMA_EVAL
%token EOF

/* A trailing `| pat -> e` after a nested match attaches to the innermost match
   (shift over reduce): give the end-of-branch-list reduction a precedence lower
   than BAR so the shift wins deterministically (0 conflicts). */
%nonassoc LOW_BRANCH
%nonassoc BAR

/* `e1; e2` extends as far right as possible, as in OCaml/F*: a let body, a match arm,
   a fun body or a parenthesized term absorbs a following `; e` (shift over reduce).
   So `let x = a in b; c` is `let x = a in (b; c)`, while `assert p; e` and
   `if c then a else b; d` sequence after the assert / the whole if. */
%nonassoc BELOW_SEMI
%right SEMICOLON

%start <Ast.modul> modul

%%

/* ===== Module / declarations ===== */
modul:
  | MODULE n=quident ds=list(decl) EOF
      { { mod_name = n; mod_decls = List.concat ds; mod_is_iface = false } }

quident:
  | parts=separated_nonempty_list(DOT, UIDENT)
      { match List.rev parts with
        | last :: rev_ns -> lid_of_path (List.rev rev_ns) last
        | [] -> assert false }

/* decl : sigelt list — a surface declaration may stand for several signature elements
   (a record type is its datatype plus one projection per field); they share the
   qualifiers, attributes and range, and an expect_failure attribute wraps them all. */
decl:
  | attrs=list(attribute) quals=list(qualifier) d=rawDecls
      { let sc = empty_scope () in
        let rng = mk_range $startpos(d) $endpos(d) in
        let bases =
          List.map
            (fun (sigel, xq) ->
              { sig_el = sigel; sig_quals = quals @ xq; sig_attrs = []; sig_rng = rng })
            (d sc)
        in
        if List.exists (function A_expect_failure _ -> true | _ -> false) attrs then
          let codes =
            List.concat_map (function A_expect_failure c -> c | _ -> []) attrs in
          [ { sig_el = Sig_fail (bases, codes); sig_quals = [];
              sig_attrs = []; sig_rng = rng } ]
        else bases }

/* rawDecls : scope -> (sigelt' * extra qualifiers) list; a record type yields its
   datatype plus one projection per field, every other form yields one */
rawDecls:
  | d=rawDecl { fun sc -> [ d sc ] }
  /* both type forms share the prefix, so the body's first token decides */
  | TYPE name=IDENT ps=list(TYVAR) EQUALS cs=nonempty_list(constructor)
      { fun sc ->
          let params = List.map (get_tyvar sc) ps in
          let ctors =
            List.map (fun (nm, t) ->
              let tt = t sc in
              { dc_name = lid_of_str nm; dc_typ = { ts_vars = params; ts_typ = tt } })
              cs
          in
          [ (Sig_inductive { ind_name = lid_of_str name; ind_params = params;
                             ind_ctors = ctors }, []) ] }
  | TYPE name=IDENT ps=list(TYVAR) EQUALS LBRACE fs=recordFields RBRACE
      { fun sc ->
          if ps <> [] then failwith "record types take no type parameters";
          record_decl name (List.map (fun (f, t) -> (f, t sc)) fs) sc }

/* `;`-separated, a trailing `;` allowed: after a `;` the next token decides */
recordFields:
  | f=recordField                            { [ f ] }
  | f=recordField SEMICOLON                  { [ f ] }
  | f=recordField SEMICOLON fs=recordFields  { f :: fs }

recordField:
  | f=IDENT COLON t=typ { (f, t) }

qualifier:
  | PRIVATE      { Q_private }
  | IRREDUCIBLE  { Q_irreducible }
  | UNFOLD       { Q_unfold }
  | NOEQ         { Q_noeq }
  | LOGIC        { Q_logic }

attribute:
  | LBRACK_AT_AT name=IDENT codes=intListOpt RBRACK
      { if name = "expect_failure" then A_expect_failure codes else A_other name }

intListOpt:
  | /* empty */                                    { [] }
  | LBRACK codes=separated_list(SEMICOLON, INT) RBRACK { codes }

/* rawDecl : scope -> (sigelt' * extra qualifiers) */
rawDecl:
  | VAL name=IDENT COLON t=compTyp
      { fun sc -> let tt = t sc in
                  (Sig_val (lid_of_str name, { ts_vars = scope_tyvars sc; ts_typ = tt }), []) }
  | ASSUME VAL name=IDENT COLON t=compTyp
      { fun sc -> let tt = t sc in
                  (Sig_val (lid_of_str name, { ts_vars = scope_tyvars sc; ts_typ = tt }),
                   [Q_assumption]) }
  | ASSUME name=anyname COLON phi=term
      { fun sc -> (Sig_assume (name, phi sc), []) }
  /* A lemma-shaped global axiom: `axiom L : x1:t1 -> … -> Lemma(requires p)(ensures q)`
     is asserted in every VC as `forall x1 … xn. p ==> q` (Check.axiom_of_lemma), and
     stays callable. `assume val` keeps F*'s meaning: unproven, a fact only where called. */
  | AXIOM name=IDENT COLON t=compTyp
      { fun sc -> let tt = t sc in
                  (Sig_val (lid_of_str name, { ts_vars = scope_tyvars sc; ts_typ = tt }),
                   [Q_axiom]) }
  | LET r=recflag lbs=separated_nonempty_list(AND, letbinding)
      { fun sc -> let (lbs', _) = build_lets r lbs sc in (Sig_let lbs', []) }
  /* An uninterpreted sort (F*'s `val t : eqtype`, Ivy's `sort t`): elements and
     equality, no constructors. It is an inductive with no constructors, so the query
     gets its `declare-sort` and nothing else — in particular no exhaustiveness axiom,
     which a dummy nullary type would get and which makes the sort a singleton. */
  | TYPE name=IDENT
      { fun _ -> (Sig_inductive { ind_name = lid_of_str name; ind_params = [];
                                  ind_ctors = [] }, []) }
  | ASSUME TYPE name=IDENT
      { fun _ -> (Sig_inductive { ind_name = lid_of_str name; ind_params = [];
                                  ind_ctors = [] }, []) }
  | p=pragma
      { fun _ -> (Sig_pragma p, []) }

anyname:
  | id=IDENT  { lid_of_str id }
  | id=UIDENT { lid_of_str id }

recflag:
  | REC { true }
  | /* empty */ { false }

constructor:
  | BAR name=UIDENT COLON t=compTyp { (name, t) }

pragma:
  | PRAGMA_SET_OPTIONS s=STRING   { P_set_options s }
  | PRAGMA_PUSH_OPTIONS s=STRING  { P_push_options (Some s) }
  | PRAGMA_PUSH_OPTIONS           { P_push_options None }
  | PRAGMA_POP_OPTIONS            { P_pop_options }
  | PRAGMA_CHECK t=term           { P_check (t (empty_scope ())) }
  | PRAGMA_EVAL  t=term           { P_eval  (t (empty_scope ())) }

/* ===== Types ===== */

/* Result/computation-type position: a plain type, or the Lemma sugar. */
compTyp:
  | t=typ { t }
  | LEMMA LPAREN REQUIRES p=term RPAREN LPAREN ENSURES q=term RPAREN
      { fun sc -> mk_arrow (fresh_var "_") (mk_squash (p sc)) (mk_squash (q sc)) }
  | LEMMA LPAREN ENSURES q=term RPAREN
      { fun sc -> mk_squash (q sc) }
  | LEMMA LPAREN REQUIRES p=term RPAREN
      { fun sc -> mk_arrow (fresh_var "_") (mk_squash (p sc)) (mk_squash mk_true) }

typ:
  | d=domain ARROW cod=compTyp
      { fun sc -> let dd = d sc in
                  T_arrow { abinder = dd.d_binder; adom = dd.d_typ; acod = cod dd.d_scope } }
  | d=domain
      { fun sc -> (d sc).d_typ }

/* domain : scope -> domd  (an arrow domain, possibly named and/or refined) */
domain:
  | x=IDENT COLON b=appTyp p=refineOpt
      { fun sc ->
          let v = fresh_var x in
          let sc' = bind_tm sc x v in
          let dt = match p with
            | None     -> b sc
            | Some phi -> T_refine { rv = v; rbase = base_of (b sc); rphi = phi sc' }
          in
          { d_binder = v; d_typ = dt; d_scope = sc' } }
  | b=appTyp p=refineOpt
      { fun sc ->
          match p with
          | None -> { d_binder = fresh_var "_"; d_typ = b sc; d_scope = sc }
          | Some phi ->
            let v = fresh_var "_" in
            { d_binder = v;
              d_typ = T_refine { rv = v; rbase = base_of (b sc); rphi = phi (bind_tm sc "_" v) };
              d_scope = sc } }

refineOpt:
  | /* empty */          { None }
  | LBRACE phi=term RBRACE { Some phi }

/* appTyp : scope -> typ  (prefix type application, e.g. `list int`, `either a b`) */
appTyp:
  | ats=nonempty_list(atomicTyp)
      { fun sc ->
          match ats with
          | [] -> assert false                 (* nonempty_list guarantees ≥ 1 *)
          | [single] -> single sc
          | head :: args ->
            (match head sc with
             | T_refine { rphi = Tm_const (C_bool true); rbase = B_app (l, []); _ } ->
               mk_base (B_app (l, List.map (fun a -> a sc) args))
             | _ -> failwith "type application: head is not a type constructor") }

atomicTyp:
  | id=IDENT
      { fun _ -> match prim_base id with
                 | Some b -> mk_base b
                 | None   -> mk_base (B_app (lid_of_str id, [])) }
  | tv=TYVAR
      { fun sc -> mk_base (B_var (get_tyvar sc tv)) }
  | LPAREN t=typ RPAREN
      { t }

/* ===== Terms / formulas (phi ⊂ term) ===== */
/* a `;`-sequence of terms, right-nested: `a; b; c` is `a; (b; c)` */
seqTerm:
  | e1=term SEMICOLON e2=seqTerm { fun sc -> mk_seq (e1 sc) (e2 sc) }
  | e=term %prec BELOW_SEMI      { e }

term:
  | FUN bs=nonempty_list(binder) ARROW e=seqTerm
      { fun sc -> build_abs bs e sc }
  /* `let { f; g = p } = e in body` is a one-arm match on the record */
  | LET LBRACE fs=recordPatFields RBRACE EQUALS e=seqTerm IN body=seqTerm
      { fun sc ->
          bind_scrut (e sc) (fun e ->
              let pat, sc' = record_pattern fs sc in
              Tm_match (e, [ { br_pat = pat; br_when = None; br_body = body sc' } ])) }
  /* `let () = e in body` is `e; body`: F*'s other way to write a lemma call */
  | LET LPAREN RPAREN EQUALS e=seqTerm IN body=seqTerm
      { fun sc -> mk_seq (e sc) (body sc) }
  | LET r=recflag lbs=separated_nonempty_list(AND, letbinding) IN body=seqTerm
      { fun sc -> let (lbs', bsc) = build_lets r lbs sc in Tm_let (lbs', body bsc) }
  | IF c=term THEN a=term ELSE b=term
      { fun sc -> mk_if (c sc) (a sc) (b sc) }
  | MATCH e=term WITH bs=branches
      { fun sc -> bind_scrut (e sc) (fun e -> single_match e (bs sc)) }
  | MATCH e=term COMMA es=separated_nonempty_list(COMMA, term) WITH bs=multibranches
      { fun sc -> bind_scruts (List.map (fun f -> f sc) (e :: es))
                    (fun scruts -> desugar_match scruts (bs sc)) }
  | FORALL bs=nonempty_list(binder) DOT e=term
      { fun sc -> build_quant Forall bs e sc }
  | EXISTS bs=nonempty_list(binder) DOT e=term
      { fun sc -> build_quant Exists bs e sc }
  | ASSERT e=term
      { fun sc -> mk_app (Tm_fvar assert_lid) [e sc] }
  | ASSUME e=term
      { fun sc -> mk_app (Tm_fvar assume_lid) [e sc] }
  | INSTANTIATE LPAREN e=term RPAREN
      { fun sc -> mk_app (Tm_fvar instantiate_lid) [e sc] }
  | e=tmIff { e }

binder:
  | LPAREN x=IDENT COLON t=typ RPAREN
      { fun sc -> let v = fresh_var x in (v, Some (t sc), bind_tm sc x v) }
  | x=IDENT
      { fun sc -> let v = fresh_var x in (v, None, bind_tm sc x v) }
  | LPAREN RPAREN
      { (* F*'s unit parameter, `let l () = …` for `val l : unit -> Lemma(…)` *)
        fun sc -> (fresh_var "_", Some t_unit, sc) }

letbinding:
  | name=IDENT params=list(param) ty=letAnnot EQUALS e=seqTerm
      { (* `let f p1 .. pn = e`  desugars the params to `fun p1 .. pn -> e`.
           A type annotation is only kept for the param-less form in v1. *)
        let s_typ = match params with [] -> ty | _ -> None in
        { s_name = name; s_typ; s_def = (fun sc -> build_abs_params params e sc) } }

/* a let parameter: an ordinary binder, or a record pattern `{a; b = x}` (also
   parenthesized, as F* writes `let f ({a; b}) = …`) */
param:
  | b=binder
      { fun sc -> let (v, t, sc') = b sc in (v, t, sc', []) }
  | LBRACE fs=recordPatFields RBRACE
      { fun sc -> record_param fs sc }
  | LPAREN LBRACE fs=recordPatFields RBRACE RPAREN
      { fun sc -> record_param fs sc }

letAnnot:
  | /* empty */    { None }
  | COLON t=typ    { Some t }

branches:
  | b=branch %prec LOW_BRANCH { fun sc -> b sc }
  | b=branch bs=branches      { fun sc -> b sc @ bs sc }

/* A branch is one or more `|`-separated alternatives (or-pattern) sharing a guard
   and body; it yields one Ast branch per alternative. */
branch:
  | BAR ps=separated_nonempty_list(BAR, pattern) g=option(preceded(WHEN, term)) ARROW e=seqTerm
      { fun sc ->
          List.map (fun (pat, sc') ->
              { br_pat = pat;
                br_when = (match g with Some w -> Some (w sc') | None -> None);
                br_body = e sc' })
            (or_alternatives sc ps) }

/* Multi-scrutinee branches: a comma-separated tuple of patterns (≥2). Scope is
   threaded left-to-right through the patterns, then the guard/body see them all. */
multibranches:
  | b=multibranch %prec LOW_BRANCH { fun sc -> b sc }
  | b=multibranch bs=multibranches { fun sc -> b sc @ bs sc }

/* As `branch`: `|`-separated alternatives, each a tuple of patterns, one row each. */
multibranch:
  | BAR rows=separated_nonempty_list(BAR, patternTuple)
        g=option(preceded(WHEN, term)) ARROW e=seqTerm
      { fun sc ->
          List.map (fun (pats, sc') ->
              { r_pats = pats;
                r_when = (match g with Some w -> Some (w sc') | None -> None);
                r_body = e sc' })
            (or_alternatives sc rows) }

patternTuple:
  | p=pattern COMMA ps=separated_nonempty_list(COMMA, pattern)
      { fun sc ->
          List.fold_left (fun (acc, s) pf -> let (pp, s') = pf s in (acc @ [ pp ], s'))
            ([], sc) (p :: ps) }

tmIff:
  | l=tmImplies IFF r=tmIff  { fun sc -> mk_iff (l sc) (r sc) }
  | e=tmImplies              { e }

tmImplies:
  | l=tmDisj IMPLIES r=tmImplies { fun sc -> mk_imp (l sc) (r sc) }
  | e=tmDisj                     { e }

tmDisj:
  | l=tmDisj DISJ r=tmConj  { fun sc -> mk_or (l sc) (r sc) }
  | e=tmConj                { e }

tmConj:
  | l=tmConj CONJ r=tmCmp   { fun sc -> mk_and (l sc) (r sc) }
  | e=tmCmp                 { e }

tmCmp:
  | l=tmCmp op=cmpOp r=tmAdd { fun sc -> mk_app (Tm_fvar op) [l sc; r sc] }
  | e=tmAdd                  { e }

tmAdd:
  | l=tmAdd op=addOp r=tmMul { fun sc -> mk_app (Tm_fvar op) [l sc; r sc] }
  | e=tmMul                  { e }

tmMul:
  | l=tmMul op=mulOp r=tmPrefix { fun sc -> mk_app (Tm_fvar op) [l sc; r sc] }
  | e=tmPrefix                  { e }

tmPrefix:
  | TILDE e=tmPrefix { fun sc -> mk_not (e sc) }
  | MINUS e=tmPrefix { fun sc -> mk_app (Tm_fvar (lid_of_str "neg")) [e sc] }
  | e=appTerm        { e }

cmpOp:
  | EQUALS { eq_lid } | EQEQ { lid_of_str "==" } | NEQ { lid_of_str "<>" }
  | LT { lid_of_str "<" } | LE { lid_of_str "<=" }
  | GT { lid_of_str ">" } | GE { lid_of_str ">=" }
addOp:
  | PLUS { lid_of_str "+" } | MINUS { lid_of_str "-" }
mulOp:
  | STAR { lid_of_str "*" } | SLASH { lid_of_str "/" } | PERCENT { lid_of_str "%" }

appTerm:
  | f=appTerm a=atomicTerm { fun sc -> Tm_app (f sc, a sc) }
  | e=atomicTerm           { e }

atomicTerm:
  | i=INT    { fun _ -> Tm_const (C_int i) }
  | f=FLOAT  { fun _ -> Tm_const (C_float f) }
  | s=STRING { fun _ -> Tm_const (C_string s) }
  | TRUE     { fun _ -> mk_true }
  | FALSE    { fun _ -> mk_false }
  | id=IDENT  { fun sc -> resolve_tm sc id }
  | uid=UIDENT { fun _ -> Tm_fvar (lid_of_str uid) }
  | LPAREN RPAREN               { fun _ -> Tm_const C_unit }
  | LPAREN e=seqTerm RPAREN     { e }
  | LPAREN e=term SUBTYPE t=typ RPAREN { fun sc -> Tm_ascribed (e sc, t sc) }
  /* field access `e.f` → the projection `f e`; postfix, so `g s.f` is `g (f s)` and
     `s.origin.px` chains */
  | e=atomicTerm DOT f=IDENT
      { fun sc -> ignore (lookup_field f); mk_app (Tm_fvar (lid_of_str f)) [ e sc ] }
  | LBRACE fs=recordLitFields RBRACE
      { fun sc -> record_literal (List.map (fun (f, e) -> (f, e sc)) fs) }
  /* the subject is an application, not a full term: `{ s = x with … }` would be
     ambiguous with a literal's `s = x` */
  | LBRACE e=appTerm WITH fs=recordLitFields RBRACE
      { fun sc -> record_update (e sc) (List.map (fun (f, v) -> (f, v sc)) fs) }

/* `f = e` fields, `;`-separated, a trailing `;` allowed */
recordLitFields:
  | f=recordLitField                               { [ f ] }
  | f=recordLitField SEMICOLON                     { [ f ] }
  | f=recordLitField SEMICOLON fs=recordLitFields  { f :: fs }

recordLitField:
  | f=IDENT EQUALS e=term { (f, e) }

/* ===== Patterns : scope -> (pat * scope) ===== */
pattern:
  | uid=UIDENT args=nonempty_list(atomicPat)
      { fun sc ->
          let (sc', rps) =
            List.fold_left (fun (s, acc) a -> let (p, s') = a s in (s', p :: acc))
              (sc, []) args
          in
          (P_cons (lid_of_str uid, List.rev rps), sc') }
  | p=atomicPat { p }

atomicPat:
  | i=INT    { fun sc -> (P_const (C_int i), sc) }
  | f=FLOAT  { fun sc -> (P_const (C_float f), sc) }
  | s=STRING { fun sc -> (P_const (C_string s), sc) }
  | TRUE     { fun sc -> (P_const (C_bool true), sc) }
  | FALSE    { fun sc -> (P_const (C_bool false), sc) }
  | id=IDENT
      { fun sc -> if id = "_" then (P_wild (fresh_var "_"), sc)
                  else let v = fresh_var id in (P_var v, bind_tm sc id v) }
  | uid=UIDENT { fun sc -> (P_cons (lid_of_str uid, []), sc) }
  | LPAREN p=pattern RPAREN { p }
  | LBRACE fs=recordPatFields RBRACE { fun sc -> record_pattern fs sc }

/* `f = p` or a punned `f`, `;`-separated, a trailing `;` allowed */
recordPatFields:
  | f=recordPatField                               { [ f ] }
  | f=recordPatField SEMICOLON                     { [ f ] }
  | f=recordPatField SEMICOLON fs=recordPatFields  { f :: fs }

recordPatField:
  | f=IDENT EQUALS p=pattern { (f, Some p) }
  | f=IDENT                  { (f, None) }
