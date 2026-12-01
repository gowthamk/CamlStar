(* main.ml — the `camlstar` driver: parse -> infer -> specialize -> infer -> check ->
   (optionally) solve.

   Usage: camlstar [--print-vcs] [--solve] [--dump-smt DIR] FILE.cst

   Runs the pipeline and prints a summary. Flags:
     --print-vcs   write FILE.vcs (the generated sequents) beside the source
     --solve       discharge each VC with z3 and report verified/failed/unknown
     --hide-passed with --solve: print only the VCs that did not verify (the summary
                   line still counts them all)
     --hide-instantiations  with --solve: omit the instantiated-terms list from each
                   unverified VC's report
     --dump-smt D  write each VC's SMT-LIB2 query to D/<reason>_<i>.smt2
     --no-cex      with --solve: report an unverified VC as `failed` with its location
                   only (no branch, hypotheses, countermodel or instantiated terms)
     --solver S    the SMT solver: z3 (default) or cvc5
   Exits nonzero on a parse/type/check error, or (with --solve) if any VC is not
   verified. *)

let vcs_path (src : string) : string =
  if Filename.check_suffix src ".cst" then Filename.chop_suffix src ".cst" ^ ".vcs"
  else src ^ ".vcs"

(* ===== the "instantiated terms" list =====
   The ground applied subterms (user functions / constructors) a VC already materialises
   as witnesses (computed by [Smtlib.ledger_terms], shared with --dump-smt). It is the
   dedup / saturation check for instantiate! hints: a candidate already listed is present
   (a stuck application's one-step fix is, by construction, absent from it). *)

(* Orient the agent: the VC's source span (which lemma in a large file), the arm it
   belongs to (the constructor discriminators among its hypotheses, in path order, e.g.
   `Add e1 e2 / Ok v1 / Ok v2`) and the branch's hypotheses (discriminators +
   recursive/lemma calls + guards) — the latter otherwise only reachable via --print-vcs. *)
let print_context (ctors : string list) (vc : Vc.t) : unit =
  (* distinct variables that share a source name print apart, as in the countermodel *)
  Ast.with_var_display (Vc.display_names vc) @@ fun () ->
  let rec flatten t acc = match t with Ast.Tm_app (f, a) -> flatten f (a :: acc) | _ -> (t, acc) in
  let discriminator h =
    match flatten h [] with
    | Ast.Tm_fvar l, [ Ast.Tm_var _; rhs ] when Ast.lid_eq l Ast.eq_lid ->
      (match flatten rhs [] with
       | Ast.Tm_fvar c, _ when List.mem c.Ast.bname ctors -> Some (Ast.string_of_term rhs)
       | _ -> None)
    | _ -> None
  in
  Printf.printf "  • Location: %s\n%!" (Ast.string_of_range vc.Vc.range);
  (match List.filter_map discriminator vc.Vc.hyps with
   | [] -> ()
   | ds -> Printf.printf "  • Branch: %s\n%!" (String.concat " / " ds));
  Printf.printf "  • Hypotheses:\n%!";
  (match vc.Vc.hyps with
   | [] -> Printf.printf "    (none)\n%!"
   | hs ->
     List.iter
       (fun h ->
         (* a hypothesis that solving unfolded: its written form, then the unfolding *)
         match List.find_opt (fun (_, u) -> u = h) vc.Vc.as_written with
         | Some (w, _) ->
           Printf.printf "    %s\n      ≡ %s\n%!" (Ast.string_of_term w) (Ast.string_of_term h)
         | None -> Printf.printf "    %s\n%!" (Ast.string_of_term h))
       hs);
  (* the goal — always, so an assert's VC says which assertion it is; with its written
     form when solving peeled or unfolded it into something else *)
  Printf.printf "  • Goal: %s\n%!" (Ast.string_of_term vc.Vc.goal);
  match vc.Vc.goal_as_written with
  | Some w -> Printf.printf "      (from %s)\n%!" (Ast.string_of_term w)
  | None -> ()

let print_ledger (vc : Vc.t) : unit =
  Printf.printf "  • Instantiated terms:\n%!";
  let terms = Smtlib.ledger_terms vc in
  Ast.with_var_display (Vc.display_names vc) @@ fun () ->
  match terms with
  | [] -> Printf.printf "  (none)\n%!"
  | ts -> List.iter (fun t -> Printf.printf "    %s\n%!" (Ast.string_of_term t)) ts

let () =
  let print_vcs = ref false in
  let solve = ref false in
  let hide_passed = ref false in
  let hide_insts = ref false in
  let dump_smt = ref None in
  let cegqi = ref true in
  let fuel = ref 3 in
  let trace = ref false in
  let timeout = ref 10000 in
  let no_cex = ref false in
  let solver = ref Smt.Z3 in
  let file = ref None in
  let args = Sys.argv in
  let i = ref 1 in
  while !i < Array.length args do
    (match args.(!i) with
     | "--print-vcs" -> print_vcs := true
     | "--solve" -> solve := true
     | "--hide-passed" -> hide_passed := true
     | "--hide-instantiations" -> hide_insts := true
     | "--dump-smt" -> incr i; if !i < Array.length args then dump_smt := Some args.(!i)
     | "--no-cegqi" -> cegqi := false
     | "--cegqi-trace" -> trace := true
     | "--fuel" -> incr i; if !i < Array.length args then fuel := int_of_string args.(!i)
     | "--timeout" -> incr i; if !i < Array.length args then timeout := int_of_string args.(!i)
     | "--no-cex" -> no_cex := true
     | "--solver" ->
       incr i;
       (match if !i < Array.length args then Smt.solver_of_string args.(!i) else None with
        | Some s -> solver := s
        | None ->
          prerr_endline "camlstar: --solver expects z3 or cvc5";
          exit 2)
     | arg -> file := Some arg);
    incr i
  done;
  match !file with
  | None ->
    prerr_endline
      "usage: camlstar [--print-vcs] [--solve] [--dump-smt DIR] \
        [--no-cegqi] [--fuel N] [--cegqi-trace] [--timeout MS] [--no-cex] [--hide-passed] \
        [--hide-instantiations] [--solver z3|cvc5] <file.cst>";
    exit 2
  | Some fn ->
    (try
       let parsed = Parse.parse_file fn in
       let typed = Infer.infer_module parsed in
       let m = Infer.infer_module (Specialize.specialize_module ~typed parsed) in
       let vcs = Check.check_module m in
       if !print_vcs then begin
         let out = vcs_path fn in
         let oc = open_out out in
         Printf.fprintf oc "(* %d verification conditions for %s *)\n\n" (List.length vcs) fn;
         List.iter (fun vc -> output_string oc (Vc.string_of_t vc); output_char oc '\n') vcs;
         close_out oc;
         Printf.printf "wrote %d VCs to %s\n%!" (List.length vcs) out
       end;
       if !solve || !dump_smt <> None then begin
         (* --no-cex: what a verifier without countermodels prints for a failed query —
            that it failed, and where. Saturated, fuel-exhausted and timed-out VCs are
            all `failed`; the engine runs exactly as without the flag. *)
         let label v =
           match v with
           | (Smt.Saturated _ | Smt.Fuel_exhausted _ | Smt.Unknown) when !no_cex -> "failed"
           | _ -> Smt.string_of_verdict v
         in
         let verified = ref 0 and failed = ref 0 and unknown = ref 0 and errored = ref 0 in
         let ctors =
           List.concat_map
             (fun se -> match se.Ast.sig_el with
                | Ast.Sig_inductive ind ->
                  List.map (fun dc -> dc.Ast.dc_name.Ast.bname) ind.Ast.ind_ctors
                | _ -> [])
             m.Ast.mod_decls
         in
         (* printed as each VC is decided, not after the whole file: a large file takes
            minutes, and its first results are useful long before the last *)
         let report i (vc, v) =
             (match v with
              | Smt.Verified -> incr verified
              | Smt.Saturated _ -> incr failed
              | Smt.Fuel_exhausted _ -> incr unknown
              | Smt.Unknown -> incr unknown
              | Smt.Solver_error _ -> incr errored);
             (* --hide-passed: a large file's verified VCs bury the few that need reading *)
             if !solve && not (!hide_passed && v = Smt.Verified) then begin
               Printf.printf "  [VC#%s: %s] %s\n%!" (string_of_int @@ i+1)
                                  (label v) vc.Vc.reason;
               match v with
               | (Smt.Saturated _ | Smt.Fuel_exhausted _ | Smt.Unknown) when !no_cex ->
                 Printf.printf "  • Location: %s\n%!" (Ast.string_of_range vc.Vc.range)
               | Smt.Saturated cex | Smt.Fuel_exhausted cex ->
                 print_context ctors vc;
                 Printf.printf "  • Counterexample:\n%s\n%!" (Cex.to_json cex);
                 if not !hide_insts then print_ledger vc
               | Smt.Unknown -> print_context ctors vc
               | _ -> ()
             end
         in
         let results =
           Smt.solve_module ?dump_dir:!dump_smt ~solver:!solver ~cegqi:!cegqi ~fuel:!fuel ~trace:!trace
             ~timeout_ms:!timeout ~on_result:report m vcs
         in
         Printf.printf "%d verified, %d failed, %d unknown, %d errors (of %d VCs); %d solver call(s)\n%!"
           !verified !failed !unknown !errored (List.length results) (Smt.solver_calls ());
         (*if !failed > 0 || !unknown > 0 then
           (if not !no_cex then print_endline
             "note: unverified VCs may be spurious \
              (relational abstraction overapproximates functions)");*)
         if !failed > 0 || !unknown > 0 || !errored > 0 then exit 1
       end
       else
         Printf.printf "%d VCs generated, 0 type errors\n%!" (List.length vcs)
     with
     | Parse.Parse_error (msg, r) ->
       Printf.eprintf "%s:%d:%d: parse error: %s\n"
         r.Ast.file (fst r.Ast.rstart) (snd r.Ast.rstart) msg;
       exit 1
     | Infer.Type_error msg ->
       Printf.eprintf "type error: %s\n" msg;
       exit 1
     | Check.Check_error msg ->
       Printf.eprintf "check error: %s\n" msg;
       exit 1
     | Axioms.Quantified_def_error msg ->
       Printf.eprintf "error: %s\n" msg;
       exit 1
     | Specialize.Specialize_error msg ->
       Printf.eprintf "specialization error: %s\n" msg;
       exit 1)
