(*Concept_Type.unless_prover_called itself.  The rewrite rule c2 has a condition, so the
  selector Simpset calls its prover on hh2 (kk a)*)
theory G8_Entry
  imports G_World
begin

ML \<open>G.start \<^theory>\<close>

axiomatization hh2 dd2 :: "int monoid \<Rightarrow> int monoid" and kk :: "nat \<Rightarrow> int monoid"
  where c2: "concept M \<Longrightarrow> hh2 M = dd2 M"
setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms c2}))\<close>

ML \<open>
  val ctxt0 = G.fixed [("a", "nat")] \<^context>;
  val ct = Thm.cterm_of ctxt0 (Syntax.read_term ctxt0 "hh2 (kk a)");
  fun conv c = Concept_Type.selector_conv c ct;
  val entry = Concept_Type.unless_prover_called;
  fun check name ok =
    (G.note \<^theory> ((if ok then "PASS" else "FAIL") ^ " | " ^ name);
     if ok then () else error ("FAIL: " ^ name));

  val _ = check "a run without the prover gives its result"
    (case entry (K 1) ctxt0 of SOME (Exn.Res 1) => true | _ => false);
  val reached = Unsynchronized.ref false;
  val _ = check "a call of the prover ends the run"
    (is_none (entry (fn c => (conv c; reached := true)) ctxt0) andalso not (! reached));
  val _ = check "the run is dropped though it caught the exception"
    (is_none (entry (fn c => ignore (try conv c)) ctxt0));
  val _ = check "the call is noted on every run around"
    (is_none (entry (entry conv) ctxt0));
  val _ = check "a finished run does not stop the prover"
    (case entry I ctxt0 of SOME (Exn.Res c) => can conv c | _ => false);
\<close>

end
