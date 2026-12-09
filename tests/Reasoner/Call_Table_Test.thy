(*One table of the concept cache for one call of the method concept_fact
  (WITH_CONCEPT_CACHE_PLAN.md 4.10): the search that the form of a goal starts outside the main
  search is given by the record of the same search inside it.  The counts go to
  call_table_test.out next to this theory*)
theory Call_Table_Test
  imports Concept.Concept
begin

text \<open>A rule of the selector Simpset whose condition is a fact of the base concept: making a
  form with it, concept_condition closes the condition by a search.\<close>

concept 'a pmon = carrier :: "'a set" + one :: 'a + assumes unit: "one \<in> carrier"

consts probe :: "'a pmon \<Rightarrow> 'a pmon"
axiomatization where probe_eq: "concept X \<Longrightarrow> probe X = X"

text \<open>A procedure of the selector Simpset that counts its visits to probe X and rewrites
  nothing: each visit is the making of a form of the goal.\<close>

ML \<open>val probe_visits = Unsynchronized.ref 0\<close>

simproc_setup passive probe_seen ("probe X") =
  \<open>fn _ => fn _ => fn _ => (Unsynchronized.inc probe_visits; NONE)\<close>

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset
  (Simplifier.add_simp @{thm probe_eq} #>
   Simplifier.add_proc \<^simproc>\<open>probe_seen\<close>))\<close>

ML \<open>
  val out_path =
    Path.append (Resources.master_directory \<^theory>) (Path.basic "call_table_test.out");
  val _ = File.write out_path "";
  fun out s = File.append out_path (s ^ "\n");
  (*the searches made by f on ctxt that the cache did not give*)
  fun made_by f ctxt =
    let val made = Unsynchronized.ref 0
    in f (Concept_Search.count_made_for_tests made ctxt); ! made end;
  fun wrapped f ctxt = #1 (Concept.with_concept_cache (fn c => fn () => (f c, c)) ctxt ());
  (*one call of the method on the goal s: instantiating, leaving conditions*)
  fun call s ctxt =
    let
      val goal = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s;
      val args =
        {instantiate = true, conditions = true, max_distance = NONE, warn_goal_limit = false};
    in
      Goal.init (Thm.cterm_of ctxt goal)
      |> Concept_Fact.concept_fact_tac args ctxt 1 |> Seq.pull |> ignore
    end;
  fun check name b = if b then () else error ("call table test: " ^ name);
\<close>

text \<open>The goal has a schematic variable and no rule proves it; a fact of pmon is in the
  context.  The main search makes the form of the goal, so concept_condition searches for
  concept G.  Outside the main search, the instantiations from the fact make the form again,
  with the same search: in the table of the call it is given, so the call makes as many
  searches as in a wrapping table.  Without a table for the call it would make one more.\<close>

lemma
  fixes H :: "nat pmon"
  assumes h [extract_concepts]: "pmon H"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val goal = "pmon (probe (?G :: nat pmon))";
    val _ = probe_visits := 0;
    val n = made_by (call goal) ctxt;
    val visits = ! probe_visits;
    val n_wrapped = made_by (wrapped (call goal)) ctxt;
    val _ =
      out ("one call: the form of the goal made " ^ string_of_int visits ^ " times, " ^
        string_of_int n ^ " searches made; in a wrapping table " ^ string_of_int n_wrapped);
    val _ = check "the form of the goal is made inside the main search and after it" (visits = 2);
    val _ = check "the searches of one call share one table" (n = n_wrapped);
  \<close>
  show ?thesis ..
qed

end
