(*The search with the index within a key of the intro table
  (ai-artifacts/CONCEPT_DESIGN_B_REASONING.md 38.2, step 4; design.md 3.4, 5.3 and 7.3 in
  ai-artifacts/concept_A_within_key_index_design_2026-12-12).  Under the trace the search
  reads the key in full, so each rule of a fitting concept whose structure does not match says
  why (15.2 of CONCEPT_DESIGN_B_REASONING.md); without it the read leaves out the rules that are
  no candidates.  The discharge at the match takes the first entry that gives the premise in the
  order of the full read: the indexed read of the entries without premises is the full read
  with the others left out, in its order.  Each check is an assertion*)
theory Key_Index_Search_Test
  imports Search_Test
begin

concept 'a cgrp2 = "'a grp"

axiomatization tk :: "nat \<Rightarrow> 'a grp" and kd :: "'a grp \<Rightarrow> 'a grp" and dz :: "'a grp \<Rightarrow> 'a grp"
  where tk_1: "cgrp (tk 1)" and tk_2: "cgrp (tk 2)"
    and dz_lit: "grp X \<Longrightarrow> cgrp (dz X)"

declare tk_1 [concept_intro] and tk_2 [concept_intro] and dz_lit [concept_intro]

ML \<open>
local
  val ctxt = \<^context>;
  val goal = S.goal ctxt "cgrp (tk 3)";
  fun names entries = commas (map (S.entry_name ctxt) entries);
  val untraced = Seq.list_of (S.I.candidate_entry_seq ctxt goal);
  val lines =
    S.traced (fn () =>
      ignore (Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing}
        (Config.put Concept_Type.trace true ctxt) goal))
    |> filter (String.isSubstring "its structure does not match that of the goal");
in
val _ = S.expect
 [(*tk_1 has its simplified shape cgrp (tk (Suc 0)) beside it: simp writes 1 as Suc 0*)
  ("the trace: a line for each rule of the key whose structure does not match", "3",
    string_of_int (length lines)),
  ("the trace: the lines are those of tk_1 and tk_2", "true",
    Value.print_bool
      (exists (String.isSubstring "cgrp (tk 1)") lines andalso
        exists (String.isSubstring "cgrp (tk 2)") lines)),
  ("the read without the trace (candidate_entry_seq): no entry of the key", "", names untraced),
  ("the key read in full has tk_1 and tk_2", "true",
    Value.print_bool
      (subset (op =) (["tk_1", "tk_2"], map (S.entry_name ctxt) (S.I.entries_for ctxt goal))))]
end
\<close>

text \<open>The steps are those of the search without the trace: after the rule that closes the goal at
  once, the rules of the key are matched, to say why they do not apply, and give no step.  tv_v
  comes after tv_0; its step would count the solutions of its condition.\<close>

axiomatization tv :: "nat \<Rightarrow> 'a grp" and tw :: "'a grp \<Rightarrow> nat \<Rightarrow> bool"
  where tv_0: "cgrp (tv 0)" and tv_1: "cgrp (tv 1)"
    and tv_v: "tw X n \<Longrightarrow> cgrp X \<Longrightarrow> cgrp (tv n)"

declare tv_0 [concept_intro] and tv_1 [concept_intro] and tv_v [concept_intro]

lemma
  assumes "tw (tk 5 :: 'a grp) 0" and "tw (tk 6 :: 'a grp) 0"
  shows True
proof -
  ML_val \<open>
    val ctxt = Config.put Concept_Search.goal_limit 1 \<^context>;
    val goal = S.goal ctxt "cgrp (tv 0 :: 'a grp)";
    fun search trace =
      S.captured (fn () =>
        let
          val ctxt' = Config.put Concept_Type.trace trace ctxt;
          val (r, {goals, ...}) =
            Concept_Search.search_with_counts
              {max_distance = NONE, closing = Concept_Search.simplifier (SOME 400)} ctxt' goal;
        in string_of_int goals ^ " goals, " ^ S.result ctxt r end);
    val (traced, lines) = search true;
    val _ = S.expect
     [(*the simplified shape of tv_1 comes after tv_0*)
      ("the key in full", "tv_1, tv_0, {cgrp (tv (Suc 0))}, tv_v",
        commas (map (S.entry_name ctxt) (S.I.entries_for ctxt goal))),
      ("without the trace", "1 goals, found: cgrp (tv 0) by tv_0; conditions []", #1 (search false)),
      ("under the trace", "1 goals, found: cgrp (tv 0) by tv_0; conditions []", traced),
      ("under the trace, a rule after tv_0 that does not apply", "true",
        Value.print_bool
          (exists (fn line => String.isSubstring "cgrp (tv (Suc 0))" line andalso
              String.isSubstring "its structure does not match that of the goal" line) lines))];
  \<close>
  show ?thesis ..
qed

text \<open>kd A has three entries without premises that give grp (kd A) on their own concepts: those
  of cgrp (kd A), of cgrp2 (kd A), and of grp (kd A), which both give; kd B has entries that are
  no candidates there.  dz_lit has the concept premise grp (kd A) at the goal cgrp (dz (kd A)),
  which the discharge at the match closes.\<close>

lemma
  fixes A B :: "'a grp"
  assumes a1 [concept_intro]: "cgrp (kd A)" and a2 [concept_intro]: "cgrp2 (kd A)"
    and b1 [concept_intro]: "cgrp (kd B)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val thy = Proof_Context.theory_of ctxt;
    val w = Syntax.read_term ctxt "kd A";
    val (C', _, _) = the (S.I.dest_fact thy (Syntax.read_prop ctxt "grp (kd A)"));
    fun structure_of ({rule, ...}: S.I.entry) = #3 (the (S.I.dest_fact thy (Thm.concl_of rule)));
    fun same (e: S.I.entry, e': S.I.entry) =
      #concept e = #concept e' andalso Thm.eq_thm_prop (#rule e, #rule e');
    val full = S.I.entries_without_premises_in_full ctxt w;
    val indexed = S.I.entries_without_premises ctxt w;
    (*those that give grp (kd A), as the discharge at the match tries each: matched on its own
      concept at kd A, then along parent edges*)
    val giving =
      filter (fn (entry: S.I.entry) =>
        let val (X, c, _) = the (S.I.dest_fact thy (Thm.concl_of (#rule entry))) in
          is_some
            (S.I.match_rule ctxt {trace = false}
              (HOLogic.mk_Trueprop (Concept_Package.holds c w)) entry) andalso
          exists (fn (D, _) => D = C') (Concept_Package.steps_in_search thy (X, w) w)
        end) full;
    val hyps =
      (case
        Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt
          (S.goal ctxt "cgrp (dz (kd A))")
       of
        S.I.Found {value, ...} => Thm.hyps_of (Concept_Search.prove ctxt value)
      | S.I.Failed _ => []);
    fun shown ts = commas (sort_strings (map (S.show ctxt) ts));
    val _ = S.expect
     [("the indexed read is the full read without the entries on kd B, in its order", "true",
        Value.print_bool
          (eq_list same (indexed, filter (fn e => structure_of e aconv w) full) andalso
            length indexed < length full)),
      ("two entries or more give the premise", "true",
        Value.print_bool (length giving >= 2)),
      ("the premise is discharged at the match",
        "1 goals, found: cgrp (dz (kd A)) by dz_lit; conditions []",
        S.counted ctxt "cgrp (dz (kd A))"),
      ("the discharge takes the first entry of the full read that gives the premise",
        shown (Thm.hyps_of (#rule (hd giving))), shown hyps)];
  \<close>
  show ?thesis ..
qed

end
