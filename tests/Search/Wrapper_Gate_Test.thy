theory Wrapper_Gate_Test
  imports Closing_Test
begin

text \<open>When the end of a search runs a condition of the result, and when it runs it once more
  under the premises in force in their forms.  The closing counts its runs; a procedure of the
  selector Simpset on wgmark _ counts the forms made of the premise that has it, which is
  written otherwise than its form (okcore G against mon.carrier (grp.mon G)).  The comments say
  how many of the runs are at the end; the others are those of the search before it.  The
  counting closing (lookup only) starts no search, so a subgoal runs once in the search: where
  a condition is read for the result, in another situation, the run at its step is taken.  The
  marker and the counters are this theory's own, not wmark of Closing_Test: the proofs of the
  two theories run at the same time.\<close>

axiomatization wgmark :: "'a \<Rightarrow> bool"
    and wgb :: "'a grp \<Rightarrow> 'a grp" and wge :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wgj :: "'a grp \<Rightarrow> 'a grp" and wgk :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wgt :: "'a grp \<Rightarrow> 'a grp" and wgx :: "'a grp \<Rightarrow> 'a grp"
    and wge2 :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp" and wgy :: "'a grp \<Rightarrow> 'a grp"
    and wq2 :: "'a set \<Rightarrow> bool" and wq3 :: "'a grp \<Rightarrow> bool" and wqr :: "'a grp \<Rightarrow> 'a grp"
  where wgb_at: "(\<And>i. i \<in> big G \<Longrightarrow> cgrp (wge G i)) \<Longrightarrow> cgrp (wgb G)"
    and wge_a: "wP i \<Longrightarrow> cgrp (wge G i)"
    and wgj_at: "(\<And>i. i \<in> big G \<Longrightarrow> cgrp (wgk G i)) \<Longrightarrow> cgrp (wgj G)"
    and wgk_a: "wfoo i \<Longrightarrow> cgrp (wgk G i)"
    and wgk_b: "wR i i \<Longrightarrow> cgrp (wgk G i)"
    and wgt_at: "(\<And>i. i \<in> okcore G \<Longrightarrow> cgrp (wje2 G i)) \<Longrightarrow>
      (\<And>j. j \<in> okcore G \<Longrightarrow> cgrp (wgk G j)) \<Longrightarrow> cgrp (wgt G)"
    and wgx_at: "(\<And>i. i \<in> okcore G \<Longrightarrow> cgrp (wge2 G i)) \<Longrightarrow> cgrp (wgx G)"
    \<comment> \<open>a rule in mixed words: its condition speaks of the hypothesis of the wrapper as shown\<close>
    and wge2_a: "i \<in> mon.carrier (grp.mon G) \<or> wP i \<Longrightarrow> cgrp (wge2 G i)"
    \<comment> \<open>beside the wrapper, a condition that the selector Simpset makes True\<close>
    and wgy_at: "(\<And>i. i \<in> big G \<Longrightarrow> cgrp (wgk G i)) \<Longrightarrow> trucond G \<Longrightarrow> cgrp (wgy G)"
    \<comment> \<open>a condition that a simp rule rewrites only as the rule writes it\<close>
    and wqr_a: "wq2 (okcore G) \<Longrightarrow> cgrp (wqr G)"
    and wq2_eq: "wq2 (okcore G) = (wq3 G \<and> True)"

declare wgb_at [concept_intro] and wge_a [concept_intro] and wgj_at [concept_intro]
  and wgk_a [concept_intro] and wgk_b [concept_intro] and wgt_at [concept_intro]
  and wgx_at [concept_intro] and wge2_a [concept_intro] and wgy_at [concept_intro]
  and wqr_a [concept_intro]

ML \<open>
  val wgmark_runs = Unsynchronized.ref 0;
  val wg_solver_runs = Unsynchronized.ref 0;
\<close>

simproc_setup passive wgmark_count ("wgmark x") =
  \<open>K (fn _ => fn _ => (Unsynchronized.inc wgmark_runs; NONE))\<close>

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_proc \<^simproc>\<open>wgmark_count\<close>))\<close>

lemma
  fixes G :: "'a grp" and H :: "'a set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    (*the closing lookup_only, counting its runs*)
    val counted: Concept_Search.closing =
      {solver =
        Simplifier.mk_solver "counted" (fn ctxt' => fn i =>
          (Unsynchronized.inc wg_solver_runs;
           Raw_Simplifier.solver ctxt' Concept_Search.lookup_solver i)),
       bound = NONE};
    fun counts ctxt' s =
      let
        val _ = wg_solver_runs := 0;
        val _ = wgmark_runs := 0;
        val result =
          (case
            Concept_Search.search {max_distance = NONE, closing = counted} ctxt' (S.goal ctxt' s)
           of
            C.I.Found {value, ...} =>
              "[" ^ commas (map (S.show ctxt') (#conditions (Concept_Search.tidy ctxt' value))) ^
              "]"
          | C.I.Failed _ => "nothing found");
      in
        "runs " ^ string_of_int (! wg_solver_runs) ^ ", forms " ^ string_of_int (! wgmark_runs) ^
          ", " ^ result
      end;
    val marked = C.assuming ctxt ["\<And>i. i \<in> okcore G \<Longrightarrow> wgmark i"];
    val shown = "mon.carrier (grp.mon G)";
    (*the same as the trace prints it to the user, in the notation of concepts*)
    val shown_in_trace = "carrier\<^bsub>G\<^esub>";
    val joined = "[\<And>i. i \<in> " ^ shown ^ " \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G]";
    val _ = S.expect
     [(*at the end: the run under the premise as written, then the one under its form*)
      ("joined, open, a premise written otherwise than its form",
        "runs 4, forms 1, " ^ joined, counts marked "cgrp (wjw2 G)"),
      (*at the end: one run; no premise has a form that differs*)
      ("joined, open, no premise", "runs 3, forms 0, " ^ joined, counts ctxt "cgrp (wjw2 G)"),
      (*at the end: one run, which closes it*)
      ("joined, closed by a premise as shown, beside a premise written otherwise",
        "runs 3, forms 0, []",
        counts
          (C.assuming ctxt
            ["\<And>i. i \<in> " ^ shown ^ " \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G",
             "\<And>i. i \<in> okcore G \<Longrightarrow> wgmark i"])
          "cgrp (wjw2 G)"),
      (*at the end: none; as shown it is as written, and where it was read the run at its step
        was taken*)
      ("not joined, under a wrapper shown as written, open",
        "runs 1, forms 0, [\<And>i. i \<in> big G \<Longrightarrow> wP i]", counts marked "cgrp (wgb G)"),
      (*at the end: the run as shown, then the one under the form*)
      ("not joined, under a rewritten wrapper, open",
        "runs 3, forms 1, [\<And>i. i \<in> " ^ shown ^ " \<Longrightarrow> i \<in> big G]",
        counts marked "cgrp (wkw G)"),
      (*at the end: one run; the result shows nothing otherwise than its rules write it*)
      ("joined, under a wrapper shown as written, open, beside a condition shown as True",
        "runs 4, forms 0, [\<And>i. i \<in> big G \<Longrightarrow> wfoo i \<or> wR i i]",
        counts marked "cgrp (wgy G)"),
      ("joined, under a wrapper shown as written, open",
        "runs 3, forms 0, [\<And>i. i \<in> big G \<Longrightarrow> wfoo i \<or> wR i i]",
        counts marked "cgrp (wgj G)"),
      (*at the end: two runs on each condition; the form made once*)
      ("two joined, under rewritten wrappers, open",
        "runs 8, forms 1, [\<And>i. i \<in> " ^ shown ^ " \<Longrightarrow> i \<in> big G \<or> i \<in> " ^
          "wsmall G, \<And>j. j \<in> " ^ shown ^ " \<Longrightarrow> wfoo j \<or> wR j j]",
        counts marked "cgrp (wgt G)"),
      (*the hypothesis of the wrapper as shown gives the condition; whether a premise is in
        force does not matter*)
      ("a rule in mixed words, no premise, lookup", "[]; proved: cgrp (wgx G)",
        C.left C.lookup ctxt "cgrp (wgx G)"),
      ("a rule in mixed words, no premise, rewriting", "[]; proved: cgrp (wgx G)",
        C.left C.full ctxt "cgrp (wgx G)"),
      ("a rule in mixed words, an unrelated premise, rewriting", "[]; proved: cgrp (wgx G)",
        C.left C.full (C.assuming ctxt ["cyclic H"]) "cgrp (wgx G)"),
      (*closed by the second run: its subgoal has the premise in its form, in place of the
        premise as written*)
      ("the trace of a condition closed under the premise in its form",
        "a condition was closed by concept_fact lookup:\n  condition: " ^
          "(\<And>i. i \<in> " ^ shown_in_trace ^ " \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G) " ^
          "\<Longrightarrow> (\<And>i. i \<in> " ^ shown_in_trace ^ " \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G)",
        C.trace C.lookup
          (C.assuming ctxt ["\<And>i. i \<in> okcore G \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G"])
          "cgrp (wjw2 G)"),
      (*both runs reach the bound of one simplifier step (on the intersection of a set with
        itself, which the premise has as written and in its form): the trace says the first,
        under the premise as written.  The selector Simpset leaves the intersection*)
      ("the trace where both runs reach a bound",
        "the simplification of a condition stopped: it reached its bound of 1 simplifier " ^
          "step\n  simplifying: (\<And>i. i \<in> okcore G \<Longrightarrow> wgmark i \<and> " ^
          "wgmark (okcore G \<inter> okcore G)) \<Longrightarrow> " ^
          "(\<And>i. i \<in> " ^ shown_in_trace ^ " \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G)",
        C.trace (Concept_Search.simplifier (SOME 1))
          (C.assuming ctxt ["\<And>i. i \<in> okcore G \<Longrightarrow> wgmark i \<and> wgmark (okcore G \<inter> okcore G)"])
          "cgrp (wjw2 G)"),
      (*only the second run reaches the bound: the form of the premise has the intersection of a
        set with itself, which the simplifier takes a step on, and the premise as written has
        none*)
      ("the trace where only the second run reaches a bound",
        "the simplification of a condition stopped: it reached its bound of 1 simplifier " ^
          "step\n  simplifying: (\<And>i. i \<in> " ^ shown_in_trace ^ " \<Longrightarrow> wgmark i \<and> wgmark (" ^
          shown_in_trace ^ " \<inter> " ^ shown_in_trace ^ ")) \<Longrightarrow> (\<And>i. i \<in> " ^ shown_in_trace ^
          " \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G)",
        C.trace (Concept_Search.simplifier (SOME 1))
          (C.assuming ctxt
            ["\<And>i. i \<in> okcore G \<Longrightarrow> wgmark i \<and> wgmark (okcore G \<inter> mon.carrier (grp.mon G))"])
          "cgrp (wjw2 G)"),
      (*where a condition is read: as shown it gives the simplifier nothing; as the rule writes
        it, wq2_eq takes a step and reaches the bound, which the trace says*)
      ("the trace where only the second attempt at a condition reaches a bound",
        "the simplification of a condition stopped: it reached its bound of 1 simplifier " ^
          "step\n  simplifying: wq2 (okcore G)",
        C.trace (Concept_Search.simplifier (SOME 1)) (Simplifier.add_simp @{thm wq2_eq} ctxt)
          "cgrp (wqr G)")];
  \<close>
  show ?thesis ..
qed

end
