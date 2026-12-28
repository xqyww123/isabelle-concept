(*the discharge at the match (5 of the item-rules plan): a concept premise of a rule that a fact
  in hand gives is closed where the rule is matched and is no goal*)
theory Discharge_Test
  imports Search_Test
begin

text \<open>dl_lit, dm_lit and dq_all have one concept premise each.  dt_a and dt_b both give
  cgrp (dt G): dt_b closes it at once where grp G is in hand (its premise along the view of the
  major parent), dt_a leaves the goal cgrp G, which nothing proves; the order of the theorems
  puts dt_a first.  dr_r leaves the
  variable K, whose value the condition drel K G gives.\<close>

axiomatization dl :: "'a grp \<Rightarrow> 'a grp" and dm :: "'a mon \<Rightarrow> 'a grp"
    and dq :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp" and dp :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
    and dt :: "'a grp \<Rightarrow> 'a grp" and dr :: "'a grp \<Rightarrow> 'a grp" and fq :: "'a grp \<Rightarrow> 'a grp"
    and drel :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool" and dw :: "'a grp \<Rightarrow> 'a grp" and dwc :: bool
  where dl_lit: "grp G \<Longrightarrow> cgrp (dl G)"
    and dm_lit: "mon M \<Longrightarrow> cgrp (dm M)"
    and dq_all: "(\<And>i. grp (F i)) \<Longrightarrow> cgrp (dq F)"
    and dt_a: "cgrp G \<Longrightarrow> cgrp (dt G)"
    and dt_b: "mon (grp.mon G) \<Longrightarrow> cgrp (dt G)"
    and dr_r: "grp (fq K) \<Longrightarrow> drel K G \<Longrightarrow> cgrp (dr G)"
    and dw_at: "(grp X \<and> dwc \<Longrightarrow> cgrp (dl X)) \<Longrightarrow> cgrp (dw X)"

declare dl_lit [concept_intro] and dm_lit [concept_intro] and dq_all [concept_intro]
declare dt_a [concept_intro] and dt_b [concept_intro] and dr_r [concept_intro]
declare dw_at [concept_intro]

lemma
  fixes G K H0 H1 X :: "'a grp" and F :: "nat \<Rightarrow> 'a grp" and A B C :: "'a grp" and P :: bool
    and j :: nat
  assumes g [concept_intro]: "grp G" and k [concept_intro]: "cgrp K"
    and fa [concept_intro]: "\<And>i. grp (F i)" and fp [concept_intro]: "P \<Longrightarrow> grp H0"
    and fc [concept_intro]: "grp (dp A C)" and fqa [concept_intro]: "\<And>S :: 'a grp. grp (fq S)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    (*ctxt with these facts in hand, stated as the assumptions of a statement are: they come in
      through the hook (as in Search_Values_Test)*)
    fun stating props ctxt =
      ctxt
      |> Proof_Context.set_stmt true
      |> Proof_Context.add_assms_cmd Assumption.assume_export
          [((Binding.empty, []), map (rpair []) props)]
      |> #2
      |> Proof_Context.restore_stmt ctxt;
    (*the hypotheses of the theorem of what a search finds*)
    fun hyps_of ctxt' s =
      (case
        Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt'
          (S.goal ctxt' s)
       of
        S.I.Found {value, ...} =>
          commas (map (S.show ctxt') (Thm.hyps_of (Concept_Search.prove ctxt' value)))
      | S.I.Failed _ => "none");
    (*grp H1 as a premise of the simplifier: its entry is in hand only while that premise is
      in force (as Table_8 of concept B1 makes one)*)
    val p1 = #1 (Thm.assume_hyps (Thm.cterm_of ctxt (Syntax.read_prop ctxt "grp H1")) ctxt);
    val collected =
      S.I.destruct_assms {safe_intro = false, notation = false, masked_entries = true}
        S.I.Internal_Call [p1] ctxt;
    fun in_force ths =
      Simplifier.add_prems ths (Simplifier.put_simpset (Simplifier.simpset_of ctxt) collected);
    (*what a search finds, with the proposition of its theorem*)
    fun proved s =
      (case
        Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt
          (S.goal ctxt s)
       of
        S.I.Found {value, ...} =>
          \<^try>\<open>
            S.derivation ctxt (#derivation value) ^ " |- " ^
              S.show ctxt (Thm.prop_of (Concept_Search.prove ctxt value))
            catch exn => "RAISED " ^ Runtime.exn_message exn\<close>
      | S.I.Failed _ => "none");
    val _ = S.expect
     [(*the premise is a fact in hand as it stands: the goal is the one goal told*)
      ("literal", "1 goals, found: cgrp (dl G) by dl_lit; conditions []",
        S.counted ctxt "cgrp (dl G)"),
      ("literal, the theorem", "cgrp (dl G) by dl_lit |- cgrp (dl G)", proved "cgrp (dl G)"),
      (*grp K by the refinement cgrp K: one step of entailment*)
      ("a refinement", "1 goals, found: cgrp (dl K) by dl_lit; conditions []",
        S.counted ctxt "cgrp (dl K)"),
      ("a refinement, the theorem", "cgrp (dl K) by dl_lit |- cgrp (dl K)", proved "cgrp (dl K)"),
      (*mon (grp.mon G) by grp G along the view of the major parent: the term below the view*)
      ("a view", "1 goals, found: cgrp (dm (grp.mon G)) by dm_lit; conditions []",
        S.counted ctxt "cgrp (dm (grp.mon G))"),
      ("a view, the theorem", "cgrp (dm (grp.mon G)) by dm_lit |- cgrp (dm (grp.mon G))",
        proved "cgrp (dm (grp.mon G))"),
      (*the fact opened at its universal quantification, at j*)
      ("a quantified fact", "1 goals, found: cgrp (dl (F j)) by dl_lit; conditions []",
        S.counted ctxt "cgrp (dl (F j))"),
      ("a quantified fact, the theorem", "cgrp (dl (F j)) by dl_lit |- cgrp (dl (F j))",
        proved "cgrp (dl (F j))"),
      (*G0_grp, a fact of the theory without premises*)
      ("a fact of the theory", "1 goals, found: cgrp (dl G0) by dl_lit; conditions []",
        S.counted ctxt "cgrp (dl G0)"),
      ("a fact of the theory, the theorem", "cgrp (dl G0) by dl_lit |- cgrp (dl G0)",
        proved "cgrp (dl G0)"),
      (*a fact under a mask that holds: discharged, and the theorem rests on the premise*)
      ("a fact under a mask that holds", "1 goals, found: cgrp (dl H1) by dl_lit; conditions []",
        S.counted (in_force [p1]) "cgrp (dl H1)"),
      ("a fact under a mask that holds, the hypotheses of the theorem", "grp H1",
        hyps_of (in_force [p1]) "cgrp (dl H1)"),
      (*the same where the premise is not in force: no fact in hand, grp H1 is a goal*)
      ("a fact under a mask that does not hold", "2 goals, no plan",
        S.counted (in_force []) "cgrp (dl H1)"),
      (*a fact with a premise is no fact in hand: grp H0 is a goal, and fp leaves P*)
      ("a fact with a premise",
        "2 goals, found: cgrp (dl H0) by dl_lit [(grp H0 by {P \<Longrightarrow> grp H0} [cond P])]; " ^
          "conditions [P]",
        S.counted ctxt "cgrp (dl H0)"),
      (*a premise that itself carries !! stays a goal, which fa closes*)
      ("a premise that carries !!",
        "2 goals, found: cgrp (dq F) by dq_all [!!i_. (grp (F i_) by {grp (F ?i)})]; " ^
          "conditions []",
        S.counted ctxt "cgrp (dq F)"),
      (*a premise with a variable of the goal is no fact in hand: grp ?X is a goal, and the
        variables of a goal are never given values*)
      ("a premise with a variable of the goal", "2 goals, no plan",
        S.counted ctxt "cgrp (dl ?X)"),
      (*a premise with a variable that the rule leaves: grp (fq ?K) is not discharged at the
        match, though the fact fqa would match it.  At the value K that the fact drel K G gives
        the condition, it is a goal that must be solved without conditions, and fqa solves it*)
      ("a premise with a variable that the rule leaves",
        "found: cgrp (dr G) by dr_r [(grp (fq K) by {grp (fq ?S)}), cond drel K G = True]; " ^
          "conditions []",
        let val ctxt' = stating ["drel K G"] ctxt in
          S.result ctxt'
            (Concept_Search.search {max_distance = NONE, closing = Concept_Search.lookup_only}
              ctxt' (S.goal ctxt' "cgrp (dr G)"))
        end),
      (*under the wrapper of dw_at the hypothesis grp X \<and> dwc gives grp X, but it is in force at
        that goal only and is no fact in hand: grp X is told as a goal, the third, and nothing
        closes it there*)
      ("a premise that only a hypothesis of a wrapper gives", "3 goals, no plan",
        S.counted ctxt "cgrp (dw X)"),
      (*dt_b closes the goal at once and comes first: the goal is the one goal told, whatever
        the order of the entries*)
      ("a step that closes the goal at once comes first",
        "1 goals, found: cgrp (dt G) by dt_b; conditions []", S.counted ctxt "cgrp (dt G)")];
    (*the order of the entries that the step above does not rest on: dt_a, which leaves a
      goal, first*)
    val _ = S.expect
     [("the order of the entries on cgrp (dt G)", "dt_a, dt_b",
        commas (map (S.entry_name ctxt) (S.I.entries_for ctxt (S.goal ctxt "cgrp (dt G)"))))];
    (*Under the trace, a fact in hand that does not give a premise is passed over in silence:
      grp (dp A C) is tried on grp (dp A B) where dl_lit is matched, and once more where that
      premise is the goal that the search tells; only the second says that it does not apply*)
    val traced =
      S.traced (fn () =>
        ignore (Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing}
          (Config.put Concept_Type.trace true ctxt) (S.goal ctxt "cgrp (dl (dp A B))")))
      |> filter (String.isSubstring "does not apply to");
    val _ = S.expect
     [("the trace is silent about a premise that is no goal", "1",
        string_of_int (length traced))];
  \<close>
  show ?thesis ..
qed

end
