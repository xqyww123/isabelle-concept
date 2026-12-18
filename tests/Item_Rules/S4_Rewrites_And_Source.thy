(*Step 4 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 4, and 33.1, 32.4): the
  rewrites of an instance and its source equations are one declaration, recorded in one call.
  The rewrite fx zm = zm completes the rule pc_fx (a control: rewrites were completed before step
  4 too); the source equation of zr completes the rule cg_cm; the rule two needs both in one
  step, and what that step completes is taken apart, as a rewrite is among its equations: so
  comm_group (group.sub (pr zm zm) zH), an instance in the concept group, gives the ambient
  group (pr zm zm)*)
theory S4_Rewrites_And_Source
  imports S4_World
begin

ML \<open>S1.start \<^theory>\<close>

consts pr :: "'a monoid \<Rightarrow> 'a monoid \<Rightarrow> 'a group"  zH :: "int set"

lemma cg_cm [concept_intro]: "cg G \<Longrightarrow> comm_monoid (group.monoid G)" sorry
lemma pc_fx [concept_intro]: "Pc M \<Longrightarrow> comm_monoid (fx M)" sorry
lemma two [concept_intro]:
  "cg G \<Longrightarrow> Pc M \<Longrightarrow>
    comm_group (group.sub (pr (group.monoid G) (fx M)) zH)" sorry

concept_instance zr: cg where monoid = zm (transparent)  inv = "uminus" (transparent)
  rewrites f: "fx zm = zm"
  sorry

ML \<open>S4.check \<^context> "Rewrites_And_Source, source equation" \<^const_name>\<open>zr\<close>
  "comm_monoid (group.monoid zr)"
  "comm_monoid zm"\<close>
ML \<open>S4.check \<^context> "Rewrites_And_Source, rewrite (control: holds without step 4)"
  \<^const_name>\<open>zr\<close>
  "Pc zm \<Longrightarrow> comm_monoid (fx zm)"
  "Pc zm \<Longrightarrow> comm_monoid zm"\<close>
ML \<open>S4.check \<^context> "Rewrites_And_Source, both in one step" \<^const_name>\<open>zr\<close>
  "Pc zm \<Longrightarrow> comm_group (group.sub (pr (group.monoid zr) (fx zm)) zH)"
  "Pc zm \<Longrightarrow> comm_group (group.sub (pr zm zm) zH)"\<close>

ML \<open>
  val thy = \<^theory>;
  val apart = S1.prop \<^context> "group (pr zm zm)";
  fun on_t p = Logic.strip_imp_concl p aconv apart;
  val given = S4.given_by_instance thy \<^const_name>\<open>zr\<close>;
  val _ = S1.pass thy (exists on_t given)
    ["Rewrites_And_Source, both in one step: taken apart",
     "given there " ^ string_of_int (length (filter on_t given))];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
