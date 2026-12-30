(*A moment of step 1 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 1, and 32.1):
  the projection equations of the concept group_hom complete the rule cg_cm; the concept
  group_hom comes first and the rule cg_cm after it, so the rule cg_cm is completed when it is
  registered.  The goal in simp form is proved by concept_fact, and the goal as written by simp*)
theory S1_Projection_Rule_Concept_First
  imports S1_World
begin

ML \<open>S1.start \<^theory>\<close>

concept ('a, 'b) group_hom = "('a, 'b) monoid_hom"
  + GA: "'a group" where monoid = MA
  + GB: "'b group" where monoid = MB

lemma cg_cm [concept_intro]: "cg G \<Longrightarrow> comm_monoid (group.monoid G)" sorry

ML \<open>S1.check \<^context> "Projection_Rule Concept_First"
  "cg (group_hom.GA (h :: ('a, 'b) group_hom)) \<Longrightarrow> comm_monoid (group.monoid (group_hom.GA h))"
  "cg (group_hom.GA (h :: ('a, 'b) group_hom)) \<Longrightarrow> comm_monoid (monoid_hom.MA (group_hom.monoid_hom h))"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
