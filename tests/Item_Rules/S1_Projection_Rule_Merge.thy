(*A moment of step 1 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 1, and 32.1):
  the projection equations of the concept group_hom complete the rule cg_cm; the concept
  group_hom and the rule cg_cm are in two parents, so the beginning of the theory completes the
  rule cg_cm (32.6).  The goal in simp form is proved by concept_fact, and the goal as written by
  simp*)
theory S1_Projection_Rule_Merge
  imports S1_Projection_Rule_Merge_A S1_Projection_Rule_Merge_B
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>S1.check \<^context> "Projection_Rule Merge"
  "cg (group_hom.GA (h :: ('a, 'b) group_hom)) \<Longrightarrow> comm_monoid (group.monoid (group_hom.GA h))"
  "cg (group_hom.GA (h :: ('a, 'b) group_hom)) \<Longrightarrow> comm_monoid (monoid_hom.MA (group_hom.monoid_hom h))"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
