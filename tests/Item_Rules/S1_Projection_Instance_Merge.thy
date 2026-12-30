(*A moment of step 1 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 1, and 32.1):
  the projection equations of the concept group_hom complete the rule of the instance ab in the
  concept group; the concept group_hom and the instance ab are in two parents, so the beginning
  of the theory completes the rule of the instance ab (32.6).  The goal in simp form is proved by
  concept_fact, and the goal as written by simp*)
theory S1_Projection_Instance_Merge
  imports S1_Projection_Instance_Merge_A S1_Projection_Instance_Merge_B
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>S1.check \<^context> "Projection_Instance Merge"
  "group_hom (h :: ('a, 'b) group_hom) \<Longrightarrow> Qg (group_hom.GA h) \<Longrightarrow> comm_monoid (group.monoid (group.ab (group_hom.GA h)))"
  "group_hom (h :: ('a, 'b) group_hom) \<Longrightarrow> Qg (group_hom.GA h) \<Longrightarrow> comm_monoid (monoid_hom.MA (group_hom.monoid_hom h))"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
