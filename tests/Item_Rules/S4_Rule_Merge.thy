(*A moment of step 4 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 4): the instance
  zq and the rule cg_cm are in two parents, so the beginning of the theory completes the rule
  cg_cm with the source equation of zq (32.6).  The goal in simp form is proved by concept_fact,
  and the goal as written by simp*)
theory S4_Rule_Merge
  imports S4_Rule_Merge_A S4_Rule_Merge_B
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>S4.check \<^context> "Rule Merge" \<^const_name>\<open>zq\<close>
  "comm_monoid (group.monoid zq)"
  "comm_monoid zm"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
