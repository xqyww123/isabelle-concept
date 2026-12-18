(*A moment of step 4 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 4): the rule
  cg_cm comes first and the instance zq after it, so the declaration of zq completes the rule
  cg_cm with its source equation, group.monoid zq = zm.  The goal in simp form is proved by
  concept_fact, and the goal as written by simp*)
theory S4_Rule_Instance_Last
  imports S4_World
begin

ML \<open>S1.start \<^theory>\<close>

lemma cg_cm [concept_intro]: "cg G \<Longrightarrow> comm_monoid (group.monoid G)" sorry

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

ML \<open>S4.check \<^context> "Rule_Instance Last" \<^const_name>\<open>zq\<close>
  "comm_monoid (group.monoid zq)"
  "comm_monoid zm"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
