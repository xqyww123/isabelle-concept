(*A moment of step 4 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 4): the instance
  zq comes first and the rule cg_cm after it, so the rule is completed when it is registered,
  against the recorded declaration of zq.  The goal in simp form is proved by concept_fact, and
  the goal as written by simp*)
theory S4_Rule_Instance_First
  imports S4_World
begin

ML \<open>S1.start \<^theory>\<close>

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

lemma cg_cm [concept_intro]: "cg G \<Longrightarrow> comm_monoid (group.monoid G)" sorry

ML \<open>S4.check \<^context> "Rule_Instance First" \<^const_name>\<open>zq\<close>
  "comm_monoid (group.monoid zq)"
  "comm_monoid zm"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
