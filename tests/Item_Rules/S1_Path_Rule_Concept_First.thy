(*A moment of step 1 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 1, and 32.1):
  the projection equation that the header of the concept X gives with where add.monoid = M
  completes the rule of the assumption cm of comm_group (comm_group ?S \<Longrightarrow> comm_monoid
  (group.monoid ?S), in S1_World) when X is declared; the rule q_cg is not completed, as the
  equation does not rewrite its conclusion comm_group (ring.add ?y); the rule q_cg proves the
  premise of the completed rule.  The concept X comes first and the rule q_cg after it.  The goal
  in simp form is proved by concept_fact, and the goal as written by simp*)
theory S1_Path_Rule_Concept_First
  imports S1_World
begin

ML \<open>S1.start \<^theory>\<close>

concept 'a X = M: "'a monoid" + R: "'a ring" where add.monoid = M

lemma q_cg [concept_intro]: "Q y \<Longrightarrow> comm_group (ring.add y)" sorry

ML \<open>S1.check \<^context> "Path_Rule Concept_First"
  "Q (X.R (s :: 'a X)) \<Longrightarrow> comm_monoid (group.monoid (ring.add (X.R s)))"
  "Q (X.R (s :: 'a X)) \<Longrightarrow> comm_monoid (X.M s)"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
