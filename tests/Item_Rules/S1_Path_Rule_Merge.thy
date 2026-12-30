(*A moment of step 1 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 1, and 32.1):
  the projection equation that the header of the concept X gives with where add.monoid = M
  completes the rule of the assumption cm of comm_group (comm_group ?S \<Longrightarrow> comm_monoid
  (group.monoid ?S), in S1_World) when X is declared; the rule q_cg is not completed, as the
  equation does not rewrite its conclusion comm_group (ring.add ?y); the rule q_cg proves the
  premise of the completed rule.  The concept X and the rule q_cg are in two parents (32.6); the
  goal uses the completion made in the parent that declares X.  The goal in simp form is proved by
  concept_fact, and the goal as written by simp*)
theory S1_Path_Rule_Merge
  imports S1_Path_Rule_Merge_A S1_Path_Rule_Merge_B
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>S1.check \<^context> "Path_Rule Merge"
  "Q (X.R (s :: 'a X)) \<Longrightarrow> comm_monoid (group.monoid (ring.add (X.R s)))"
  "Q (X.R (s :: 'a X)) \<Longrightarrow> comm_monoid (X.M s)"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
