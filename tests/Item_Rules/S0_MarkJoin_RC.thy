(*An entry joined from a marked copy in its own right (through_body) and the same rule of the
  user, unmarked, takes the step of the instance in a concept nrm (32.2 and 33.4 of
  CONCEPT_DESIGN_B_REASONING.md); the rule first*)
theory S0_MarkJoin_RC
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

lemma ne: "w (c (m b)) = u b" sorry
lemma cp: "Pk (c a :: 'a semigroup) \<Longrightarrow> csg (w (c a :: 'a semigroup))" sorry
setup \<open>S0.feed (Concept_Reasoner.Instance \<^const_name>\<open>group.nrm\<close>) @{thms ne}\<close>

lemma cp' [concept_intro]: "Pk (c a :: 'a semigroup) \<Longrightarrow> csg (w (c a :: 'a semigroup))" sorry
setup \<open>Concept_Reasoner.add_system_entries Position.none
  [{rule = @{thm cp}, safety = Concept_Reasoner.Unsafe, through_body = true}]\<close>

ML \<open>
  S0.expect \<^context> "the joined entry takes the step of nrm, order RC"
    "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" true
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
