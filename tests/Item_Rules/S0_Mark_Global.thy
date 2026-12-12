(*through_body (33.4 of CONCEPT_DESIGN_B_REASONING.md): a global instance steps on an entry that
  has passed through an instance in a concept*)
theory S0_Mark_Global
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

lemma se: "w (c a) = v a" sorry
lemma ne: "v (m b) = u b" sorry
lemma cp: "Pk (c a :: 'a semigroup) \<Longrightarrow> csg (w (c a :: 'a semigroup))" sorry

lemma r [concept_intro]: "Pk S \<Longrightarrow> csg (w S)" sorry
setup \<open>S0.feed (Concept_Reasoner.Instance \<^const_name>\<open>group.sub\<close>) @{thms se}\<close>
text \<open>the copy of the import at an instance in a concept: it has passed through the instance,
  and is in the table in its own right\<close>
setup \<open>Concept_Reasoner.add_system_entries Position.none
  [{rule = @{thm cp}, safety = Concept_Reasoner.Unsafe, through_body = true}]\<close>
setup \<open>S0.feed (Concept_Reasoner.Instance "G1") @{thms ne}\<close>

ML \<open>
  S0.expect \<^context> "a global instance steps on the entry that has passed through one in a concept" "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" true
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
