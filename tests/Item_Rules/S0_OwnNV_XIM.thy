(*An entry in its own right that a step giving no values (I1) carries over keeps no record and
  takes every step (32.3 of CONCEPT_DESIGN_B_REASONING.md): M1 makes Z; the rule x, I1 and M1 in
  the order X I M*)
theory S0_OwnNV_XIM
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

lemma ie: "w (c a) = v a" sorry
lemma me: "v (m b) = u b" sorry

lemma x [concept_intro]: "Pk (c a :: 'a semigroup) \<Longrightarrow> csg (w (c a :: 'a semigroup))" sorry
setup \<open>S0.feed (Concept_Reasoner.Instance "I1") @{thms ie}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M1") @{thms me}\<close>

ML \<open>S0.expect_note \<^context> "Y, carried over by a step that gave no values"
  "Pk (c ?a) \<Longrightarrow> csg (v ?a)" "walked instance I1, no record"\<close>

ML \<open>S0.expect \<^context> "Z after a step that gave no values, order XIM"
  "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" true\<close>

ML \<open>S0.finish \<^theory>\<close>

end
