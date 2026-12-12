(*The indexes of completion agree with a scan of the table and of the declarations (32.2 of
  CONCEPT_DESIGN_B_REASONING.md), after declarations and after a deletion, which takes the
  completions (32.8)*)
theory S0_Index
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

lemma ie: "w (c a) = v a" sorry
lemma me: "v (m b) = u b" sorry
lemma x [concept_intro]: "Pk (c a :: 'a semigroup) \<Longrightarrow> csg (w (c a :: 'a semigroup))" sorry
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "I1") @{thms ie}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M1") @{thms me}\<close>
ML \<open>S0.index \<^theory> "after the declarations"\<close>
declare x [concept_intro del]
ML \<open>
  S0.expect \<^context> "the deletion takes the completions" "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" false;
  S0.index \<^theory> "after the deletion"
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
