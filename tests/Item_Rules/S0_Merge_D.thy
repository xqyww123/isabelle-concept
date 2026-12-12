(*The control of S0_Merge_C in one theory: Z*)
theory S0_Merge_D
  imports S0_Merge_Base
begin

ML \<open>S0.start \<^theory>\<close>

lemma x [concept_intro]: "Pk (c a :: 'a semigroup) \<Longrightarrow> csg (v a :: 'a semigroup)" sorry
setup \<open>S0.feed (Concept_Reasoner.Instance "I1") @{thms ie}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M1") @{thms me}\<close>

ML \<open>
  S0.expect \<^context> "Z in one theory (control of S0_Merge_C)" "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" true
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
