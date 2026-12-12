(*A parent of S0_Merge_C: the rule x in its own right*)
theory S0_Merge_A
  imports S0_Merge_Base
begin

ML \<open>S0.start \<^theory>\<close>

lemma x [concept_intro]: "Pk (c a :: 'a semigroup) \<Longrightarrow> csg (v a :: 'a semigroup)" sorry

ML \<open>S0.finish \<^theory>\<close>

end
