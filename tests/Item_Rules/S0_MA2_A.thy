(*A parent of the merges S0_MA2_AB, S0_MA2_BA and S0_M3_C: the entry x*)
theory S0_MA2_A
  imports S0_MA2_Base
begin

ML \<open>S0.start \<^theory>\<close>

lemma x [concept_intro]: "Pk (c a :: 'a semigroup) \<Longrightarrow> csg (v a :: 'a semigroup)" sorry

ML \<open>S0.finish \<^theory>\<close>

end
