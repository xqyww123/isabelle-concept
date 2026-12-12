(*A parent of the merges S0_MA2_AB and S0_MA2_BA: the declaration M2*)
theory S0_MA2_B
  imports S0_MA2_Base
begin

ML \<open>S0.start \<^theory>\<close>

setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M2") @{thms me}\<close>

ML \<open>S0.finish \<^theory>\<close>

end
