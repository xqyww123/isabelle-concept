(*The declaration M3, which the first and the third parent of S0_M3_C have*)
theory S0_M3_D
  imports S0_MA2_Base
begin

ML \<open>S0.start \<^theory>\<close>

setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M3") @{thms me}\<close>

ML \<open>S0.finish \<^theory>\<close>

end
