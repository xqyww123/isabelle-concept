(*The third parent of S0_M3_C, with the declaration M3*)
theory S0_M3_P3
  imports S0_M3_D
begin

ML \<open>S0.start \<^theory>\<close>

lemma p3: True by simp

ML \<open>S0.finish \<^theory>\<close>

end
