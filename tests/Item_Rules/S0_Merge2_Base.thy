(*The common parent of S0_Merge2_A to S0_Merge2_C: the equations of I1 and M1, the rule r, safe by
  the user, and the declaration M1*)
theory S0_Merge2_Base
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

lemma ie: "w (c a) = v a" sorry
lemma me: "v (m b) = u b" sorry

text \<open>safe by the user\<close>
lemma r [concept_intro !]: "Pk S \<Longrightarrow> csg (w S)" sorry

setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M1") @{thms me}\<close>

ML \<open>S0.finish \<^theory>\<close>

end
