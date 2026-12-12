(*The common parent of S0_Merge_A to S0_Merge_D: the equations of I1 and M1 and the rule r*)
theory S0_Merge_Base
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

lemma ie: "w (c a) = v a" sorry
lemma me: "v (m b) = u b" sorry

lemma r [concept_intro]: "Pk S \<Longrightarrow> csg (w S)" sorry

ML \<open>S0.finish \<^theory>\<close>

end
