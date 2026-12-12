(*A parent of S0_Merge_C: the instance I1 closes X, so M1 makes no Z*)
theory S0_Merge_B
  imports S0_Merge_Base
begin

ML \<open>S0.start \<^theory>\<close>

setup \<open>S0.feed (Concept_Reasoner.Instance "I1") @{thms ie}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M1") @{thms me}\<close>

ML \<open>
  S0.expect \<^context> "X closed in B" "Pk (c ?a) \<Longrightarrow> csg (v ?a)" true;
  S0.expect \<^context> "no Z in B" "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" false
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
