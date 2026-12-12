(*A parent of S0_Merge2_C: I1 completes r to X, closed and safe by the user, so M1 makes no Z*)
theory S0_Merge2_B
  imports S0_Merge2_Base
begin

ML \<open>S0.start \<^theory>\<close>

text \<open>X by completion through I1, closed, safe by the user like r; M1 does not step on it\<close>
setup \<open>S0.feed (Concept_Reasoner.Instance "I1") @{thms ie}\<close>

ML \<open>
  S0.expect \<^context> "X closed in B" "Pk (c ?a) \<Longrightarrow> csg (v ?a)" true;
  S0.expect \<^context> "no Z in B" "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" false
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
