(*An entry closed by the step of an instance takes no step that gives values (32.3 of
  CONCEPT_DESIGN_B_REASONING.md): after I1 makes Y, M1 makes no Z; declared in the order I M*)
theory S0_Closed_IM
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

lemma ie: "w (c a) = v a" sorry
lemma ke: "w (c a) = v a" sorry
lemma me: "v (m b) = u b" sorry

lemma r [concept_intro]: "Pk S \<Longrightarrow> csg (w S)" sorry
setup \<open>S0.feed (Concept_Reasoner.Instance "I1") @{thms ie}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M1") @{thms me}\<close>

ML \<open>
  S0.expect \<^context> "Y closed, order I M" "Pk (c ?a) \<Longrightarrow> csg (v ?a)" true;
  S0.expect \<^context> "no Z after the instance closed Y, order I M" "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" false
\<close>

ML \<open>S0.dump \<^context> \<^const_name>\<open>csg\<close>\<close>
ML \<open>S0.finish \<^theory>\<close>

end
