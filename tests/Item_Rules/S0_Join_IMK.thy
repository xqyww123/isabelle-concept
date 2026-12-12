(*The join of two entries of one proposition (32.2 of CONCEPT_DESIGN_B_REASONING.md): Y, made by
  the instance I1 (closed) and by the concept K1 (open), stays open, so M1 makes Z; declared in
  the order I M K*)
theory S0_Join_IMK
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

lemma ie: "w (c a) = v a" sorry
lemma ke: "w (c a) = v a" sorry
lemma me: "v (m b) = u b" sorry

lemma r [concept_intro]: "Pk S \<Longrightarrow> csg (w S)" sorry
setup \<open>S0.feed (Concept_Reasoner.Instance "I1") @{thms ie}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M1") @{thms me}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "K1") @{thms ke}\<close>

ML \<open>
  S0.expect \<^context> "Y, order I M K" "Pk (c ?a) \<Longrightarrow> csg (v ?a)" true;
  S0.expect \<^context> "Z through the open Y, order I M K" "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" true
\<close>

ML \<open>S0.dump \<^context> \<^const_name>\<open>csg\<close>\<close>
ML \<open>S0.finish \<^theory>\<close>

end
