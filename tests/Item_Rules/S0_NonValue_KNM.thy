(*A step that gives no values keeps the variables brought in (32.3 of
  CONCEPT_DESIGN_B_REASONING.md), and a later step gives them a value; declared in the order K N
  M*)
theory S0_NonValue_KNM
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

consts v2 :: "'b \<Rightarrow> 'a semigroup"
lemma ke: "w (c a) = v a" sorry
lemma ne: "v x = v2 x" sorry
lemma me: "v2 (m b) = u b" sorry

lemma r [concept_intro]: "Pk S \<Longrightarrow> csg (w S)" sorry
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "K1") @{thms ke}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "N1") @{thms ne}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M1") @{thms me}\<close>

ML \<open>
  S0.expect \<^context> "a step that gives no values keeps what was brought in, order K N M"
    "Pk (c ?a) \<Longrightarrow> csg (v2 ?a)" true;
  S0.expect \<^context> "then a step that gives a value to it, order K N M"
    "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" true
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
