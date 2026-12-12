(*A step that gives no values on a rule whose structure term is written out (c a) reaches Z as on
  the general rule*)
theory S0_NonValue_Specific
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

consts v2 :: "'b \<Rightarrow> 'a semigroup"
lemma ke: "w (c a) = v a" sorry
lemma ne: "v x = v2 x" sorry
lemma me: "v2 (m b) = u b" sorry

lemma r [concept_intro]: "Pk (c a :: 'a semigroup) \<Longrightarrow> csg (w (c a :: 'a semigroup))" sorry
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "K1") @{thms ke}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "N1") @{thms ne}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M1") @{thms me}\<close>

ML \<open>
  S0.expect \<^context> "the specific rule reaches Z as the general one does"
    "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" true
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
