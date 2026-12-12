(*An entry joined from a closed one and one without a record has no record (32.2 of
  CONCEPT_DESIGN_B_REASONING.md), so M1 makes Z; declared in the order r, I1, M1, x2, N*)
theory S0_D2_RIMXN
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

consts vq :: "'b \<Rightarrow> 'a semigroup"

lemma ie: "w (c a) = v a" sorry
lemma me: "v (m b) = u b" sorry
lemma ne: "vq a = v a" sorry

lemma r [concept_intro]: "Pk S \<Longrightarrow> csg (w S)" sorry
setup \<open>S0.feed (Concept_Reasoner.Instance "I1") @{thms ie}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M1") @{thms me}\<close>
lemma x2 [concept_intro]: "Pk (c a :: 'a semigroup) \<Longrightarrow> csg (vq a :: 'a semigroup)" sorry
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "N") @{thms ne}\<close>

ML \<open>
  S0.expect_note \<^context> "Y, joined from a closed and an unrecorded entry, has no record"
    "Pk (c ?a) \<Longrightarrow> csg (v ?a)" "no record";
  S0.expect \<^context> "Z" "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" true
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
