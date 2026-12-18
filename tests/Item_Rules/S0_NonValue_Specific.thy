(*A step that gives no values on a rule whose structure term is written out (c a) reaches Z as on
  the general rule; such a step at many places is computed once (33.2 of
  CONCEPT_DESIGN_B_REASONING.md)*)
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

text \<open>24 places, each with a type variable of its own: the left side with h1 unifies with none of
  them, that with g1 with each without values, so that all 2^24 - 1 sets of places are one step.  A
  step renames the type variables of its places, which is not giving a value (32.3).  If the step
  were computed for each set, or for each naming of the variables, this theory would not end\<close>

consts pp :: "'a semigroup \<Rightarrow> 'b semigroup \<Rightarrow> nat semigroup" (infixr "\<otimes>" 70)
consts f1 :: "nat \<Rightarrow> 'a semigroup" f2 :: "nat \<Rightarrow> 'a semigroup"
consts g1 :: "nat \<Rightarrow> nat" h1 :: "nat \<Rightarrow> nat"
lemma he: "f1 (h1 x) = f2 x" sorry
lemma ge: "f1 (g1 x) = f2 x" sorry

lemma places [concept_intro]: "csg (f1 (g1 x1) \<otimes> f1 (g1 x2) \<otimes> f1 (g1 x3) \<otimes> f1 (g1 x4) \<otimes>
    f1 (g1 x5) \<otimes> f1 (g1 x6) \<otimes> f1 (g1 x7) \<otimes> f1 (g1 x8) \<otimes> f1 (g1 x9) \<otimes> f1 (g1 x10) \<otimes>
    f1 (g1 x11) \<otimes> f1 (g1 x12) \<otimes> f1 (g1 x13) \<otimes> f1 (g1 x14) \<otimes> f1 (g1 x15) \<otimes> f1 (g1 x16) \<otimes>
    f1 (g1 x17) \<otimes> f1 (g1 x18) \<otimes> f1 (g1 x19) \<otimes> f1 (g1 x20) \<otimes> f1 (g1 x21) \<otimes> f1 (g1 x22) \<otimes>
    f1 (g1 x23) \<otimes> f1 (g1 x24))" sorry
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "H1") @{thms he}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "G1") @{thms ge}\<close>

ML \<open>
  S0.expect \<^context> "one step at 24 places"
    ("csg (" ^
      space_implode " \<otimes> " (map (fn i => "f2 ?x" ^ string_of_int i) (1 upto 24)) ^ ")") true;
  S0.dump \<^context> \<^const_name>\<open>pp\<close>
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
