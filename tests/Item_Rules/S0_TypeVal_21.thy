(*The depth rule for type variables (32.3 of CONCEPT_DESIGN_B_REASONING.md): a later step gives a
  value only to a type variable that the last step giving values brought in; declared in the order
  D2 D1*)
theory S0_TypeVal_21
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

consts Q1 :: "'b \<Rightarrow> bool" f1 :: "'b \<Rightarrow> 'a semigroup" g1 :: "'c \<Rightarrow> 'b"
  h1 :: "'c \<Rightarrow> 'a semigroup" k2 :: "'c \<Rightarrow> nat semigroup" k3 :: "nat \<Rightarrow> 'a semigroup"
lemma d1: "f1 (g1 z) = h1 z" sorry
lemma d2a: "(h1 z :: nat semigroup) = k2 z" sorry
lemma d2b: "h1 (z :: nat) = k3 z" sorry
lemma r [concept_intro]: "Q1 x \<Longrightarrow> csg (f1 x)" sorry

setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "D2a") @{thms d2a}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "D2b") @{thms d2b}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "D1") @{thms d1}\<close>

ML \<open>
  S0.expect \<^context> "D1 gives x a value, bringing in z, 'b and 'c, order 21"
    "Q1 (g1 ?z) \<Longrightarrow> csg (h1 ?z)" true;
  S0.expect \<^context> "no value for 'a, which D1 did not bring in, order 21"
    "Q1 (g1 ?z) \<Longrightarrow> csg (k2 ?z)" false;
  S0.expect \<^context> "a value for 'c, which D1 brought in, order 21"
    "Q1 (g1 ?z) \<Longrightarrow> csg (k3 ?z)" true
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
