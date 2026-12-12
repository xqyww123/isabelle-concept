(*An equation that identifies two variables (J) gives values (32.3 of
  CONCEPT_DESIGN_B_REASONING.md): on an open entry whose two variables were not brought in it
  makes nothing; with the control J on an entry in its own right; declared in the order J D*)
theory S0_Twice_Open_JD
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

consts p3 :: "'a semigroup \<Rightarrow> 'a semigroup \<Rightarrow> 'a semigroup \<Rightarrow> 'a semigroup"
  q3 :: "'a semigroup \<Rightarrow> 'a semigroup \<Rightarrow> 'a semigroup" Qk :: "'a semigroup \<Rightarrow> bool"
lemma de: "c (m b) = u b" sorry
lemma je: "p3 z z s = q3 z s" sorry
lemma r [concept_intro]: "Pk x \<Longrightarrow> csg (p3 x y (c t))" sorry
lemma r0 [concept_intro]: "Qk x \<Longrightarrow> csg (p3 x y s)" sorry

setup \<open>S0.feed (Concept_Reasoner.Instance "J") @{thms je}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "D") @{thms de}\<close>

ML \<open>
  S0.expect \<^context> "the control: J on an entry in its own right, JD"
    "Qk ?z \<Longrightarrow> csg (q3 ?z ?s)" true;
  S0.expect \<^context> "J does not identify x and y after an open step, order JD"
    "Pk ?z \<Longrightarrow> csg (q3 ?z (u ?b))" false
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
