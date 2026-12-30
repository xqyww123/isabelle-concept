(*The two-layer chain of 32.3 of CONCEPT_DESIGN_B_REASONING.md: a rule completed through the
  projection equations of gh1 (D1) and monoid_hom (D2) and the instance X (D3), declared in the
  order D1 D2 D3*)
theory S0_Chain_123
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

consts Pq :: "'a group \<Rightarrow> bool"
consts XH :: "'c \<Rightarrow> ('a, 'b) gh1" XSG :: "'c \<Rightarrow> 'a semigroup"

lemma d1: "group.monoid (gh1.GA h) = monoid_hom.MA (gh1.monoid_hom h)" sorry
lemma d2: "monoid.semigroup (monoid_hom.MA g) = semigroup_hom.SA (monoid_hom.semigroup_hom g)" sorry
lemma d3: "semigroup_hom.SA (monoid_hom.semigroup_hom (gh1.monoid_hom (XH y))) = XSG y" sorry

lemma two_layers [concept_intro]: "Pq S \<Longrightarrow> csg (monoid.semigroup (group.monoid S))" sorry
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "gh1") @{thms d1}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "monoid_hom") @{thms d2}\<close>
setup \<open>S0.feed (Concept_Reasoner.Instance "X") @{thms d3}\<close>

ML \<open>
  S0.expect \<^context> "the two-layer chain, order D1 D2 D3"
    "Pq (gh1.GA (XH ?y)) \<Longrightarrow> csg (XSG ?y)" true
\<close>

ML \<open>S0.dump \<^context> \<^const_name>\<open>csg\<close>\<close>
ML \<open>S0.finish \<^theory>\<close>

end
