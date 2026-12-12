(*The depth rule (32.3 of CONCEPT_DESIGN_B_REASONING.md) on a rule with two group variables: each
  declaration steps at each place, one declaration at both places at once, and two declarations
  are not combined on the two places; declared in the order gh1, K, L*)
theory S0_Depth
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

consts P2 :: "'a group \<Rightarrow> 'b group \<Rightarrow> bool"
consts pr :: "'a monoid \<Rightarrow> 'b monoid \<Rightarrow> ('a \<times> 'b) monoid"
consts k1 :: "'c \<Rightarrow> ('a, 'b) gh1" m1 :: "'c \<Rightarrow> ('a, 'b) monoid_hom"
consts l1 :: "'c \<Rightarrow> ('a, 'b) gh1" n1 :: "'c \<Rightarrow> ('a, 'b) monoid_hom"

lemma g1: "group.monoid (gh1.GA h) = monoid_hom.MA (gh1.monoid_hom h)" sorry
lemma g2: "group.monoid (gh1.GB h) = monoid_hom.MB (gh1.monoid_hom h)" sorry
lemma ke: "gh1.monoid_hom (k1 x) = m1 x" sorry
lemma le: "gh1.monoid_hom (l1 y) = n1 y" sorry

lemma gkl [concept_intro]: "P2 G H \<Longrightarrow> cmon (pr (group.monoid G) (group.monoid H))" sorry
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "gh1") @{thms g1 g2}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "K") @{thms ke}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "L") @{thms le}\<close>

ML \<open>
  S0.expect \<^context> "gh1 at both places"
    "P2 (gh1.GA ?h1) (gh1.GB ?h2) \<Longrightarrow> cmon (pr (monoid_hom.MA (gh1.monoid_hom ?h1)) (monoid_hom.MB (gh1.monoid_hom ?h2)))" true;
  S0.expect \<^context> "then K at the first"
    "P2 (gh1.GA (k1 ?x)) (gh1.GB ?h2) \<Longrightarrow> cmon (pr (monoid_hom.MA (m1 ?x)) (monoid_hom.MB (gh1.monoid_hom ?h2)))" true;
  S0.expect \<^context> "then L at the second"
    "P2 (gh1.GA ?h1) (gh1.GB (l1 ?y)) \<Longrightarrow> cmon (pr (monoid_hom.MA (gh1.monoid_hom ?h1)) (monoid_hom.MB (n1 ?y)))" true;
  S0.expect \<^context> "then K at both (one declaration, two places)"
    "P2 (gh1.GA (k1 ?x)) (gh1.GB (k1 ?z)) \<Longrightarrow> cmon (pr (monoid_hom.MA (m1 ?x)) (monoid_hom.MB (m1 ?z)))" true;
  S0.expect \<^context> "K at the first and L at the second are not combined"
    "P2 (gh1.GA (k1 ?x)) (gh1.GB (l1 ?y)) \<Longrightarrow> cmon (pr (monoid_hom.MA (m1 ?x)) (monoid_hom.MB (n1 ?y)))" false
\<close>

ML \<open>S0.dump \<^context> \<^const_name>\<open>pr\<close>\<close>
ML \<open>S0.finish \<^theory>\<close>

end
