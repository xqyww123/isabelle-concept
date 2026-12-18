(*The depth rule (32.3 of CONCEPT_DESIGN_B_REASONING.md) on a rule with two group variables: each
  declaration steps at each place, one declaration at both places at once, and two declarations
  are not combined on the two places; declared in the order gh1, K, L.  Last, an occurrence
  that unifies only after others have given values (33.2)*)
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

text \<open>One declaration, U, with a left side that repeats a variable: f0 ?A (h0 (?G ?A)) d0 unifies with
  f0 ?z ?z d0 only where ?G has a value, for ?A occurs in both arguments.  In both_given the places
  before it give ?A and ?G values, and it alone gives ?D one; in G_given they give only ?G.  In
  same_values the sets {1, 3} and {2, 3} of places give ?A and ?G the same values, the first by
  ?A := h0 (?G ?B); the fourth place unifies after either\<close>

consts pp :: "nat semigroup \<Rightarrow> nat semigroup \<Rightarrow> nat semigroup" (infixr "\<otimes>" 70)
consts c0 :: "nat" d0 :: "nat" h0 :: "nat \<Rightarrow> nat"
consts p0 :: "nat \<Rightarrow> nat semigroup" p1 :: "nat semigroup"
consts q0 :: "(nat \<Rightarrow> nat) \<Rightarrow> nat semigroup" q1 :: "nat semigroup"
consts f0 :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat semigroup" f1 :: "nat \<Rightarrow> nat semigroup"
lemma pe: "p0 (h0 c0) = p1" sorry
lemma qe: "q0 (\<lambda>_. c0) = q1" sorry
lemma fe: "f0 z z d0 = f1 z" sorry

lemma both_given [concept_intro]: "csg (p0 A \<otimes> q0 G \<otimes> f0 A (h0 (G A)) D)" sorry
lemma G_given [concept_intro]: "csg (q0 G \<otimes> f0 A (h0 (G A)) d0)" sorry
lemma same_values [concept_intro]: "csg (f0 A (h0 (G B)) d0 \<otimes> p0 A \<otimes> q0 G \<otimes> f0 B A d0)" sorry
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "U") @{thms pe qe fe}\<close>

ML \<open>
  S0.expect \<^context> "both_given: ?A := h0 c0 and ?G := \<lambda>_. c0, and then ?D := d0, all rewritten"
    "csg (p1 \<otimes> q1 \<otimes> f1 (h0 c0))" true;
  S0.expect \<^context> "G_given: ?G := \<lambda>_. c0, and then ?A := h0 c0, both rewritten"
    "csg (q1 \<otimes> f1 (h0 c0))" true;
  S0.expect \<^context> "same_values: ?A, ?B := h0 c0 and ?G := \<lambda>_. c0, all four rewritten"
    "csg (f1 (h0 c0) \<otimes> p1 \<otimes> q1 \<otimes> f1 (h0 c0))" true;
  S0.dump \<^context> \<^const_name>\<open>pp\<close>
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
