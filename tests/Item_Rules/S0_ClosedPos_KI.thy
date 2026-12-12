(*A test of step 0 of the completion: an open and a closed entry of one
  proposition, brought in by different variables, joined; the closed one's variables do not count*)
theory S0_ClosedPos_KI
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

consts Pk3 :: "nat \<Rightarrow> nat \<Rightarrow> bool"
consts c1 :: "nat \<Rightarrow> nat"
consts d1 :: "nat \<Rightarrow> nat"
consts m1 :: "nat \<Rightarrow> nat"
consts m2 :: "nat \<Rightarrow> nat"
consts pp :: "nat \<Rightarrow> nat \<Rightarrow> int semigroup"
consts pp2 :: "nat \<Rightarrow> nat \<Rightarrow> int semigroup"
consts q :: "nat \<Rightarrow> nat \<Rightarrow> int semigroup"
consts u2 :: "nat \<Rightarrow> nat \<Rightarrow> int semigroup"
consts u3 :: "nat \<Rightarrow> nat \<Rightarrow> int semigroup"

text \<open>K (a concept) gives values to T of r1, bringing in y; I (an instance) gives values to S of
  r2, bringing in x and closing; both make Y\<close>
lemma ke: "pp x (d1 y) = q x y" sorry
lemma ie: "pp2 (c1 x) y = q x y" sorry
text \<open>M gives a value to x of Y, M2 to y of Y\<close>
lemma me: "q (m1 z) y = u2 z y" sorry
lemma m2e: "q x (m2 k) = u3 x k" sorry

lemma r1 [concept_intro]: "Pk3 (c1 x) T \<Longrightarrow> csg (pp x T)" sorry
lemma r2 [concept_intro]: "Pk3 S (d1 y) \<Longrightarrow> csg (pp2 S y)" sorry
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "K3") @{thms ke}\<close>
setup \<open>S0.feed (Concept_Reasoner.Instance "I3") @{thms ie}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M3") @{thms me}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M4") @{thms m2e}\<close>

ML \<open>
  S0.expect \<^context> "Y, open, order K I M" "Pk3 (c1 ?x) (d1 ?y) \<Longrightarrow> csg (q ?x ?y)" true;
  S0.expect \<^context> "no value for x, which only the closed path brought in, order K I M"
    "Pk3 (c1 (m1 ?z)) (d1 ?y) \<Longrightarrow> csg (u2 ?z ?y)" false;
  S0.expect \<^context> "a value for y, which the open path brought in, order K I M"
    "Pk3 (c1 ?x) (d1 (m2 ?k)) \<Longrightarrow> csg (u3 ?x ?k)" true
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
