(*The places of the depth record across taking apart (32.4 of CONCEPT_DESIGN_B_REASONING.md): a
  completion of two groups, e2 open (a concept), e1 closed (an instance J, declared before I), is
  taken apart; the ambient row keeps the open variable, so a later step gives it a value*)
theory S0_Group2_JI_swapped
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

text \<open>e2 brings its variable in and leaves the entry open (a concept); e1 closes the other (an instance,
  the closing instance, declared before I); I rewrites both into one proposition without values;
  taking it apart reaches the ambient row\<close>

consts Pk1 :: "nat \<Rightarrow> bool" kk :: "nat \<Rightarrow> nat" hh :: "nat \<Rightarrow> nat" mm :: "nat \<Rightarrow> nat"
  ww :: "nat \<Rightarrow> int group" vv :: "nat \<Rightarrow> int group" ww2 :: "nat \<Rightarrow> int group"
  ww3 :: "nat \<Rightarrow> int group" gg :: "nat \<Rightarrow> int group" gg2 :: "nat \<Rightarrow> int group"
  zN :: "int set"

lemma r1 [concept_intro]: "Pk1 X \<Longrightarrow> group (ww X)" sorry
lemma r2 [concept_intro]: "Pk1 Y \<Longrightarrow> group (vv Y)" sorry
lemma e1: "ww (kk b) = ww2 (hh b)" sorry
lemma e2: "vv (kk d) = ww3 (hh d)" sorry
lemma i2: "ww2 z = group.nrm (gg z) zN" sorry
lemma i3: "ww3 z = group.nrm (gg z) zN" sorry
lemma me: "gg (hh (mm e)) = gg2 e" sorry

setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "D") @{thms e2}\<close>
setup \<open>S0.feed (Concept_Reasoner.Instance "J") @{thms e1}\<close>
setup \<open>S0.feed (Concept_Reasoner.Instance "I") @{thms i2 i3}\<close>
setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M") @{thms me}\<close>

ML \<open>
  S0.expect_note \<^context> "the ambient row keeps the open variable"
    "Pk1 (kk ?b) \<Longrightarrow> group (gg (hh ?b))" "open, brought [0] []";
  S0.expect \<^context> "a later step that gives it a value"
    "Pk1 (kk (mm ?e)) \<Longrightarrow> group (gg2 ?e)" true
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
