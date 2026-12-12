(*The places of the depth record for a type variable across taking apart (32.4 of
  CONCEPT_DESIGN_B_REASONING.md): the ambient row keeps the type variable 'q brought in, so M
  gives it a value*)
theory S0_Group1_Type
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

text \<open>e1 brings in b and the type variable 'q; I rewrites without values; taking the completion
  apart names 'q differently; M gives 'q a value\<close>

consts Pk1 :: "'x \<Rightarrow> bool" ww :: "'x \<Rightarrow> int group" kq :: "'q \<Rightarrow> 'q set" hq :: "'q \<Rightarrow> 'q"
  ww2 :: "'q \<Rightarrow> int group" gg :: "'q \<Rightarrow> int group" gg3 :: "nat \<Rightarrow> int group" zN :: "int set"

lemma r1 [concept_intro]: "Pk1 X \<Longrightarrow> group (ww X)" sorry
lemma e1: "ww (kq (b :: 'q)) = ww2 (hq b)" sorry
lemma i2: "ww2 z = group.nrm (gg z) zN" sorry
lemma me: "gg (hq (e :: nat)) = gg3 e" sorry

setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "D") @{thms e1}\<close>
setup \<open>S0.feed (Concept_Reasoner.Instance "I") @{thms i2}\<close>

ML \<open>
  S0.expect_note \<^context> "the ambient row keeps the type variable brought in"
    "Pk1 (kq ?b) \<Longrightarrow> group (gg (hq ?b))" "open, brought [0] [0]"
\<close>

setup \<open>S0.feed (Concept_Reasoner.Concept_Definition "M") @{thms me}\<close>

ML \<open>
  S0.expect \<^context> "a later step that gives the type variable a value"
    "Pk1 (kq (?e :: nat)) \<Longrightarrow> group (gg3 ?e)" true
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
