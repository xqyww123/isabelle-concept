(*test of theories that are merged (concept E, 2026-12-06): the instance part in m0, a site
  from its declaration, is declared on one side alone (Merge2_A), and the rules of the other
  side reach it at the merge; not committed*)
theory Merge2_Base
  imports Concept.Concept
begin

consts t2 :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a m0 = carrier :: "'a set"
  + assumes z: "x \<in> carrier \<Longrightarrow> x \<in> carrier"

lemma (in m0) r_a [concept_export]: "x \<in> m0.carrier \<S> \<Longrightarrow> x \<in> m0.carrier \<S> \<or> x \<noteq> x"
  sorry

lemma (in m0) r_s [simp]: "x \<in> m0.carrier \<S> \<Longrightarrow> t2 (m0.carrier \<S>) x = True"
  sorry

concept 'a w = carrier :: "'a set"
  + v: "'a m0" where carrier = carrier

text \<open>two instances by one name (7.4): gx here and in Merge2_A; m1 and m2 have m0 on their
  lookup chains, and neither has the other\<close>

concept_instance gx: m0
  where carrier = "{11::nat}" (transparent)
  by -

concept 'a m1 = "'a m0" + assumes m1_ax: "x \<in> carrier \<Longrightarrow> x \<in> carrier"
concept 'a m2 = "'a m0" + assumes m2_ax: "x \<in> carrier \<Longrightarrow> x \<in> carrier"

text \<open>a site that both sides change\<close>

concept_instance mb: m0
  where carrier = "{1::nat}" (transparent)
  by -

end
