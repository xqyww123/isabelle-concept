(*test of the record of groups where theories are merged (concept E, 2026-12-06); not
  committed*)
theory Merge2_Base
  imports Concept.Concept
begin

consts t2 :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a m0 = carrier :: "'a set"
  + assumes z: "x \<in> carrier \<Longrightarrow> x \<in> carrier"

concept_instance (in m0) part: m0
  where carrier = A (transparent)
  if s: "A \<subseteq> m0.carrier \<S>"
  for A :: "'a set"
  sorry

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

text \<open>an instance in a concept that later theories declare again (2.5): rd here, in Merge2_A
  and in Merge2_B; zr imports it in its context here and in Merge2_A\<close>

consts t5 :: "'a set \<Rightarrow> bool"

concept 'a m5 = carrier :: "'a set"
  + assumes m5_ax: "x \<in> carrier \<Longrightarrow> x \<in> carrier"

concept_instance (in m5) rd: m5
  where carrier = A (transparent)
  for A :: "'a set"
  sorry

import_concept (in m5) rd

concept_instance zr: m5
  where carrier = "{21::nat}" (transparent)
  by -

context zr begin import_concept rd end

lemma (in m5) r5 [concept_export]: "m5.carrier \<S> \<union> {} = m5.carrier \<S>"
  sorry

end
