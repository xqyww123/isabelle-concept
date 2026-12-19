(*one side: the instance part in m3, then a rule comes; a marked rule*)
theory Merge3_A
  imports Merge3_Base
begin

concept_instance (in m3) part: m3
  where carrier = A (transparent)
  if s: "A \<subseteq> m3.carrier \<S>"
  for A :: "'a set"
  sorry

lemma (in m3) r [intro, concept_export]: "x \<in> m3.carrier \<S> \<Longrightarrow> t3 (m3.carrier \<S>) x"
  sorry

lemma (in m3) l_one [concept_export]: "x \<in> m3.carrier \<S> \<Longrightarrow> x \<in> m3.carrier \<S> \<or> False"
  sorry

lemma (in m3) l_two [concept_export]:
  "x \<in> m3.carrier \<S> \<Longrightarrow> x \<in> m3.carrier \<S> \<or> x = x"
  "x \<in> m3.carrier \<S> \<Longrightarrow> x \<in> m3.carrier \<S> \<or> id x = x"
  sorry

end
