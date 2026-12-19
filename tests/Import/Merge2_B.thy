(*the other side, without part: a global instance and a concept with a view read the table of
  w; a rule changes the site mb; not committed*)
theory Merge2_B
  imports Merge2_Base
begin

lemma (in m0) r_B [concept_export]: "x \<in> m0.carrier \<S> \<Longrightarrow> x \<in> m0.carrier \<S> \<or> id x = x"
  sorry

concept_instance wj: w
  where carrier = "{5::nat}" (transparent)
  by -

concept 'a q0 = carrier :: "'a set"
  + q: "'a w" where carrier = carrier

text \<open>an instance by the name of one in Merge2_A\<close>

concept_instance gy: m0
  where carrier = "{15::nat}" (transparent)
  by -

text \<open>an instance in the concept of another theory\<close>

concept_instance (in m0) part_b: m0
  where carrier = A (transparent)
  if s: "A \<subseteq> m0.carrier \<S>"
  for A :: "'a set"
  sorry

text \<open>an instance with a parameter, a site\<close>

concept_instance mp: m0
  where carrier = "{n}" (transparent)
  for n :: nat
  by -

end
