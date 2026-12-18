(*the other side: the same group is taken by the path through the view; a global instance and a
  concept with a view read the table of w by that way; a rule changes the site mb; not
  committed*)
theory Merge2_B
  imports Merge2_Base
begin

import_concept (in w) v.part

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

import_concept (in m0) part_b

text \<open>an instance with a parameter, which is no site itself, and in its context a site\<close>

concept_instance mp: m0
  where carrier = "{n}" (transparent)
  for n :: nat
  by -

context mp begin
import_concept part
end

text \<open>rd declared again here too, apart from Merge2_A (2.5)\<close>

concept_instance (in m5) rd: m5
  where carrier = "A \<inter> A" (transparent)
  for A :: "'a set"
  sorry

import_concept (in m5) rd

lemma (in m5) r5b [concept_export]: "t5 (- m5.carrier \<S>) = True"
  sorry

end
