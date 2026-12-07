(*one side: the instance in the concept is opened in the block of its concept, then a rule
  comes; a marked rule*)
theory Merge3_A
  imports Merge3_Base
begin

import_concept (in m3) part

lemma (in m3) r [intro, concept_export]: "x \<in> m3.carrier \<S> \<Longrightarrow> t3 (m3.carrier \<S>) x"
  sorry

lemma (in m3) l_one [concept_export]: "x \<in> m3.carrier \<S> \<Longrightarrow> x \<in> m3.carrier \<S> \<or> False"
  sorry

lemma (in m3) l_two [concept_export]:
  "x \<in> m3.carrier \<S> \<Longrightarrow> x \<in> m3.carrier \<S> \<or> x = x"
  "x \<in> m3.carrier \<S> \<Longrightarrow> x \<in> m3.carrier \<S> \<or> id x = x"
  sorry

end
