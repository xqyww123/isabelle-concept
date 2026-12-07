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
  where carrier = "{5::nat}"
  by -

concept 'a q0 = carrier :: "'a set"
  + q: "'a w" where carrier = carrier

end
