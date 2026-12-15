(*a theory that opens both ways of the group, the one through the block of w first, and has a
  rule between them: its view passes the note of that rule*)
theory Merge2_T
  imports Merge2_Base
begin

import_concept (in w) v.part

lemma (in m0) r_T [concept_export]: "x \<in> m0.carrier \<S> \<Longrightarrow> x \<in> m0.carrier \<S> \<or> x = id x"
  sorry

import_concept (in m0) part

end
