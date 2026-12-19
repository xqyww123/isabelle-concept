(*a theory without part, with a rule*)
theory Merge2_T
  imports Merge2_Base
begin

lemma (in m0) r_T [concept_export]: "x \<in> m0.carrier \<S> \<Longrightarrow> x \<in> m0.carrier \<S> \<or> x = id x"
  sorry

end
