(*one side: a rule of the concept*)
theory Merge_A
  imports Merge_Base
begin

lemma (in mag) idem [simp, concept_export]:
  "x \<in> mag.carrier \<S> \<Longrightarrow> mag.op \<S> (mag.op \<S> x x) x = x"
  sorry

end
