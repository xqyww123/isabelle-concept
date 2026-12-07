(*test of the import where theories are merged (concept E, 2026-12-06)*)
theory Merge_Base
  imports Concept.Concept
begin

concept 'a mag = carrier :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> op x y \<in> carrier"

end
