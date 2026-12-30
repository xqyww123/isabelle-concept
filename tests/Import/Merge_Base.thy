(*test of the import where theories are merged (concept E, 2026-12-06)*)
theory Merge_Base
  imports Concept.Concept
begin

concept 'a mag = carrier :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> op x y \<in> carrier"

text \<open>a concept with a projection equation, whose block rules have copies at the concept itself\<close>

concept 'a mm = carrier :: "'a set" + one :: 'a
concept 'a mg = "'a mm" + inv :: "'a \<Rightarrow> 'a"
concept ('a, 'b) mmh = MA: "'a mm" + MB: "'b mm" + f :: "'a \<Rightarrow> 'b"
concept ('a, 'b) mgh = "('a, 'b) mmh" + GA: "'a mg" where mm = MA

consts mtag_a :: "'a mm \<Rightarrow> bool"  mtag_b :: "'a mm \<Rightarrow> bool"

end
