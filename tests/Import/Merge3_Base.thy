(*test of theories that are merged, the instance part in m3 declared on one side while m3 has
  no rule (concept E, 2026-12-06)*)
theory Merge3_Base
  imports Concept.Concept
begin

consts t3 :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a m3 = carrier :: "'a set"
  + assumes z: "x \<in> carrier \<Longrightarrow> x \<in> carrier"

concept 'a w3 = carrier :: "'a set"
  + v: "'a m3" where carrier = carrier

end
