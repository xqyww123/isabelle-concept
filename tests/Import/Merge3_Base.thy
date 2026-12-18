(*test of the record of groups where theories are merged, the concept without a rule when one
  side opens its way (concept E, 2026-12-06)*)
theory Merge3_Base
  imports Concept.Concept
begin

consts t3 :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a m3 = carrier :: "'a set"
  + assumes z: "x \<in> carrier \<Longrightarrow> x \<in> carrier"

concept_instance (in m3) part: m3
  where carrier = A (transparent)
  if s: "A \<subseteq> m3.carrier \<S>"
  for A :: "'a set"
  sorry

concept 'a w3 = carrier :: "'a set"
  + v: "'a m3" where carrier = carrier

end
