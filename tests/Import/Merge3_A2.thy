(*one side: the instance part in m3, and the theory ends there, the concept without a rule:
  the view of w3 has the group from the round that follows the declaration*)
theory Merge3_A2
  imports Merge3_Base
begin

concept_instance (in m3) part: m3
  where carrier = A (transparent)
  if s: "A \<subseteq> m3.carrier \<S>"
  for A :: "'a set"
  sorry

end
