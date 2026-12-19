(*one side: the instance part in m0, so the view of w brings its rules*)
theory Merge2_A
  imports Merge2_Base
begin

concept_instance (in m0) part: m0
  where carrier = A (transparent)
  if s: "A \<subseteq> m0.carrier \<S>"
  for A :: "'a set"
  sorry

text \<open>instances by names that another theory has: gx that of Merge2_Base, gy that of Merge2_B;
  gz has that of an instance of m2 in Merge2_C\<close>

concept_instance gx: m0
  where carrier = "{12::nat}" (transparent)
  by -

concept_instance gy: m0
  where carrier = "{13::nat}" (transparent)
  by -

concept_instance gz: m1
  where carrier = "{14::nat}" (transparent)
  by -

end
