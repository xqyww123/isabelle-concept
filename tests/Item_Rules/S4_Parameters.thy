(*Step 4 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 4): an instance with a
  parameter, whose source has it too: group.monoid (zn ?n) = zmp ?n completes the rule cg_cm*)
theory S4_Parameters
  imports S4_World
begin

ML \<open>S1.start \<^theory>\<close>

lemma cg_cm [concept_intro]: "cg G \<Longrightarrow> comm_monoid (group.monoid G)" sorry

concept_instance zmp: monoid
  where carrier = "{0..n}" (transparent)  mult = "max" (transparent)  one = "0" (transparent)
  for n :: int
  sorry

concept_instance zn: cg where monoid = "zmp n" (transparent)  inv = "uminus" (transparent) for n :: int sorry

ML \<open>S4.check \<^context> "Parameters" \<^const_name>\<open>zn\<close>
  "comm_monoid (group.monoid (zn n))"
  "comm_monoid (zmp n)"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
