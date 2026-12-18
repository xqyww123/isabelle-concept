(*Step 4 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 4): an instance whose
  source has its own type, zpw = zp0, has the source equation of the view of its major parent,
  pmon.monoid zpw = pmon.monoid zp0, which completes the rule pc_pm*)
theory S4_Source_Of_Own_Type
  imports S4_World
begin

ML \<open>S1.start \<^theory>\<close>

lemma pc_pm [concept_intro]: "Pc P \<Longrightarrow> comm_monoid (pmon.monoid P)" sorry

concept_instance zp0: pmon
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  pt = "1" (transparent)
  sorry

concept_instance zpw: pmon = zp0 (transparent) sorry

ML \<open>S4.check \<^context> "Source_Of_Own_Type" \<^const_name>\<open>zpw\<close>
  "Pc zpw \<Longrightarrow> comm_monoid (pmon.monoid zpw)"
  "Pc zpw \<Longrightarrow> comm_monoid (pmon.monoid zp0)"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
