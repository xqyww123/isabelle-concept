(*The late pass (32.5 of CONCEPT_DESIGN_B_REASONING.md): L3 after zq, Lcg and L2.  The entry
  comm_monoid (un zm), which Lcg stored, is walked for L3*)
theory Late_L3_Last
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

declare Lcg [concept_intro] and L2 [concept_intro]

declare L3 [concept_intro]

ML \<open>Late.check_witnesses \<^context> "Late_L3_Last"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
