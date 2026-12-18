(*The late pass (32.5 of CONCEPT_DESIGN_B_REASONING.md): Lcg after zq, L2 and L3.  The walk of
  cg zq for Lcg stores comm_monoid (un zm); below that new work the older L2 acts at cgu zq, the
  D t of Lcg, and the older L3 at comm_monoid (un zm), the item that Lcg forms*)
theory Late_Lcg_Last
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

declare L2 [concept_intro] and L3 [concept_intro]

declare Lcg [concept_intro]

ML \<open>Late.check_witnesses \<^context> "Late_Lcg_Last"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
