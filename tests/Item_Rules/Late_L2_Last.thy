(*The late pass (32.5 of CONCEPT_DESIGN_B_REASONING.md): L2 after zq, Lcg and L3.  No entry is a
  cgu fact; cg zq reaches L2 through the row of Lcg, which the walk follows as a road to cgu zq,
  where L2 is new work*)
theory Late_L2_Last
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

declare Lcg [concept_intro] and L3 [concept_intro]

declare L2 [concept_intro]

ML \<open>Late.check_witnesses \<^context> "Late_L2_Last"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
