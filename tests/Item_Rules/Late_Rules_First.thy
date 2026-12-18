(*The late pass (32.5 of CONCEPT_DESIGN_B_REASONING.md), every rule before the instance zq: no
  late pass; the declaration of zq meets the rules in its traversal (31)*)
theory Late_Rules_First
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

declare Lcg [concept_intro] and L2 [concept_intro] and L3 [concept_intro]

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

ML \<open>Late.check_witnesses \<^context> "Late_Rules_First"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
