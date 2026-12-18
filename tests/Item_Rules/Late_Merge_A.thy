(*One parent of Late_Merge: the instance zq, L2 and L3*)
theory Late_Merge_A
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

declare L2 [concept_intro] and L3 [concept_intro]

ML \<open>S1.finish \<^theory>\<close>

end
