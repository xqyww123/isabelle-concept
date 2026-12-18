(*Deletion (32.8 of CONCEPT_DESIGN_B_REASONING.md; 5 of the plan of part c): zq, L2 and L3,
  then Lcg late; then the same deletions as in Late_Delete_First*)
theory Late_Delete_Last
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

declare L2 [concept_intro] and L3 [concept_extraction]
declare Lcg [concept_intro]

declare Lcg [concept_intro del]
declare L3 [concept_extraction del]

ML \<open>S1.finish \<^theory>\<close>

end
