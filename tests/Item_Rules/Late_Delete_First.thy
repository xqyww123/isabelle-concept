(*Deletion (32.8 of CONCEPT_DESIGN_B_REASONING.md; 5 of the plan of part c): the rules before
  zq, then Lcg deleted with concept_intro del and L3, declared with concept_extraction, deleted with
  concept_extraction del.  Each deletion completes what it puts back*)
theory Late_Delete_First
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

declare Lcg [concept_intro] and L2 [concept_intro] and L3 [concept_extraction]

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

declare Lcg [concept_intro del]
declare L3 [concept_extraction del]

ML \<open>S1.finish \<^theory>\<close>

end
