(*The other parent of Late_Merge: Lcg alone*)
theory Late_Merge_B
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

declare Lcg [concept_intro]

ML \<open>S1.finish \<^theory>\<close>

end
