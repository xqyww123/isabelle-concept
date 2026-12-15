(*Reach through an ancestor (2 of the plan of part c): L3 first, then cmd zz, whose traversal
  fetches L3, filed under comm_monoid, an ancestor of cmd*)
theory Late_Ancestor_First
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

declare L3 [concept_intro]
declare cmd_zz [concept_intro]

ML \<open>
  val thy = \<^theory>;
  val _ = S1.pass thy (Late.has_from thy \<^context> "cmy zs2" @{thm L3})
    ["Late_Ancestor_First", "cmy zs2", "from L3"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
