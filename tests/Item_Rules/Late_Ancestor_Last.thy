(*Reach through an ancestor (2 of the plan of part c): cmd zz first, then L3; cmd zz reaches L3,
  filed under comm_monoid, through that ancestor alone*)
theory Late_Ancestor_Last
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

declare cmd_zz [concept_intro]
declare L3 [concept_intro]

ML \<open>
  val thy = \<^theory>;
  val _ = S1.pass thy (Late.has_from thy \<^context> "cmy zs2" @{thm L3})
    ["Late_Ancestor_Last", "cmy zs2", "from L3"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
