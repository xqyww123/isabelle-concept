(*Item rows before the rule (32.5 of CONCEPT_DESIGN_B_REASONING.md): the concept cgw, then L3,
  which walks the item row of cgw*)
theory Late_Items_Last
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

concept 'a cgw = "'a group" + assumes w: "comm_monoid (un2 (group.monoid \<S>))"

declare L3 [concept_intro]

ML \<open>
  val thy = \<^theory>;
  val _ = S1.pass thy (Late.has_from thy \<^context> "cmy (sm (group.monoid ?S))" @{thm L3})
    ["Items_Last", "cmy (sm (group.monoid ?S))", "from L3"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
