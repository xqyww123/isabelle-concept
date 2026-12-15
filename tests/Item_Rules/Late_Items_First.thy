(*Item rows after the rule (26 and 32.5 of CONCEPT_DESIGN_B_REASONING.md): L3 before the concept cgw,
  whose item row cgw ?S \<Longrightarrow> comm_monoid (un2 (group.monoid ?S)) is stored without a traversal; the
  writing walks it for L3, which stores cmy (sm (group.monoid ?S))*)
theory Late_Items_First
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

declare L3 [concept_intro]

concept 'a cgw = "'a group" + assumes w: "comm_monoid (un2 (group.monoid \<S>))"

ML \<open>
  val thy = \<^theory>;
  val _ = S1.pass thy (Late.has_from thy \<^context> "cmy (sm (group.monoid ?S))" @{thm L3})
    ["Items_First", "cmy (sm (group.monoid ?S))", "from L3"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
