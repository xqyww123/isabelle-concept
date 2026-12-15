(*Test 7: hd first, then fg, then the equation as the declaration of an instance: its
  completion is taken apart (32.4), and hd acts in that traversal*)
theory Late_FG_Apart_First
  imports Late_FG_World
begin

ML \<open>S1.start \<^theory>\<close>

declare hd [concept_intro]
declare fg [concept_intro]
setup \<open>S1.feed (Concept_Reasoner.Instance "fg_eq") @{thms dfg}\<close>

ML \<open>FG.check \<^context> "Late_FG_Apart_First"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
