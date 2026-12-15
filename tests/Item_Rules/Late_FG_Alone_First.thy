(*Test 7: hd first, then fg, then the equation as the declaration of a concept: what it
  completes is stored alone and walked for hd (4.2)*)
theory Late_FG_Alone_First
  imports Late_FG_World
begin

ML \<open>S1.start \<^theory>\<close>

declare hd [concept_intro]
declare fg [concept_intro]
setup \<open>S1.feed (Concept_Reasoner.Concept_Definition "fg_eq") @{thms dfg}\<close>

ML \<open>FG.check \<^context> "Late_FG_Alone_First"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
