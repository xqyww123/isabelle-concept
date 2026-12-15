(*Test 7: fg and the equation as the declaration of a concept first, then hd, which walks what
  they stored (32.5)*)
theory Late_FG_Alone_Last
  imports Late_FG_World
begin

ML \<open>S1.start \<^theory>\<close>

declare fg [concept_intro]
setup \<open>S1.feed (Concept_Reasoner.Concept_Definition "fg_eq") @{thms dfg}\<close>
declare hd [concept_intro]

ML \<open>FG.check \<^context> "Late_FG_Alone_Last"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
