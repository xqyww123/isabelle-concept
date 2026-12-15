(*Test 3 of the plan of part c: a walked row whose road forms nothing.  cg zg, whose list's items
  are passed over.  hc and the equation of FCS are recorded*)
theory Late_Road_B
  imports Late_FG_World
begin

axiomatization zg :: "int group" where cg_zg: "cg zg"
declare cg_zg [concept_intro]

declare hc [concept_intro]
setup \<open>S1.feed (Concept_Reasoner.Concept_Definition "fc_eq") @{thms dfc}\<close>

end
