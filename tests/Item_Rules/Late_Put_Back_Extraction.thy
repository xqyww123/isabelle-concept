(*Deletion (32.8 of CONCEPT_DESIGN_B_REASONING.md; 5 of the plan of part c): Lcg and Lcg2 both
  store cgu zq \<Longrightarrow> comm_monoid (un zm), which uz completes to comm_monoid zu.  Deleting Lcg2, declared
  with concept_extraction, puts the entry back for Lcg, and its completion comes back with it*)
theory Late_Put_Back_Extraction
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

declare Lcg [concept_intro] and Lcg2 [concept_extraction]
setup \<open>S1.feed (Concept_Reasoner.Concept_Definition "un_eq") @{thms uz}\<close>
declare Lcg2 [concept_extraction del]

ML \<open>
  val thy = \<^theory>;
  val _ = S1.pass thy (S4.has_conclusion thy \<^context> "comm_monoid zu")
    ["Put_Back_Extraction", "the completion comm_monoid zu is there after the deletion"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
