(*The order of declarations in step 1 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md,
  item 1, and 32.1, each pair of kinds of declarations in either order): two independent concept
  definitions: C is group_hom, D is group_hom2; R is the rule qg_cm.  Declared in the order RDC;
  every order proves the goals*)
theory S1_Order_Concepts_Independent_RDC
  imports S1_World
begin

ML \<open>S1.start \<^theory>\<close>

lemma qg_cm [concept_intro]: "Qg S \<Longrightarrow> comm_monoid (group.monoid S)" sorry

concept ('a, 'b) group_hom2 = "('a, 'b) monoid_hom"
  + GA2: "'a group" where monoid = MA

concept ('a, 'b) group_hom = "('a, 'b) monoid_hom"
  + GA: "'a group" where monoid = MA
  + GB: "'b group" where monoid = MB

ML \<open>S1.expect \<^context> "Order_Concepts_Independent RDC, goal 1"
  "Qg (group_hom.GA (h :: ('a, 'b) group_hom)) \<Longrightarrow> comm_monoid (monoid_hom.MA (group_hom.monoid_hom h))" true\<close>
ML \<open>S1.expect \<^context> "Order_Concepts_Independent RDC, goal 2"
  "Qg (group_hom2.GA2 (h :: ('a, 'b) group_hom2)) \<Longrightarrow> comm_monoid (monoid_hom.MA (group_hom2.monoid_hom h))" true\<close>
ML \<open>S1.note_made_by_concepts \<^theory>\<close>

ML \<open>S1.finish \<^theory>\<close>

end
