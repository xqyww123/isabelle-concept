(*The order of declarations in step 1 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md,
  item 1, and 32.1, each pair of kinds of declarations in either order): a concept definition and
  an independent instance: C is group_hom, I the equation zg fed as an instance's rewrites; R is
  the rule qg_cm.  Declared in the order CRI; every order proves the goals*)
theory S1_Order_Instance_Independent_CRI
  imports S1_World
begin

ML \<open>S1.start \<^theory>\<close>

concept ('a, 'b) group_hom = "('a, 'b) monoid_hom"
  + GA: "'a group" where monoid = MA
  + GB: "'b group" where monoid = MB

lemma qg_cm [concept_intro]: "Qg S \<Longrightarrow> comm_monoid (group.monoid S)" sorry

consts zG :: "int group" zM2 :: "int monoid"
lemma zg: "group.monoid zG = zM2" sorry
setup \<open>S1.feed (Concept_Reasoner.Instance "test: zg") @{thms zg}\<close>

ML \<open>S1.expect \<^context> "Order_Instance_Independent CRI, goal 1"
  "Qg (group_hom.GA (h :: ('a, 'b) group_hom)) \<Longrightarrow> comm_monoid (monoid_hom.MA (group_hom.monoid_hom h))" true\<close>
ML \<open>S1.expect \<^context> "Order_Instance_Independent CRI, goal 2"
  "Qg zG \<Longrightarrow> comm_monoid zM2" true\<close>
ML \<open>S1.note_made_by_concepts \<^theory>\<close>

ML \<open>S1.finish \<^theory>\<close>

end
