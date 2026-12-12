(*The order of declarations in step 1 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md,
  item 1, and 32.1, each pair of kinds of declarations in either order): two concept definitions
  in a chain: C is group_hom, D is XH, which has a part of type group_hom, so C comes before D; R
  is the rule two_layers.  Declared in the order CRD; every order proves the goals*)
theory S1_Order_Concepts_Chain_CRD
  imports S1_World
begin

ML \<open>S1.start \<^theory>\<close>

concept ('a, 'b) group_hom = "('a, 'b) monoid_hom"
  + GA: "'a group" where monoid = MA
  + GB: "'b group" where monoid = MB

lemma two_layers [concept_intro]: "Qg S \<Longrightarrow> csg (monoid.semigroup (group.monoid S))" sorry

concept ('a, 'b) XH = SG: "'a semigroup" + H: "('a, 'b) group_hom" where SA = SG

ML \<open>S1.expect \<^context> "Order_Concepts_Chain CRD, goal 1"
  "Qg (group_hom.GA (h :: ('a, 'b) group_hom)) \<Longrightarrow> csg (semigroup_hom.SA (monoid_hom.semigroup_hom (group_hom.monoid_hom h)))" true\<close>
ML \<open>S1.expect \<^context> "Order_Concepts_Chain CRD, goal 2"
  "Qg (group_hom.GA (XH.H (y :: ('a, 'b) XH))) \<Longrightarrow> csg (XH.SG y)" true\<close>
ML \<open>S1.note_made_by_concepts \<^theory>\<close>

ML \<open>S1.finish \<^theory>\<close>

end
