(*Deletion in step 1 of the completion (32.8 and 38.2 of CONCEPT_DESIGN_B_REASONING.md): deleting
  a rule deletes what the equations of an instance completed of it, also where they completed
  further what the projection equations of a concept definition had completed of it*)
theory S1_Delete_Rewrites
  imports S1_World
begin

ML \<open>S1.start \<^theory>\<close>

consts zG :: "int group" zM2 :: "int monoid"

concept ('a, 'b) group_hom = "('a, 'b) monoid_hom"
  + GA: "'a group" where monoid = MA
  + GB: "'b group" where monoid = MB

consts zh :: "(int, int) group_hom" zM :: "int monoid"
lemma zi: "monoid_hom.MA (group_hom.monoid_hom zh) = zM" sorry
setup \<open>S1.feed (Concept_Reasoner.Instance "test: zi") @{thms zi}\<close>
lemma zg: "group.monoid zG = zM2" sorry
setup \<open>S1.feed (Concept_Reasoner.Instance "test: zg") @{thms zg}\<close>

lemma qg_cm [concept_intro]: "Qg S \<Longrightarrow> comm_monoid (group.monoid S)" sorry

ML \<open>
  S1.expect \<^context> "Delete_Rewrites, rewrites, before deletion" "Qg zG \<Longrightarrow> comm_monoid zM2" true;
  S1.expect \<^context> "Delete_Rewrites, rewrites after a projection equation, before deletion" "Qg (group_hom.GA zh) \<Longrightarrow> comm_monoid zM" true
\<close>

declare qg_cm [concept_intro del]

ML \<open>
  S1.expect \<^context> "Delete_Rewrites, rewrites, deleted" "Qg zG \<Longrightarrow> comm_monoid zM2" false;
  S1.expect \<^context> "Delete_Rewrites, rewrites after a projection equation, deleted" "Qg (group_hom.GA zh) \<Longrightarrow> comm_monoid zM" false;
  S1.note_made_by_concepts \<^theory>
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
