(*Deletion in step 1 of the completion (32.8 and 38.2 of CONCEPT_DESIGN_B_REASONING.md): deleting
  a rule deletes what the projection equations of a concept definition completed of it; where a
  second rule completes to the same proposition, that stays until the second is deleted too.  (Two
  rules of one proposition are one source: a deletion goes by the proposition.)*)
theory S1_Delete_Projection
  imports S1_World
begin

ML \<open>S1.start \<^theory>\<close>

concept ('a, 'b) group_hom = "('a, 'b) monoid_hom"
  + GA: "'a group" where monoid = MA
  + GB: "'b group" where monoid = MB

lemma qg_cm [concept_intro]: "Qg S \<Longrightarrow> comm_monoid (group.monoid S)" sorry
lemma qg_cm_ga [concept_intro]: "Qg (group_hom.GA h) \<Longrightarrow> comm_monoid (group.monoid (group_hom.GA h))" sorry

ML \<open>
  val goal = "Qg (group_hom.GA (h :: ('a, 'b) group_hom)) \<Longrightarrow> comm_monoid (monoid_hom.MA (group_hom.monoid_hom h))";
  S1.expect \<^context> "Delete_Projection, two sources" goal true;
  S1.note_made_by_concepts \<^theory>
\<close>

declare qg_cm [concept_intro del]

ML \<open>
  S1.expect \<^context> "Delete_Projection, one source deleted, the other keeps it" goal true;
  S1.note_made_by_concepts \<^theory>
\<close>

declare qg_cm_ga [concept_intro del]

ML \<open>
  S1.expect \<^context> "Delete_Projection, both sources deleted" goal false;
  S1.expect \<^context> "Delete_Projection, both deleted, written" "Qg (group_hom.GA (h :: ('a, 'b) group_hom)) \<Longrightarrow> comm_monoid (group.monoid (group_hom.GA h))" false;
  S1.note_made_by_concepts \<^theory>
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
