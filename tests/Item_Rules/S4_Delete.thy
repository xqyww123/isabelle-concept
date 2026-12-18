(*Deletion in step 4 of the completion (32.8 and 38.2 of CONCEPT_DESIGN_B_REASONING.md): deleting a
  rule deletes what the source equation of an instance completed of it*)
theory S4_Delete
  imports S4_World
begin

ML \<open>S1.start \<^theory>\<close>

lemma cg_cm [concept_intro]: "cg G \<Longrightarrow> comm_monoid (group.monoid G)" sorry

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

ML \<open>
  S1.expect \<^context> "Delete, before" "comm_monoid zm" true;
  S4.note_made_by_instance \<^theory> \<^const_name>\<open>zq\<close>
\<close>

declare cg_cm [concept_intro del]

ML \<open>
  S1.expect \<^context> "Delete, after" "comm_monoid zm" false;
  S1.expect \<^context> "Delete, after, written" "comm_monoid (group.monoid zq)" false;
  S4.note_made_by_instance \<^theory> \<^const_name>\<open>zq\<close>
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
