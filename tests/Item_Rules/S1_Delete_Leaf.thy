(*Deletion in step 1 of the completion (32.8 and 38.2 of CONCEPT_DESIGN_B_REASONING.md): deleting
  a rule deletes what the equations of the leaves that a header maps completed of it*)
theory S1_Delete_Leaf
  imports S1_World
begin

ML \<open>S1.start \<^theory>\<close>

concept 'a ring2 = "'a monoid" + add: "'a comm_group" where carrier = carrier

lemma cc [concept_intro]:
  "Pc G \<Longrightarrow> comm_group (group.sub G {x \<in> carrier_struct.carrier (semigroup.carrier_struct (monoid.semigroup (group.monoid G))). Pc x})"
  sorry

ML \<open>
  val goal = "Pc (ring2.add (r :: 'a ring2)) \<Longrightarrow> comm_group (group.sub (ring2.add r) {x \<in> carrier_struct.carrier (semigroup.carrier_struct (monoid.semigroup (ring2.monoid r))). Pc x})";
  S1.expect \<^context> "Delete_Leaf, before deletion" goal true;
  S1.note_made_by_concepts \<^theory>
\<close>

declare cc [concept_intro del]

ML \<open>
  S1.expect \<^context> "Delete_Leaf, deleted" goal false;
  S1.note_made_by_concepts \<^theory>
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
