(*A parent of S1_Projection_Rule_Merge: the rule cg_cm*)
theory S1_Projection_Rule_Merge_B
  imports S1_World
begin

lemma cg_cm [concept_intro]: "cg G \<Longrightarrow> comm_monoid (group.monoid G)" sorry

end
