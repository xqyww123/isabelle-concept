(*A parent of S4_Rule_Merge: the rule cg_cm*)
theory S4_Rule_Merge_B
  imports S4_World
begin

lemma cg_cm [concept_intro]: "cg G \<Longrightarrow> comm_monoid (group.monoid G)" sorry

end
