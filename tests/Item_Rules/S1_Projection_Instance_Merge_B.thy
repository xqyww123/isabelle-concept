(*A parent of S1_Projection_Instance_Merge: the rule of the instance ab in the concept group*)
theory S1_Projection_Instance_Merge_B
  imports S1_World
begin

concept_instance (in group) ab: comm_group where group = "\<S>" (transparent) if q: "Qg \<S>" sorry

end
