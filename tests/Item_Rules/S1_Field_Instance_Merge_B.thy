(*A parent of S1_Field_Instance_Merge: the rule of the instance center in the concept group*)
theory S1_Field_Instance_Merge_B
  imports S1_World
begin

concept_instance (in group) center: comm_group
  where group = "group.sub \<S> {x \<in> carrier_struct.carrier (semigroup.carrier_struct (monoid.semigroup (group.monoid \<S>))). Pc x}" (transparent)
  if c: "Pc \<S>"
  sorry

end
