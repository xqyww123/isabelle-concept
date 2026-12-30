(*A parent of S1_Projection_Instance_Merge: the concept group_hom*)
theory S1_Projection_Instance_Merge_A
  imports S1_World
begin

concept ('a, 'b) group_hom = "('a, 'b) monoid_hom"
  + GA: "'a group" where monoid = MA
  + GB: "'b group" where monoid = MB

end
