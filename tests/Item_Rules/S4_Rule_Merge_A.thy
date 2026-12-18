(*A parent of S4_Rule_Merge: the instance zq*)
theory S4_Rule_Merge_A
  imports S4_World
begin

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

end
