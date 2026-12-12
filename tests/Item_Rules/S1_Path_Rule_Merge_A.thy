(*A parent of S1_Path_Rule_Merge: the concept X*)
theory S1_Path_Rule_Merge_A
  imports S1_World
begin

concept 'a X = M: "'a monoid" + R: "'a ring" where add.monoid = M

end
