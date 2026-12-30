(*A parent of S1_Field_Instance_Merge: the concept ring2*)
theory S1_Field_Instance_Merge_A
  imports S1_World
begin

concept 'a ring2 = "'a monoid" + add: "'a comm_group" where carrier = carrier

end
