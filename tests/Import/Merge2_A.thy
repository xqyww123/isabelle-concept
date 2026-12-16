(*one side: the instance in the concept is opened in the block of its concept, so the view of
  w brings its rules*)
theory Merge2_A
  imports Merge2_Base
begin

import_concept (in m0) part

text \<open>instances by names that another theory has: gx that of Merge2_Base, gy that of Merge2_B;
  gz has that of an instance of m2 in Merge2_C\<close>

concept_instance gx: m0
  where carrier = "{12::nat}"
  by -

concept_instance gy: m0
  where carrier = "{13::nat}"
  by -

concept_instance gz: m1
  where carrier = "{14::nat}"
  by -

end
