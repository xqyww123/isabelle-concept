theory Table_Merge_B
  imports Table_Merge_Base
begin

text \<open>The other branch: nothing in the block of hm; in the block of hn, an instance at the same
  build position as the one of Table_Merge_A2.\<close>

concept_instance (in hn) hnq: pt
  where pt_carrier = "{}" (transparent)  pmul = "\<lambda>(A::'a set) B. A \<inter> B" (transparent)
  by -

end
