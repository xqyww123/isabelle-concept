theory Table_Merge_A2
  imports Table_Merge_Base
begin

text \<open>A name declared again in a later theory reads the new instance (3.8).\<close>

concept_instance (in hs) hsp: pt
  where pt_carrier = "{}" (transparent)  pmul = "\<lambda>(A::'a set) B. A \<inter> B" (transparent)
  by -

context hs
begin

ML \<open>
val _ = check "the instance declared again" (reads \<^context> "hsp" "Table_Merge_A2.hs.hsp \<S>");
\<close>

end

end
