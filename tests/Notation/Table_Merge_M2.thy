theory Table_Merge_M2
  imports Table_Merge_A2 Table_Merge_B
begin

text \<open>Both branches, the new hsp first: the name reads the new instance (3.8).\<close>

context hs
begin

ML \<open>
val _ = check "after the merge, the instance declared again"
  (reads \<^context> "hsp" "Table_Merge_A2.hs.hsp \<S>");
\<close>

end

end
