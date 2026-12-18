theory Table_Merge_M2
  imports Table_Merge_A2 Table_Merge_B
begin

text \<open>Both branches, imported in this order: the first instance still comes first.\<close>

context hm
begin

ML \<open>
val _ = check "after the merge, the instance with the smaller build position"
  (reads \<^context> "(A::'a set) \<otimes> B" "pt.pmul (hm.hmp \<S>) A B");
\<close>

end

context hn
begin

ML \<open>
val _ = check "after the merge, the same build position: the instance of the theory first by name"
  (reads \<^context> "(A::'a set) \<otimes> B" "pt.pmul (hn.hnp \<S>) A B");
\<close>

end

end
