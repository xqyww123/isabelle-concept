theory Table_Merge_A2
  imports Table_Merge_Base
begin

text \<open>The second instance of hm, in a later theory; the first of hn.\<close>

concept_instance (in hm) hmq: pt
  where pt_carrier = "{}"  pmul = "\<lambda>(A::'a set) B. A \<inter> B"
  by -

concept_instance (in hn) hnp: pt
  where pt_carrier = "Pow (monoid.carrier (group.monoid \<S>))"  pmul = "\<lambda>A B. A \<union> B"
  by -

text \<open>A name declared again in a later theory: the old instance brings nothing, though its build
  position is the smaller (6.3.2 class 5, 3.8).\<close>

concept_instance (in hs) hsp: pt
  where pt_carrier = "{}"  pmul = "\<lambda>(A::'a set) B. A \<inter> B"
  by -

context hs
begin

ML \<open>
val _ = check "the instance declared again"
  (reads \<^context> "(A::'a set) \<otimes> B" "pt.pmul (Table_Merge_A2.hs.hsp \<S>) A B");
\<close>

end

end
