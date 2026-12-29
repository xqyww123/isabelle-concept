theory Table_Merge_Base
  imports Table_Test
begin

text \<open>A nested concept instance that Table_Merge_A2 declares again, in a later theory (3.8).\<close>

concept 'a hs = "'a group" + assumes hs_triv: "True"

concept_instance (in hs) hsp: pt
  where pt_carrier = "Pow (monoid.carrier (group.monoid \<S>))" (transparent)  pmul = "\<lambda>A B. A \<union> B" (transparent)
  by -

end
