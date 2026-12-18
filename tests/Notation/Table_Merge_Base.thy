theory Table_Merge_Base
  imports Table_Test
begin

text \<open>Nested concept instances without parameters declared in two branches: the build position of
  their names orders them, the same position by theory, whatever the order of a later theory's
  imports (6.3.2 class 5).  Here the first instance of hm; its second and the two instances of hn
  are declared in the two branches.\<close>

concept 'a hm = "'a group" + assumes hm_triv: "True"

concept_instance (in hm) hmp: pt
  where pt_carrier = "Pow (monoid.carrier (group.monoid \<S>))" (transparent)  pmul = "\<lambda>A B. A \<union> B" (transparent)
  by -

concept 'a hn = "'a group" + assumes hn_triv: "True"

text \<open>An instance that Table_Merge_A2 declares again (3.8).\<close>

concept 'a hs = "'a group" + assumes hs_triv: "True"

concept_instance (in hs) hsp: pt
  where pt_carrier = "Pow (monoid.carrier (group.monoid \<S>))" (transparent)  pmul = "\<lambda>A B. A \<union> B" (transparent)
  by -

end
