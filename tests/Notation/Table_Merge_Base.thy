theory Table_Merge_Base
  imports Table_Test
begin

text \<open>Imports in a block, merged from two branches: the build position orders them, the same
  position by theory, whatever the order of a later theory's imports (6.3.2 class 5).  Here the
  first import in the block of hm; the two instances of hn are imported in the two branches.\<close>

concept 'a hm = "'a group" + assumes hm_triv: "True"

concept_instance (in hm) hmp: pt
  where pt_carrier = "Pow (monoid.carrier (group.monoid \<S>))"  pmul = "\<lambda>A B. A \<union> B"
  by -

concept_instance (in hm) hmq: pt
  where pt_carrier = "{}"  pmul = "\<lambda>(A::'a set) B. A \<inter> B"
  by -

import_concept (in hm) hmp

concept 'a hn = "'a group" + assumes hn_triv: "True"

concept_instance (in hn) hnp: pt
  where pt_carrier = "Pow (monoid.carrier (group.monoid \<S>))"  pmul = "\<lambda>A B. A \<union> B"
  by -

concept_instance (in hn) hnq: pt
  where pt_carrier = "{}"  pmul = "\<lambda>(A::'a set) B. A \<inter> B"
  by -

end
