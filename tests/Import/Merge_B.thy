(*the other side: an instance, a concept with a view and an instance of it*)
theory Merge_B
  imports Merge_Base
begin

concept_instance mi: mag
  where carrier = "UNIV :: int set"  op = "max"
  by auto

concept 'a two = carrier :: "'a set" + plus :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  + p: "'a mag" where carrier = carrier  op = plus

concept_instance ti: two
  where carrier = "UNIV :: nat set"  plus = "min"
  by auto

lemma (in mgh) mb [intro]: "mtag_b (mg.mm (mgh.GA \<S>))"
  sorry

end
