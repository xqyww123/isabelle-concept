(*an instance and a concept beside those of Merge_B; the rule of concept_import_simp is one that
  only this theory has*)
theory Merge_A
  imports Match_Base
begin

concept_instance ma: monoid
  where carrier = "UNIV :: q set" (transparent)  mult = qa (transparent)  one = q0 (transparent)
  sorry

concept 'a near = "'a monoid" + plus :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  + add: "'a monoid" where carrier = carrier  mult = plus  one = one

lemma loop_at_par: "loop_at (par k) = k" sorry

declare loop_at_par [concept_import_simp]

end
