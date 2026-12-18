(*test of import_concept in the context of an instance where theories are merged (concept E,
  2026-12-07): the base*)
theory Merge4_Base
  imports Concept.Concept
begin

consts tag_k1 :: "'a \<Rightarrow> bool"
consts tag_k2 :: "'a \<Rightarrow> bool"

concept 'a m4x = carrier :: "'a set" + one :: 'a

concept_instance (in m4x) kp4: m4x
  where carrier = H (transparent)  one = "m4x.one \<S>" (transparent)
  if one_h: "m4x.one \<S> \<in> H"
  for H :: "'a set"
  sorry

lemma (in m4x) k_one [simp, concept_export]: "tag_k1 (m4x.carrier \<S>) = True"
  sorry

concept_instance zm4: m4x where carrier = "UNIV :: int set" (transparent)  one = "0" (transparent) by -

end
