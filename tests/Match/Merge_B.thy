(*an instance beside what Merge_A declares*)
theory Merge_B
  imports Match_Base
begin

concept_instance lb: monoid
  where carrier = "UNIV :: q set" (transparent)  mult = qa (transparent)  one = q1 (transparent)
  rewrites "dbl lb = qn"
  sorry

end
