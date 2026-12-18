(*an instance beside what Merge_A declares*)
theory Merge_B
  imports Match_Base
begin

concept_instance lb: monoid
  where carrier = "UNIV :: q set"  mult = qa  one = q1
  rewrites "dbl lb = qn"
  sorry

end
