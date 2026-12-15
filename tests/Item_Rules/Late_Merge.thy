(*The beginning of a theory (32.5, 32.6 of CONCEPT_DESIGN_B_REASONING.md): Lcg is pending in the
  merge, so the entries of Late_Merge_A that reach it are walked for it*)
theory Late_Merge
  imports Late_Merge_A Late_Merge_B
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>Late.check_witnesses \<^context> "Merge"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
