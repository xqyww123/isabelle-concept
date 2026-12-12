(*The merge (32.6 of CONCEPT_DESIGN_B_REASONING.md): X, in its own right in one parent and closed
  in the other, is joined into one in its own right, which the beginning of the theory completes
  against M1 to Z*)
theory S0_Merge_C
  imports S0_Merge_A S0_Merge_B
begin

ML \<open>S0.start \<^theory>\<close>

ML \<open>
  S0.expect \<^context> "X own after the merge" "Pk (c ?a) \<Longrightarrow> csg (v ?a)" true;
  S0.expect \<^context> "Z after the merge: the own X against M1" "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" true
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
