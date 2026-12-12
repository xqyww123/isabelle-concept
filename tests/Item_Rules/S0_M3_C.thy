(*The merge of three parents (32.6 of CONCEPT_DESIGN_B_REASONING.md): the second has the entry,
  the first and the third the declaration; the indexes agree with a scan*)
theory S0_M3_C
  imports S0_M3_P1 S0_MA2_A S0_M3_P3
begin

ML \<open>S0.start \<^theory>\<close>

ML \<open>
  S0.expect \<^context> "three parents: the second has the entry, the first and third the declaration"
    "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" true;
  S0.index \<^theory> "after the merge of three"
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
