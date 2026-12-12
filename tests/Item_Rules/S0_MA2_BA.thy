(*The merge (32.6 of CONCEPT_DESIGN_B_REASONING.md): the entry of one parent is completed against
  the declaration of the other; the parents in the order B, A; the indexes agree with a scan*)
theory S0_MA2_BA
  imports S0_MA2_B S0_MA2_A
begin

ML \<open>S0.start \<^theory>\<close>

ML \<open>
  S0.expect \<^context> "the entry of one parent against the declaration of the other, BA"
    "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)" true;
  S0.index \<^theory> "after the merge, BA"
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
