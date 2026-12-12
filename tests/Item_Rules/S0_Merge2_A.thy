(*A parent of S0_Merge2_C: the rule x in its own right, unsafe, which M1 completes to an
  unsafe Z*)
theory S0_Merge2_A
  imports S0_Merge2_Base
begin

ML \<open>S0.start \<^theory>\<close>

text \<open>X in its own right, unsafe; M1 completes it to Z, unsafe\<close>
lemma x [concept_intro]: "Pk (c a :: 'a semigroup) \<Longrightarrow> csg (v a :: 'a semigroup)" sorry

ML \<open>
  val s = S0.safety_of \<^context> "csg (u b)" "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)";
  val _ = S0.note \<^theory> ((if s = ["unsafe"] then "PASS" else "FAIL") ^ " | Z in A is unsafe | " ^ commas s);
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
