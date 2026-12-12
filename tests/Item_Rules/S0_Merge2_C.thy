(*A test of step 0 of the completion: a merge joins an entry into one
  with a stronger mark than either parent's, and completes it against a declaration that both
  parents have*)
theory S0_Merge2_C
  imports S0_Merge2_A S0_Merge2_B
begin

ML \<open>S0.start \<^theory>\<close>

text \<open>X is joined: in its own right (A's), safe by the user (B's), more than either parent
  has; both parents have completed against M1, so only the joined entry makes Z safe\<close>
ML \<open>
  val s = S0.safety_of \<^context> "csg (u b)" "Pk (c (m ?b)) \<Longrightarrow> csg (u ?b)";
  val _ = S0.note \<^theory> ((if s = ["safe by the user"] then "PASS" else "FAIL") ^
    " | Z after the merge has the mark of the joined X | " ^ commas s);
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
