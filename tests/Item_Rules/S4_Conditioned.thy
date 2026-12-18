(*Step 4 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 4): an instance with a
  condition.  The source equation of zk has the premise concept zk, which goes first, as a
  condition, in what it completes; the goal holds where the condition of the instance does*)
theory S4_Conditioned
  imports S4_World
begin

ML \<open>S1.start \<^theory>\<close>

lemma cg_cm [concept_intro]: "cg G \<Longrightarrow> comm_monoid (group.monoid G)" sorry

concept_instance zk: cg where monoid = zm (transparent)  inv = "uminus" (transparent) if c: "Qg (0 :: int)" sorry

ML \<open>S4.check \<^context> "Conditioned" \<^const_name>\<open>zk\<close>
  "Qg (0 :: int) \<Longrightarrow> comm_monoid (group.monoid zk)"
  "Qg (0 :: int) \<Longrightarrow> comm_monoid zm"\<close>

ML \<open>
  val thy = \<^theory>;
  val c = S1.prop \<^context> "comm_monoid zm";
  val ck = S1.prop \<^context> "concept zk";
  val made =
    S4.made_by_instance thy \<^const_name>\<open>zk\<close>
    |> filter (fn p => Logic.strip_imp_concl p aconv c);
  fun condition_first p = (case Logic.strip_imp_prems p of q :: _ => q aconv ck | [] => false);
  val _ = S1.pass thy (not (null made) andalso forall condition_first made)
    ["Conditioned, concept zk first in what the source equation of zk completes",
     "entries " ^ string_of_int (length made)];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
