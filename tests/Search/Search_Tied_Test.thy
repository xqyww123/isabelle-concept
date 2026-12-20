theory Search_Tied_Test
  imports Search_Test
begin

text \<open>Solutions that tie are collected at the distance 0 too, at the top goal and at every
  goal below it; at one distance a solution that leaves no condition comes first in the queue,
  and it is then the result alone (the owner's decisions of 2026-11-27 and 2026-11-29,
  CONCEPT_FACT_CACHE_PLAN.md section 2 item 4).  That such a first solution ends the search is
  pinned in Search_Kernel_Test, where the goals expanded can be seen.\<close>

axiomatization z0 :: "'a grp \<Rightarrow> 'a grp" and z0w :: "'a grp \<Rightarrow> 'a grp"
    and z0u :: "'a grp \<Rightarrow> 'a grp" and z0y :: "'a grp \<Rightarrow> 'a grp"
    and z0A :: "'a grp \<Rightarrow> bool" and z0B :: "'a grp \<Rightarrow> bool" and z0C :: "'a grp \<Rightarrow> bool"
  where z0_a: "z0A G \<Longrightarrow> grp (z0 G)"
    and z0_b: "z0B G \<Longrightarrow> grp (z0 G)"
    and z0w_both: "grp (z0 G) \<Longrightarrow> grp (z0u G) \<Longrightarrow> cgrp (z0w G)"
    and z0u_c: "z0C G \<Longrightarrow> grp (z0u G)"
    and z0y_a: "z0A G \<Longrightarrow> grp (z0y G)"
    and z0y_free: "grp (z0y G)"

text \<open>z0_a and z0_b are safe, on their own concept: both leave a condition at the distance 0.
  z0w_both is safe and leaves none; of its premises, grp (z0 G) is solved at the distance 0, and
  grp (z0u G) by the unsafe rule z0u_c, whose condition stands at the distance 1: the example of
  the decision of 2026-11-29.  z0y_free leaves no condition.\<close>

declare z0_a [concept_intro!] and z0_b [concept_intro!]
declare z0w_both [concept_intro!] and z0u_c [concept_intro]
declare z0y_a [concept_intro!] and z0y_free [concept_intro!]

lemma
  fixes G :: "'a grp"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun one s = S.search (Config.put Concept_Search.max_solution_number 1 ctxt) NONE s;
    val _ = S.expect
     [(*the top goal: both solutions, at the distance 0*)
      ("two solutions tie at the distance 0",
        "found: grp (z0 G) by z0_a [cond z0A G] | z0_b [cond z0B G]; " ^
          "conditions [z0A G \<or> z0B G]",
        S.search ctxt NONE "grp (z0 G)"),
      (*a goal below the top goal, in a solution of the distance 1: the premise grp (z0 G), whose
        own solutions stand at the distance 0, has both*)
      ("a goal below the top goal collects them as well",
        "found: cgrp (z0w G) by z0w_both [(grp (z0 G) by z0_a [cond z0A G] | z0_b [cond z0B G]), " ^
          "(grp (z0u G) by z0u_c [cond z0C G])]; conditions [z0A G \<or> z0B G, z0C G]",
        S.search ctxt NONE "cgrp (z0w G)"),
      (*the solution without conditions comes first in the queue, before the one with a
        condition, which was declared first: it is the result alone*)
      ("a solution that leaves no condition is the only one",
        "found: grp (z0y G) by z0y_free; conditions []",
        S.search ctxt NONE "grp (z0y G)"),
      (*where one solution is all that is wanted, the first*)
      ("one solution wanted", "found: grp (z0 G) by z0_a [cond z0A G]; conditions [z0A G]",
        one "grp (z0 G)")];
  \<close>
  show ?thesis ..
qed

text \<open>A Pure conjunction stays as written on its own and becomes a conjunction of HOL
  inside a disjunction.\<close>
axiomatization z_pair :: "nat grp" and z_a :: bool and z_b :: bool and z_c :: bool
  where z_ab: "(z_a &&& z_b) \<Longrightarrow> grp z_pair"
    and z_other: "z_c \<Longrightarrow> grp z_pair"
declare z_ab [concept_intro]

ML_val \<open>
  val th = Concept_Fact.prove_prop \<^context> (\<^prop>\<open>grp z_pair\<close>, Position.none);
  val _ = \<^assert> (Thm.eq_thm_prop (th, @{thm z_ab}));
\<close>

declare z_other [concept_intro]

ML_val \<open>
  val th = Concept_Fact.prove_prop \<^context> (\<^prop>\<open>grp z_pair\<close>, Position.none);
  val _ = \<^assert> (null (Thm.hyps_of th) andalso member (op aconv)
    [\<^prop>\<open>z_a \<and> z_b \<or> z_c \<Longrightarrow> grp z_pair\<close>, \<^prop>\<open>z_c \<or> z_a \<and> z_b \<Longrightarrow> grp z_pair\<close>]
    (Thm.prop_of th));
\<close>

end
