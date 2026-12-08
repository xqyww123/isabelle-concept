theory Wrapper_Cases_Test
  imports Closing_Test
begin

text \<open>A condition under a wrapper, closed by a premise in either writing: the hypothesis of the
  wrapper as the rule writes it (okcore G) or as the selector Simpset shows it
  (mon.carrier (grp.mon G)); the cases of the review of 2026-12-04, and more.\<close>

axiomatization wjv :: "'a grp \<Rightarrow> 'a grp"
    and wpl :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp" and wpl1 :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wpl2 :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wsd :: "'a grp \<Rightarrow> 'a grp"
    and wmo :: "'a grp \<Rightarrow> 'a grp" and wmp :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wjw3 :: "'a grp \<Rightarrow> 'a grp"
    and wmr :: "'a grp \<Rightarrow> 'a grp" and wms :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wmt :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wkk :: "'a grp \<Rightarrow> 'a grp"
    and wpm :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp" and wpm1 :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wpm2 :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wxj :: "'a grp \<Rightarrow> 'a grp"
  where wjv_at: "(\<And>i. i \<in> okcore G \<Longrightarrow> i \<notin> S \<Longrightarrow> cgrp (wje2 G i)) \<Longrightarrow> cgrp (wjv G)"
    and wpl_at: "(c \<in> okcore G \<Longrightarrow> cgrp (wpl1 G c)) \<Longrightarrow> (c \<in> pacore G H \<Longrightarrow> cgrp (wpl2 G c)) \<Longrightarrow>
      cgrp (wpl G H c)"
    and wpl1_a: "wzc G \<Longrightarrow> cgrp (wpl1 G c)"
    and wpl1_b: "wyc G \<Longrightarrow> cgrp (wpl1 G c)"
    and wpl2_a: "dz \<Longrightarrow> cgrp (wpl2 G c)"
    and wsd_at: "(\<And>x. x \<in> okcore G \<Longrightarrow> cgrp (wje2 G x)) \<Longrightarrow> grp G \<Longrightarrow> cgrp (wsd G)"
    and wsd_z: "cgrp (wzg G) \<Longrightarrow> cgrp (wsd G)"
    and wmo_at: "(\<And>x. x \<in> big G \<Longrightarrow> cgrp (wmp G x)) \<Longrightarrow> cgrp (wmo G)"
    and wmp_at: "(\<And>y. y \<in> okcore G \<Longrightarrow> cgrp (wnq G x y)) \<Longrightarrow> cgrp (wmp G x)"
    and wjw3_at: "(\<And>i. wP i \<Longrightarrow> i \<in> okcore G \<Longrightarrow> cgrp (wje2 G i)) \<Longrightarrow> cgrp (wjw3 G)"
    and wmr_at: "(\<And>x. x \<in> okcore G \<Longrightarrow> cgrp (wms G x)) \<Longrightarrow> cgrp (wmr G)"
    and wms_at: "(\<And>y. y \<in> okcore G \<Longrightarrow> cgrp (wmt G x y)) \<Longrightarrow> cgrp (wms G x)"
    and wmt_a: "wR x y \<Longrightarrow> cgrp (wmt G x y)"
    and wkk_at: "(\<And>i. i \<in> okcore G \<Longrightarrow> cgrp (wke G i)) \<Longrightarrow> (\<And>j. j \<in> okcore G \<Longrightarrow> cgrp (wke G j)) \<Longrightarrow>
      cgrp (wkk G)"
    and wpm_at: "(c \<in> okcore G \<Longrightarrow> cgrp (wpm1 G c)) \<Longrightarrow> (c \<in> pacore G H \<Longrightarrow> cgrp (wpm2 G c)) \<Longrightarrow>
      cgrp (wpm G H c)"
    and wpm1_a: "wzc G \<Longrightarrow> cgrp (wpm1 G c)"
    and wpm1_b: "wyc G \<Longrightarrow> cgrp (wpm1 G c)"
    and wpm2_a: "wzc G \<Longrightarrow> cgrp (wpm2 G c)"
    and wpm2_b: "wyc G \<Longrightarrow> cgrp (wpm2 G c)"
    and wxj_p: "(\<And>x. x \<in> okcore G \<Longrightarrow> x \<in> big G) \<Longrightarrow> cgrp (wxj G)"
    and wxj_q: "(\<And>x. x \<in> okcore G \<Longrightarrow> x \<in> wsmall G) \<Longrightarrow> cgrp (wxj G)"

text \<open>One solution under two wrappers, only the outer one with a hypothesis that the selector
  Simpset changes.\<close>

axiomatization wmu :: "'a grp \<Rightarrow> 'a grp" and wmv :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wmw :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a grp"
  where wmu_at: "(\<And>x. x \<in> okcore G \<Longrightarrow> cgrp (wmv G x)) \<Longrightarrow> cgrp (wmu G)"
    and wmv_at: "(\<And>y. y \<in> big G \<Longrightarrow> cgrp (wmw G x y)) \<Longrightarrow> cgrp (wmv G x)"
    and wmw_a: "wR x y \<Longrightarrow> cgrp (wmw G x y)"

text \<open>A joined condition that the closing of the call closes only through a simp rule of the
  context on the condition as shown: a premise in its form would rewrite the condition first.\<close>

axiomatization wak :: "'a grp \<Rightarrow> 'a grp" and wf :: "'a set \<Rightarrow> nat" and wPf :: "nat \<Rightarrow> bool"
    and wQk :: "'a grp \<Rightarrow> bool" and wz :: nat
  where wak_a: "wPf (wf (okcore G)) \<Longrightarrow> cgrp (wak G)"
    and wak_b: "wQk G \<Longrightarrow> cgrp (wak G)"
    and wf_eq: "wf (mon.carrier (grp.mon G)) = wz"

declare wjv_at [concept_intro] and wpl_at [concept_intro] and wpl1_a [concept_intro]
  and wpl1_b [concept_intro] and wpl2_a [concept_intro] and wsd_at [concept_intro]
  and wsd_z [concept_intro] and wmo_at [concept_intro] and wmp_at [concept_intro]
  and wjw3_at [concept_intro] and wmr_at [concept_intro] and wms_at [concept_intro]
  and wmt_a [concept_intro] and wkk_at [concept_intro] and wpm_at [concept_intro]
  and wpm1_a [concept_intro] and wpm1_b [concept_intro] and wpm2_a [concept_intro]
  and wpm2_b [concept_intro] and wxj_p [concept_intro] and wxj_q [concept_intro]
  and wmu_at [concept_intro] and wmv_at [concept_intro] and wmw_a [concept_intro]
  and wak_a [concept_intro] and wak_b [concept_intro]

lemma
  fixes G :: "'a grp" and H :: "'a set" and c :: 'a
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val shown = "mon.carrier (grp.mon G)";
    val _ = S.expect
     [("R1 a variable that the rule leaves in a hypothesis, the premise in the words of the rule",
        "[]; proved: cgrp (wjv G)",
        C.left C.lookup (C.assuming ctxt ["\<And>i. i \<in> okcore G \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G"])
          "cgrp (wjv G)"),
      ("R2 two wrappers without parameters shown alike, the premise in the words of the first rule",
        "[c \<in> mon.carrier (grp.mon G) \<Longrightarrow> dz]; proved: (c \<in> mon.carrier (grp.mon G) \<Longrightarrow> dz) \<Longrightarrow> cgrp (wpl G H c)",
        C.left C.lookup (C.assuming ctxt ["cyclic H", "c \<in> okcore G \<Longrightarrow> wyc G \<or> wzc G"])
          "cgrp (wpl G H c)"),
      ("R3 an alternative beside solutions joined under a wrapper, no premise",
        "[(\<forall>x. x \<in> mon.carrier (grp.mon G) \<longrightarrow> x \<in> big G \<or> x \<in> wsmall G) \<or> wzc G]; proved: (\<forall>x. x \<in> mon.carrier (grp.mon G) \<longrightarrow> x \<in> big G \<or> x \<in> wsmall G) \<or> wzc G \<Longrightarrow> cgrp (wsd G)",
        C.left C.lookup ctxt "cgrp (wsd G)"),
      ("R3 the same, the premise in the words of the rule", "[]; proved: cgrp (wsd G)",
        C.left C.lookup (C.assuming ctxt ["\<And>x. x \<in> okcore G \<Longrightarrow> x \<in> big G \<or> x \<in> wsmall G"])
          "cgrp (wsd G)"),
      ("R3 the same, the premise as the hypothesis is shown", "[]; proved: cgrp (wsd G)",
        C.left C.lookup (C.assuming ctxt
          ["\<And>x. x \<in> " ^ shown ^ " \<Longrightarrow> x \<in> big G \<or> x \<in> wsmall G"]) "cgrp (wsd G)"),
      ("two solutions under two wrappers, only the inner one rewritten, the premise in the words of the rules",
        "[]; proved: cgrp (wmo G)",
        C.left C.lookup
          (C.assuming ctxt ["\<And>x y. x \<in> big G \<Longrightarrow> y \<in> okcore G \<Longrightarrow> wfoo y \<or> wR x y"]) "cgrp (wmo G)"),
      ("two hypotheses, one rewritten, the premise in the words of the rule", "[]; proved: cgrp (wjw3 G)",
        C.left C.lookup (C.assuming ctxt
          ["\<And>i. wP i \<Longrightarrow> i \<in> okcore G \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G"]) "cgrp (wjw3 G)"),
      ("one solution under two wrappers, the premise in the words of the rules", "[]; proved: cgrp (wmr G)",
        C.left C.lookup (C.assuming ctxt ["\<And>x y. x \<in> okcore G \<Longrightarrow> y \<in> okcore G \<Longrightarrow> wR x y"])
          "cgrp (wmr G)"),
      ("one solution under two wrappers, the premise as the hypotheses are shown", "[]; proved: cgrp (wmr G)",
        C.left C.lookup (C.assuming ctxt
          ["\<And>x y. x \<in> " ^ shown ^ " \<Longrightarrow> y \<in> " ^ shown ^ " \<Longrightarrow> wR x y"]) "cgrp (wmr G)"),
      ("one condition under two openings, the premise as the hypothesis is shown", "[]; proved: cgrp (wkk G)",
        C.left C.lookup (C.assuming ctxt ["\<And>i. i \<in> " ^ shown ^ " \<Longrightarrow> i \<in> big G"])
          "cgrp (wkk G)"),
      ("one condition under two openings, the premise in the words of the rule", "[]; proved: cgrp (wkk G)",
        C.left C.lookup (C.assuming ctxt ["\<And>i. i \<in> okcore G \<Longrightarrow> i \<in> big G"]) "cgrp (wkk G)"),
      ("(a1) two solutions under two wrappers, the premise mixes the writings",
        "[]; proved: cgrp (wno G)",
        C.left C.lookup (C.assuming ctxt
          ["\<And>x y. x \<in> okcore G \<Longrightarrow> y \<in> " ^ shown ^ " \<Longrightarrow> wfoo y \<or> wR x y"])
          "cgrp (wno G)"),
      ("(a2) one condition for two premises shown alike, the premise in the words of the first",
        "[]; proved: cgrp (wpm G H c)",
        C.left C.lookup (C.assuming ctxt ["cyclic H", "c \<in> okcore G \<Longrightarrow> wyc G \<or> wzc G"])
          "cgrp (wpm G H c)"),
      ("(a2) the same, the premise in the words of the second",
        "[]; proved: cgrp (wpm G H c)",
        C.left C.lookup (C.assuming ctxt ["cyclic H", "c \<in> pacore G H \<Longrightarrow> wyc G \<or> wzc G"])
          "cgrp (wpm G H c)"),
      ("(a3) joined conditions with their own premises, the premise in the words of the rules",
        "[]; proved: cgrp (wxj G)",
        C.left C.lookup (C.assuming ctxt
          ["(\<forall>x. x \<in> okcore G \<longrightarrow> x \<in> big G) \<or> (\<forall>x. x \<in> okcore G \<longrightarrow> x \<in> wsmall G)"])
          "cgrp (wxj G)"),
      ("(a3) the same, the premise as the conditions are shown", "[]; proved: cgrp (wxj G)",
        C.left C.lookup
          (C.assuming ctxt
          ["(\<forall>x. x \<in> " ^ shown ^ " \<longrightarrow> x \<in> big G) \<or> (\<forall>x. x \<in> " ^ shown ^ " \<longrightarrow> x \<in> wsmall G)"]) "cgrp (wxj G)"),
      ("the method, two solutions, the premise in the words of the rule", "0",
        C.left_by_method ctxt
          "(\<And>i. i \<in> okcore G \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G) \<Longrightarrow> cgrp (wjw2 G)"),
      ("the method, two solutions, the premise as shown", "0",
        C.left_by_method ctxt
          ("(\<And>i. i \<in> " ^ shown ^ " \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G) \<Longrightarrow> cgrp (wjw2 G)")),
      ("the method, one solution, the premise in the words of the rule", "0",
        C.left_by_method ctxt "(\<And>i. i \<in> okcore G \<Longrightarrow> i \<in> big G) \<Longrightarrow> cgrp (wkw G)"),
      ("the method, one solution, the premise as shown", "0",
        C.left_by_method ctxt ("(\<And>i. i \<in> " ^ shown ^ " \<Longrightarrow> i \<in> big G) \<Longrightarrow> cgrp (wkw G)")),
      (*the end runs the condition as shown: the hypotheses of both wrappers, as shown, were
        not in force where it was read*)
      ("one solution under two wrappers, only the outer one rewritten, the premise as shown",
        "[]; proved: cgrp (wmu G)",
        C.left C.lookup
          (C.assuming ctxt ["\<And>x y. x \<in> " ^ shown ^ " \<Longrightarrow> y \<in> big G \<Longrightarrow> wR x y"])
          "cgrp (wmu G)"),
      (*the closing that rewrites*)
      ("R3, the premise in the words of the rule, rewriting and lookup", "[]; proved: cgrp (wsd G)",
        C.left C.full (C.assuming ctxt ["\<And>x. x \<in> okcore G \<Longrightarrow> x \<in> big G \<or> x \<in> wsmall G"])
          "cgrp (wsd G)"),
      ("two solutions under a wrapper, the premise in the words of the rule, rewriting and lookup",
        "[]; proved: cgrp (wjw2 G)",
        C.left C.full (C.assuming ctxt ["\<And>i. i \<in> okcore G \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G"])
          "cgrp (wjw2 G)"),
      (*the end never closes less than the committed code: its first run is that code's*)
      ("a joined condition closed by a simp rule of the context, beside a premise with a form",
        "[]; proved: cgrp (wak G)",
        C.left C.simp
          (C.assuming (Simplifier.add_simp @{thm wf_eq} ctxt) ["okcore G = T", "wQk G \<or> wPf wz"])
          "cgrp (wak G)")];
  \<close>
  show ?thesis ..
qed

end
