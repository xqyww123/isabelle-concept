theory Search_Tied_Test
  imports Closing_Test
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

section \<open>Alternatives that another one makes redundant\<close>

text \<open>A variable that a rule leaves is the user's to choose, one term in all that is left
  (8.1 of CONCEPT_DESIGN_B_REASONING.md).  An alternative is redundant beside another one of
  the same disjunction where one choice of terms for the variables of that one makes each of its
  conditions one of the first.  It is dropped once the search has closed what it can.

  A goal is written here as what it leaves: z_or has a rule for each argument, z_and a rule with
  both as premises, z_ex and z_ex2 a rule that leaves a variable, z_all a rule with a wrapper; the
  others leave their condition.\<close>

axiomatization z_or :: "nat grp \<Rightarrow> nat grp \<Rightarrow> nat grp" and z_and :: "nat grp \<Rightarrow> nat grp \<Rightarrow> nat grp"
    and z_ex :: "('b \<Rightarrow> nat grp) \<Rightarrow> nat grp" and z_ex2 :: "('b \<Rightarrow> nat grp) \<Rightarrow> nat grp"
    and z_all :: "('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> nat grp) \<Rightarrow> nat grp"
    and z_p :: "nat \<Rightarrow> nat \<Rightarrow> nat grp" and zP :: "nat \<Rightarrow> nat \<Rightarrow> bool"
    and z_r :: "nat \<Rightarrow> nat \<Rightarrow> nat grp" and zR :: "nat \<Rightarrow> nat \<Rightarrow> bool"
    and z_q :: "nat \<Rightarrow> nat grp" and zQ :: "nat \<Rightarrow> bool"
    and z_f :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat grp" and zF :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool"
  where z_or1: "grp A \<Longrightarrow> grp (z_or A B)" and z_or2: "grp B \<Longrightarrow> grp (z_or A B)"
    and z_andI: "grp A \<Longrightarrow> grp B \<Longrightarrow> grp (z_and A B)"
    and z_exI: "grp (F x) \<Longrightarrow> grp (z_ex F)" and z_ex2I: "grp (F y) \<Longrightarrow> grp (z_ex2 F)"
    and z_allI: "(\<And>x. H x \<Longrightarrow> grp (F x)) \<Longrightarrow> grp (z_all H F)"
    and z_pI: "zP n m \<Longrightarrow> grp (z_p n m)" and z_rI: "zR n m \<Longrightarrow> grp (z_r n m)"
    and z_qI: "zQ n \<Longrightarrow> grp (z_q n)" and z_fI: "zF n f \<Longrightarrow> grp (z_f n f)"
declare z_or1 [concept_intro!] and z_or2 [concept_intro!] and z_andI [concept_intro!]
  and z_exI [concept_intro!] and z_ex2I [concept_intro!] and z_allI [concept_intro!]
  and z_pI [concept_intro!] and z_rI [concept_intro!] and z_qI [concept_intro!]
  and z_fI [concept_intro!]

text \<open>Type variables that a rule leaves, in a condition and in the type of a parameter.\<close>

axiomatization z_t1 :: "nat grp" and z_t2 :: "nat grp" and z_u1 :: "nat grp" and z_u2 :: "nat grp"
    and zT :: "'c \<Rightarrow> bool"
  where z_t1I: "zT (u::'c) \<Longrightarrow> grp z_t1" and z_t2I: "zT (v::'c) \<Longrightarrow> grp z_t2"
    and z_u1I: "(\<And>u::'c. zT u \<Longrightarrow> grp (z_q 0)) \<Longrightarrow> grp z_u1"
    and z_u2I: "(\<And>u::'c. zT u \<Longrightarrow> grp (z_q 0)) \<Longrightarrow> grp z_u2"
declare z_t1I [concept_intro!] and z_t2I [concept_intro!] and z_u1I [concept_intro!]
  and z_u2I [concept_intro!]

ML \<open>
structure Z =
struct
  fun after_method ctxt s =
    the (Seq.pull
      (Concept_Fact.concept_fact_tac
        {instantiate = false, conditions = true, max_distance = NONE, warn_goal_limit = false}
        ctxt 1 (Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt s))))) |> #1;
  (*the subgoals that the method leaves, so with the theorem that proves the goal from them*)
  fun left ctxt s = commas (map (S.show ctxt) (Thm.prems_of (after_method ctxt s)));
  (*whether the user proves these by tac*)
  fun proved_by ctxt s tac =
    if exists Thm.no_prems (Seq.list_of (tac (after_method ctxt s))) then "proved" else "open";
  (*what is left on the goal, and that the user proves it by the facts*)
  fun check ctxt name goal expected facts =
    [(name, expected, left ctxt goal),
     (name ^ ", proved", "proved",
       proved_by ctxt goal
         (ALLGOALS (fn i => resolve_tac ctxt facts i THEN TRY (assume_tac ctxt i))))];
end;
\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val left = Z.left ctxt;
  val left_within = fn n => Z.left (Config.put Concept_Search.max_solution_number n ctxt);
  val _ = S.expect
   [("the two differ in the name of the variable alone: the first stays", "zP 0 ?x",
      left "grp (z_or (z_ex (z_p 0)) (z_ex2 (z_p 0)))"),
    ("the condition at one term asks for more", "zP 0 ?x",
      left "grp (z_or (z_ex (z_p 0)) (z_p 0 5))"),
    ("the same in the other order", "zP 0 ?x", left "grp (z_or (z_p 0 5) (z_ex (z_p 0)))"),
    ("a third alternative", "zP 0 ?x \<or> zQ 0",
      left "grp (z_or (z_ex (z_p 0)) (z_or (z_ex2 (z_p 0)) (z_q 0)))"),
    (*the search counts the two and stops at them*)
    ("the redundant one counts for the limit on solutions", "zP 0 ?x",
      left_within 2
        "grp (z_or (z_or (z_ex (z_p 0)) (z_ex2 (z_p 0))) (z_ex (\<lambda>_::nat. z_ex (\<lambda>_::nat. z_q 0))))"),
    ("one condition more", "zP 0 ?x",
      left "grp (z_or (z_ex (z_p 0)) (z_ex2 (\<lambda>y. z_and (z_p 0 y) (z_q 0))))"),
    ("the same in the other order", "zP 0 ?y",
      left "grp (z_or (z_ex (\<lambda>y. z_and (z_p 0 y) (z_q 0))) (z_ex2 (z_p 0)))"),
    (*condition by condition, the first would make the second redundant*)
    ("a variable in two conditions, then two variables, which ask for less", "zP 0 ?x, zR 0 ?y",
      left ("grp (z_or (z_ex (\<lambda>y. z_and (z_p 0 y) (z_r 0 y)))" ^
        " (z_and (z_ex (z_p 0)) (z_ex2 (z_r 0))))")),
    ("the same in the other order", "zP 0 ?x, zR 0 ?y",
      left ("grp (z_or (z_and (z_ex (z_p 0)) (z_ex2 (z_r 0)))" ^
        " (z_ex (\<lambda>y. z_and (z_p 0 y) (z_r 0 y))))")),
    ("beside an alternative that has alternatives itself", "zQ 0 \<or> zP 0 ?x",
      left "grp (z_or (z_or (z_q 0) (z_ex (z_p 0))) (z_ex2 (z_p 0)))"),
    ("the same in the other order", "zP 0 ?y \<or> zQ 0",
      left "grp (z_or (z_ex2 (z_p 0)) (z_or (z_q 0) (z_ex (z_p 0))))"),
    ("a function variable", "zF (?x 0) ?x",
      left "grp (z_or (z_ex (\<lambda>f. z_f (f 0) f)) (z_ex2 (\<lambda>f. z_f (f 0) f)))"),
    ("the variable in the hypothesis of a wrapper", "\<And>x. zP x ?x \<Longrightarrow> zQ x",
      left "grp (z_or (z_ex (\<lambda>y. z_all (\<lambda>x. zP x y) z_q)) (z_ex2 (\<lambda>y. z_all (\<lambda>x. zP x y) z_q)))"),
    ("a parameter of the subgoal is a term as any other", "\<And>n. zP 0 (?x n)",
      left "\<And>n. grp (z_or (z_ex (z_p 0)) (z_p 0 n))"),
    (*conditions that are asked for together, or under a wrapper and outside it, stay*)
    ("both in one solution", "zP 0 ?x, zP 0 ?y", left "grp (z_and (z_ex (z_p 0)) (z_ex2 (z_p 0)))"),
    ("beside a disjunction with a copy", "zP 0 ?x, zQ 0 \<or> zP 0 ?y",
      left "grp (z_and (z_ex (z_p 0)) (z_or (z_ex2 (z_p 0)) (z_q 0)))"),
    ("under a wrapper and outside it", "zQ ?xa \<or> (\<forall>x. zP x ?x \<longrightarrow> zQ ?y)",
      left ("grp (z_or (z_ex (\<lambda>y. z_ex2 (\<lambda>z. z_all (\<lambda>x. zP x y) (\<lambda>x. z_q z))))" ^
        " (z_ex z_q))")),
    (*a disjunction inside an alternative is matched as one formula*)
    ("alternatives inside in another order",
      "zR 0 ?x \<and> (zQ ?x \<or> zP 0 ?x) \<or> zR 0 ?y \<and> (zP 0 ?y \<or> zQ ?y)",
      left ("grp (z_or (z_ex (\<lambda>y. z_and (z_r 0 y) (z_or (z_q y) (z_p 0 y))))" ^
        " (z_ex2 (\<lambda>y. z_and (z_r 0 y) (z_or (z_p 0 y) (z_q y)))))"))];
\<close>

text \<open>A variable that stands around the disjunction as well stands for itself.\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val left = Z.left ctxt;
  val _ = S.expect
   [("in a condition beside it", "zP 0 ?x \<or> zP 0 5, zQ ?x",
      left "grp (z_ex (\<lambda>y. z_and (z_or (z_p 0 y) (z_p 0 5)) (z_q y)))"),
    ("in a condition beside it, applied to a bound variable",
      "zF 1 ?x, zF 0 (\<lambda>z. Suc (?x z)) \<or> zF 0 (\<lambda>z. Suc (Suc z))",
      left ("grp (z_ex (\<lambda>F. z_and (z_f 1 F)" ^
        " (z_or (z_f 0 (\<lambda>z. Suc (F z))) (z_f 0 (\<lambda>z. Suc (Suc z))))))")),
    ("in the goal",
      "[zP 0 ?a \<or> zP 0 5]; proved: zP 0 ?a \<or> zP 0 5 \<Longrightarrow> grp (z_or (z_p 0 ?a) (z_p 0 5))",
      C.left C.none ctxt "grp (z_or (z_p 0 ?a) (z_p 0 5))"),
    (*in another alternative it may take the term with this one*)
    ("in a third alternative alone", "zQ ?x \<or> zP 0 ?x",
      left "grp (z_ex (\<lambda>y. z_or (z_q y) (z_or (z_p 0 y) (z_p 0 5))))")];
\<close>

text \<open>A type variable always stands for itself.  A term can be chosen by cases, a type cannot: from
  zT5, zT ?u follows at no one type.\<close>

axiomatization z_t3 :: "nat grp" where z_t3I: "zT (5::nat) \<Longrightarrow> grp z_t3"
    and zT5: "zT True \<or> zT (5::nat)"
declare z_t3I [concept_intro!]

axiomatization z_t :: "'c \<Rightarrow> nat grp" and z_t4 :: "nat grp"
  where z_tI: "zT u \<Longrightarrow> grp (z_t u)"
    and z_t4I: "grp (z_or (z_ex (z_t :: 'c \<Rightarrow> _)) (z_ex2 (z_t :: 'c \<Rightarrow> _))) \<Longrightarrow> grp z_t4"
declare z_tI [concept_intro!] and z_t4I [concept_intro!]

ML_val \<open>
  val ctxt = \<^context>;
  val left = Z.left ctxt;
  val _ = S.expect
   ([("a type variable in a condition", "zT ?u \<or> zT ?v", left "grp (z_or z_t1 z_t2)"),
     ("a type variable in the type of a parameter",
       "(\<forall>u. zT u \<longrightarrow> zQ 0) \<or> (\<forall>u. zT u \<longrightarrow> zQ 0)", left "grp (z_or z_u1 z_u2)"),
     ("two copies at one type variable", "zT ?x", left "grp z_t4")] @
    Z.check ctxt "a type variable beside a type" "grp (z_or z_t1 z_t3)" "zT ?u \<or> zT 5"
      @{thms zT5});
\<close>

text \<open>Under a wrapper with a parameter an alternative is chosen for each value of the parameter,
  but a variable is one term for all of them.  Each alternative that stays here is needed: the
  user proves what is left from the fact given with it, and could not without that alternative.\<close>

axiomatization where zN1: "zP n 0 \<Longrightarrow> zR n 7 \<or> zR n 8" and zN2: "zQ 5"
  and zN3: "zP n 0 \<Longrightarrow> zR n 0 \<or> zR n 1" and zN4: "zP n 0 \<Longrightarrow> zR n 2" and zN5: "zP n 0 \<Longrightarrow> zR 0 n"

lemma zN6: "zP n 0 \<Longrightarrow> zR 0 0 \<or> zQ 5 \<and> zR n 2 \<or> zQ 0 \<and> zR n 2" using zN2 zN4 by blast
lemma zN7: "zP n 0 \<Longrightarrow> zR n 0 \<or> zQ 5 \<and> zR n 1 \<or> zQ 0 \<and> zR n 1" using zN2 zN3 by blast
lemma zN8: "zP n 0 \<Longrightarrow> zR n 0 \<or> zR n 1 \<and> (zQ 0 \<or> zQ 5)" using zN2 zN3 by blast

ML_val \<open>
  val ctxt = \<^context>;
  val left = Z.left ctxt and check = Z.check ctxt;
  fun under F = "grp (z_ex (\<lambda>y. z_all (\<lambda>x. zP x 0) (\<lambda>x. " ^ F ^ ")))";
  val _ = S.expect
   ([("no alternative speaks of the parameter", "\<And>x. zP x 0 \<Longrightarrow> zQ ?x",
      left "grp (z_all (\<lambda>x. zP x 0) (\<lambda>x. z_or (z_ex z_q) (z_ex2 z_q)))"),
     ("no alternative speaks of it, a third one has the variable", "\<And>x. zP x 0 \<Longrightarrow> zQ ?x \<or> zR 0 ?x",
      left (under "z_or (z_q y) (z_or (z_q 5) (z_r 0 y))")),
     (*the walk that makes the theorem reads the disjunction at the other wrapper*)
     ("the same disjunction at two wrappers", "\<And>x. zP x 0 \<Longrightarrow> zR 0 0 \<or> zQ ?x",
      left ("grp (z_ex (\<lambda>y. z_and" ^
        " (z_all (\<lambda>x. zP x 0) (\<lambda>x. z_or (z_q 1) (z_or (z_r 0 0) (z_q y))))" ^
        " (z_all (\<lambda>x. zP x 0) (\<lambda>x. z_or (z_or (z_q 1) (z_r 0 0)) (z_q y)))))"))] @
    check "no term speaks of the parameter"
      "grp (z_all (\<lambda>x. zP x 0) (\<lambda>x. z_or (z_ex (z_r 0)) (z_r 0 x)))"
      "\<And>x. zP x 0 \<Longrightarrow> zR 0 x \<or> zR 0 ?x" [@{thm disjI1} OF @{thms zN5}] @
    check "two copies that speak of the parameter"
      "grp (z_all (\<lambda>x. zP x 0) (\<lambda>x. z_or (z_ex (z_r x)) (z_ex2 (z_r x))))"
      "\<And>x. zP x 0 \<Longrightarrow> zR x ?x \<or> zR x ?y" @{thms zN1} @
    check "the variable in the hypothesis and in another condition under the wrapper"
      "grp (z_ex (\<lambda>y. z_all (\<lambda>x. zP x y) (\<lambda>x. z_and (z_r x 2) (z_or (z_q y) (z_q 5)))))"
      "\<And>x. zP x ?x \<Longrightarrow> zR x 2, \<And>x. zP x ?x \<Longrightarrow> zQ ?x \<or> zQ 5"
      [@{thm zN4}, @{thm disjI2} OF @{thms zN2}] @
    check "the variable in the hypothesis, an alternative that speaks of the parameter"
      ("grp (z_ex (\<lambda>y. z_all (\<lambda>x. zP x y) (\<lambda>x." ^
        " z_or (z_and (z_q y) (z_r x 2)) (z_or (z_and (z_q 5) (z_r x 2)) (z_r 0 0)))))")
      "\<And>x. zP x ?x \<Longrightarrow> zR 0 0 \<or> zQ 5 \<and> zR x 2 \<or> zQ ?x \<and> zR x 2" @{thms zN6} @
    check "the variable in a third alternative, an alternative that speaks of the parameter"
      (under "z_or (z_and (z_q y) (z_r x 1)) (z_or (z_and (z_q 5) (z_r x 1)) (z_r x y))")
      "\<And>x. zP x 0 \<Longrightarrow> zR x ?x \<or> zQ 5 \<and> zR x 1 \<or> zQ ?x \<and> zR x 1" @{thms zN7} @
    check "inside an alternative, the variable in another one"
      (under "z_or (z_and (z_r x 1) (z_or (z_q y) (z_q 5))) (z_r x y)")
      "\<And>x. zP x 0 \<Longrightarrow> zR x ?x \<or> zR x 1 \<and> (zQ ?x \<or> zQ 5)" @{thms zN8});
\<close>

text \<open>What the search closes at its end, it closes with every alternative: a condition at one term
  may hold there where that with the variable stays open.\<close>

lemma
  fixes G :: "nat grp"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val goal =
      "grp (z_or (z_ex (\<lambda>n. z_all (\<lambda>x. x \<in> okcore G) (\<lambda>x. z_p x n)))" ^
      " (z_all (\<lambda>x. x \<in> okcore G) (\<lambda>x. z_p x 5)))";
    val at_5 = "\<And>x. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> zP x 5";
    fun left prems =
      #1 (the (first_field "; proved" (C.left C.lookup (C.assuming ctxt prems) goal)));
    val _ = S.expect
     [("a disjunction in hand", "", Z.left ctxt
        "zQ 0 \<or> zP 0 5 \<Longrightarrow> grp (z_or (z_ex (z_p 0)) (z_or (z_q 0) (z_p 0 5)))"),
      ("the condition as it is shown under its wrapper", "[]", left [at_5]),
      ("the same without the premise", "[\<And>x. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> zP x ?x]", left [])];
  \<close>
  show ?thesis ..
qed

text \<open>Conditions of one shape do not multiply the tries: each has a variable of its own, or it is
  matched after the one that fewer conditions can be.  Matched in the order in which they
  stand, 7 of them take a minute.\<close>

ML_val \<open>
  val ctxt = \<^context>;
  (*n conditions zQ, each with a variable of its own, and one more, last, for these variables*)
  fun of_shape n last =
    let val xs = map (fn i => "a" ^ string_of_int i) (1 upto n) in
      implode (map (fn x => "z_ex (\<lambda>" ^ x ^ ". z_and (z_q " ^ x ^ ") (") xs) ^ last ^
      implode (replicate n "))")
    end;
  (*how many conditions zQ are left of two alternatives*)
  fun left_of n (last1, last2) =
    Timeout.apply (seconds 60.0) (Z.left ctxt)
      ("grp (z_or (" ^ of_shape n last1 ^ ") (" ^ of_shape n last2 ^ "))")
    |> raw_explode |> filter (fn c => c = "Q") |> length;
  val _ = [7, 14] |> List.app (fn n =>
    let val last = "a" ^ string_of_int n in
     (\<^assert> (left_of n ("z_p 0 0", "z_p 0 0") = n);
      \<^assert> (left_of n ("z_p 0 0", "z_p 0 1") = 2 * n);
      \<^assert> (left_of n ("z_p 0 a1", "z_p 0 5") = 2 * n);
      \<^assert> (left_of n ("z_p 0 " ^ last, "z_p 0 5") = 2 * n);
      \<^assert> (left_of n ("z_and (z_p 0 a1) (z_r 0 a1)", "z_and (z_p 0 a1) (z_r 0 " ^ last ^ ")") = n))
    end);
\<close>

end
