theory Goal_Origins_Test
  imports Goal_Instantiation_Test
begin

text \<open>The unsafe solver concept_fact of simp at a concept fact with a schematic variable, by where
  the variable comes from (8.2 of CONCEPT_DESIGN_B_REASONING.md): (a) from the rewrite rule whose
  condition it is, (b) from the term that simp rewrites, (c) from the goal that simp is called on.
  With a variable of (a), also beside one of (b), the goal is not searched as it stands: the goals
  told are 0, but for a goal at the values of a fact with a premise.  Else, and at the method, the
  goal is searched as it stands before a fact instantiates it.

  gi_kt_grp proves grp (gi_kt G) for every G without a premise, og_ov_grp proves grp (og_ov G)
  for every G through its premise.\<close>

axiomatization og_ov :: "'a grp \<Rightarrow> 'a grp"
    and og_cl :: "'a \<Rightarrow> 'a grp"
    and og_f :: "'a grp \<Rightarrow> nat"
    and og_c :: nat
    and og_d :: nat
    and og_p :: "'a \<Rightarrow> bool"
    and og_q :: "'a set \<Rightarrow> bool"
  where og_ov_grp [concept_intro]: "grp (gi_kt G) \<Longrightarrow> grp (og_ov G)"
    and og_cl_grp [concept_intro]: "og_p x \<Longrightarrow> grp (og_cl x)"
    and og_a: "grp (gi_kt (G :: 'a grp)) \<Longrightarrow> og_p (x :: 'a)"
    and og_a_parent: "mon (grp.mon (gi_kt (G :: 'a grp))) \<Longrightarrow> og_p (x :: 'a)"
    and og_a_later: "grp (gi_kt G) \<Longrightarrow> gi_sb I (gi_kt G) \<Longrightarrow> og_q I"
    and og_a_ov: "grp (og_ov (G :: 'a grp)) \<Longrightarrow> og_p (x :: 'a)"
    and og_a_ov_later: "grp (og_ov G) \<Longrightarrow> gi_sb I (og_ov G) \<Longrightarrow> og_q I"
    and og_a_fact: "grp G \<Longrightarrow> gi_sb I G \<Longrightarrow> og_q I"
    and og_b: "grp (gi_kt G) \<Longrightarrow> og_f (gi_kt G) = og_c"
    and og_b_ov: "grp (og_ov G) \<Longrightarrow> og_f (og_ov G) = og_c"
    and og_ab: "grp (gi_two G K) \<Longrightarrow> og_f G = og_c"
    and og_two_grp [concept_intro]: "grp (gi_two G K)"
    and og_eq: "grp (og_ov (G :: 'a grp)) \<Longrightarrow> og_c \<equiv> og_d"

axiomatization og_two :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
  where og_two_ov_grp [concept_intro]: "grp (gi_kt G) \<Longrightarrow> grp (og_two G K)"
    and og_ab_ov: "grp (og_two G K) \<Longrightarrow> og_f G = og_c"

text \<open>A registered relation with a structure among its parameters, and three rules of it: the
  variable of the condition is the rule's own, or the parameter, or there are both.\<close>

axiomatization og_r :: "nat grp \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" and og_s :: "nat \<Rightarrow> nat"
  where og_r_equivp: "equivp (og_r G)"
    and og_s_cong: "og_r G x y \<Longrightarrow> og_r G (og_s x) (og_s y)"
    and og_r_own: "grp (og_ov (K :: nat grp)) \<Longrightarrow> og_r G og_c og_d"
    and og_r_parameter: "grp (og_ov G) \<Longrightarrow> og_r G og_c og_d"

axiomatization where og_r_both: "grp (og_two G K) \<Longrightarrow> og_r G og_c og_d"

declare og_r_equivp [simplifier_relation "og_r G"] og_s_cong [cong "og_r G"]

ML \<open>
structure GO =
struct

val wrong = Unsynchronized.ref ([]: string list);

(*what the case gives, with the goals that searches tell in it*)
fun check label expected ctxt f =
  let
    val goals = Unsynchronized.ref 0;
    val text = f (Concept_Search.count_goals_for_tests goals ctxt);
    val found = text ^ "; goals " ^ string_of_int (! goals);
  in
    if found = expected then ()
    else Unsynchronized.change wrong (cons (label ^ ": " ^ found ^ ", not: " ^ expected))
  end;

(*simp with the rules on the goal s, the facts of the context inserted*)
fun by_simp rules s ctxt =
  let val ctxt' = Simplifier.add_simps rules ctxt in
    GI.first_state ctxt'
      (Method.insert_tac ctxt' (Assumption.all_prems_of ctxt') 1 THEN asm_full_simp_tac ctxt' 1) s
  end;

(*the same on a goal that no fact is inserted into: only the solver concept_fact finds them*)
fun by_solver rules s ctxt =
  let val ctxt' = Simplifier.add_simps rules ctxt
  in GI.first_state ctxt' (asm_full_simp_tac ctxt' 1) s end;

(*simp on the first premise of a theorem, which is no goal state*)
fun premise_of th ctxt =
  (case Seq.pull (asm_full_simp_tac ctxt 1 th) of
    SOME (th', _) => if Thm.no_prems th' then "proved" else "open"
  | NONE => "failed");

end
\<close>

ML \<open>
let
  val st = GI.stating;
  val ctxt = \<^context>;
  val check = GO.check;
in
  (*(a): an entry of the table without premises gives the condition as it stands*)
  check "the condition alone" "og_p x; goals 0" ctxt (GO.by_simp [@{thm og_a}] "og_p x");
  check "along a parent edge" "og_p x; goals 0" ctxt (GO.by_simp [@{thm og_a_parent}] "og_p x");
  check "a later condition gives the value" "og_q I; goals 0" (st ["gi_sb I (gi_kt G1)"] ctxt)
    (GO.by_simp [@{thm og_a_later}] "og_q I");
  check "beside a fact on another structure" "og_q I; goals 0"
    (st ["grp (gi_kt G2)", "gi_sb I (gi_kt G1)"] ctxt)
    (GO.by_simp [@{thm og_a_later}] "og_q I");
  (*a condition that holds for every value through a premise only is not proved*)
  check "through a premise" "og_p x [og_p x]; goals 0" ctxt
    (GO.by_simp [@{thm og_a_ov}] "og_p x");
  check "through a premise, a later condition" "og_q I [gi_sb I (og_ov G1) \<Longrightarrow> og_q I]; goals 0"
    (st ["gi_sb I (og_ov G1)"] ctxt) (GO.by_simp [@{thm og_a_ov_later}] "og_q I");
  (*a fact instantiates it; the first one does not fit the later condition*)
  check "from a fact" "og_q I; goals 0" (st ["gi_sb I H1", "grp H1", "grp H2"] ctxt)
    (GO.by_simp [@{thm og_a_fact}] "og_q I");
  (*so does the conclusion of a fact with a premise; the goal at the value is searched*)
  check "from a fact with a premise" "gi_sb I H1 \<Longrightarrow> og_q I; goals 1"
    (st ["og_p x \<Longrightarrow> grp (H1 :: 'a grp)", "og_p x"] ctxt)
    (GO.by_solver [@{thm og_a_fact}] "gi_sb I (H1 :: 'a grp) \<Longrightarrow> og_q I");
  check "from a fact with a premise, for every value" "gi_sb I (og_ov G1) \<Longrightarrow> og_q I; goals 1"
    (st ["\<And>K :: 'a grp. og_p x \<Longrightarrow> grp (og_ov K)", "og_p x"] ctxt)
    (GO.by_solver [@{thm og_a_ov_later}] "gi_sb I (og_ov (G1 :: 'a grp)) \<Longrightarrow> og_q I");
  (*the condition of a rule of a relation*)
  check "of a relation, through a premise"
    "og_r H (og_s og_c) (og_s og_d) [og_r H (og_s og_c) (og_s og_d)]; goals 0" ctxt
    (GO.by_solver [@{thm og_r_own}] "og_r H (og_s og_c) (og_s og_d)");
  (*beside a variable of the term, which stays where an entry gives the condition as it stands*)
  check "beside one of the term" "og_f ?G = og_c; goals 0"
    (st ["grp (gi_two H1 H2)"] ctxt) (GO.by_solver [@{thm og_ab}] "og_f (?G :: 'a grp) = og_c");
  check "beside one of the term, through a premise" "og_f ?G = og_c [og_f ?G = og_c]; goals 0" ctxt
    (GO.by_solver [@{thm og_ab_ov}] "og_f (?G :: 'a grp) = og_c");
  check "beside one of the term, from a fact with a premise" "og_f ?G = og_c; goals 1"
    (st ["\<And>K :: 'a grp. og_p x \<Longrightarrow> grp (og_two K H2)", "og_p x"] ctxt)
    (GO.by_solver [@{thm og_ab_ov}] "og_f (?G :: 'a grp) = og_c");
  (*a fact that gives the variable of the term a value is passed over, also before the search at
    the value: simp would drop the rule and take no later fact*)
  check "a value for the one of the term" "og_f ?G = og_c [og_f ?G = og_c]; goals 0"
    (st ["og_p x \<Longrightarrow> grp (og_two (H1 :: 'a grp) H2)", "og_p x"] ctxt)
    (GO.by_solver [@{thm og_ab_ov}] "og_f (?G :: 'a grp) = og_c");
  check "a value for the one of the term, a later fact" "og_f ?G = og_c; goals 0"
    (st ["\<And>K :: 'a grp. grp (og_two K H2)", "grp (og_two (H1 :: 'a grp) H2)"] ctxt)
    (GO.by_solver [@{thm og_ab_ov}] "og_f (?G :: 'a grp) = og_c");
  check "a value for the one of the term, a later fact with a premise" "og_f ?G = og_c; goals 1"
    (st ["\<And>K :: 'a grp. og_p x \<Longrightarrow> grp (og_two K H2)",
        "og_p x \<Longrightarrow> grp (og_two (H1 :: 'a grp) H2)", "og_p x"] ctxt)
    (GO.by_solver [@{thm og_ab_ov}] "og_f (?G :: 'a grp) = og_c");
  check "a value for the parameter of a relation, a later fact"
    "og_r ?H (og_s og_c) (og_s og_d); goals 0"
    (st ["\<And>K :: nat grp. grp (og_two K H2)", "grp (og_two (H1 :: nat grp) H2)"] ctxt)
    (GO.by_solver [@{thm og_r_both}] "og_r ?H (og_s og_c) (og_s og_d)");
  (*in a closing: the one goal is that of the method*)
  check "in a closing" "grp (og_cl x); goals 1" (Simplifier.add_simp @{thm og_a} ctxt)
    (fn c => GI.first_state c (GI.method true c 1) "grp (og_cl x)");
  check "in a closing, through a premise" "grp (og_cl x) [og_p x]; goals 1"
    (Simplifier.add_simp @{thm og_a_ov} ctxt)
    (fn c => GI.first_state c (GI.method true c 1) "grp (og_cl x)");

  (*(b): searched as it stands, and the variable of the term stays*)
  check "of the term" "og_f (gi_kt ?G) = og_c; goals 1" (st ["grp (gi_kt H1)"] ctxt)
    (GO.by_solver [@{thm og_b}] "og_f (gi_kt (?G :: 'a grp)) = og_c");
  check "of the term, through a premise" "og_f (og_ov ?G) = og_c; goals 1" ctxt
    (GO.by_solver [@{thm og_b_ov}] "og_f (og_ov (?G :: 'a grp)) = og_c");
  check "of the parameter of a relation" "og_r ?H (og_s og_c) (og_s og_d); goals 1" ctxt
    (GO.by_solver [@{thm og_r_parameter}] "og_r ?H (og_s og_c) (og_s og_d)");

  (*(c)*)
  check "of the goal" "grp (gi_kt ?G); goals 1" (st ["grp (gi_kt H1)"] ctxt)
    (GO.by_solver [] "grp (gi_kt (?G :: 'a grp))");
  check "of the goal, through a premise" "grp (og_ov ?G); goals 1" ctxt
    (GO.by_solver [] "grp (og_ov (?G :: 'a grp))");
  check "of the goal, from a fact" "grp H1; goals 1" (st ["grp H1"] ctxt)
    (GO.by_solver [] "grp (?G :: 'a grp)");

  (*where the proof state does not tell the origin.  Simp on the premise of a theorem that is an
    equation of Pure, which is no goal state: (c) is taken for (a), and no search is made.  A
    subgoaler that puts the condition into a goal state of its own: (a) is taken for (c), and
    searched*)
  check "the premise of a theorem" "proved; goals 1" ctxt (GO.premise_of @{thm og_a_ov});
  check "the premise of an equation" "open; goals 0" ctxt (GO.premise_of @{thm og_eq});
  check "a subgoaler with SELECT_GOAL" "og_q I; goals 1"
    (st ["gi_sb I (og_ov G1)"] ctxt
      |> Simplifier.set_subgoaler (fn c => SELECT_GOAL (asm_full_simp_tac c 1)))
    (GO.by_simp [@{thm og_a_ov_later}] "og_q I");
  if null (! GO.wrong) then () else error (cat_lines (rev (! GO.wrong)))
end
\<close>

text \<open>What holds for every value is proved so, and the variable is left to the goals behind.\<close>

lemma "\<exists>G :: 'a grp. grp (gi_kt G)"
  by (rule exI) simp

lemma
  assumes "gi_sb I (gi_kt K)"
  shows "\<exists>G. grp (gi_kt G) \<and> gi_sb I (gi_kt G)"
  using assms by auto

lemma "\<exists>G :: 'a grp. og_f (gi_kt G) = og_c"
  by (rule exI) (simp add: og_b)

lemma
  assumes "grp (gi_kt H)" and s: "gi_sb I (gi_kt K)"
  shows "\<exists>G. grp (gi_kt G) \<and> gi_sb I (gi_kt G)"
  apply (intro exI conjI)
   apply concept_fact
  by (rule s)

end
