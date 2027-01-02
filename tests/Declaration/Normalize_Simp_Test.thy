theory Normalize_Simp_Test
  imports Concept.Concept
begin

text \<open>A simp rule is declared with each of its two sides in the form that simp
  has given a term when it tries its rules there: every proper subterm, a head
  with its first arguments too, rewritten by the node equations and the values
  of leaves mapped by a header where as far as they go, and no beta redex; the
  side itself is not rewritten by them, nor are the branches of if and case,
  which simp leaves until the condition is decided.  A rule whose two sides
  become one term is kept as it is written
  (ai-artifacts/CONCEPT_COMPLETION_PLAN.md D6, CONCEPT_DESIGN_T_TYPE_LAYER.md
  7.2).  Facts with hypotheses are rewritten too, and so is every premise that
  simp assumes; the selector Simpset and simp only: are left as they are.  The
  steps on instances: Normalize_Simp_Instance_Test.\<close>

declare [[quick_and_dirty]]

ML \<open>
structure N =
struct

fun prop ctxt s = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s;

(*whether the tactic of the context proves the goal*)
fun proves tac ctxt s =
  (case Seq.pull (ALLGOALS (tac ctxt) (Goal.init (Thm.cterm_of ctxt (prop ctxt s)))) of
    SOME (st, _) => Thm.nprems_of st = 0
  | NONE => false);

(*whether simp proves the goal*)
val simp_proves = proves asm_full_simp_tac;

(*Isabelle's own printing, without the uncheck phases of packages*)
fun show ctxt t =
  let val ctxt' = Config.put show_types false ctxt in
    Protocol_Message.clean_output (Pretty.string_of
      (Syntax.unparse_term ctxt' (singleton (Proof_Context.standard_term_uncheck ctxt') t)))
  end;

(*the simp rules of the context, with their propositions shown, that have the
  part in them*)
fun simp_thms ctxt part =
  Simplifier.dest_simps (Simplifier.simpset_of ctxt)
  |> map (fn (_, th) =>
    (th, show ctxt (Term_Subst.zero_var_indexes (Thm.prop_of th))))
  |> filter (String.isSubstring part o #2);

(*the same, shown*)
fun simp_rules ctxt part = map #2 (simp_thms ctxt part);

fun has_simp ctxt part = not (null (simp_rules ctxt part));

(*whether a simp rule of the context, shown, has all the parts in it*)
fun has_simp_with ctxt parts =
  exists (fn r => forall (fn p => String.isSubstring p r) parts) (simp_rules ctxt "");

(*the two sides of the simp rules of the context whose left side has the
  constant c at its head*)
fun simp_sides ctxt c =
  Simplifier.dest_simps (Simplifier.simpset_of ctxt)
  |> map (Logic.dest_equals o Thm.concl_of o #2)
  |> filter (fn (l, _) => (case Term.head_of l of Const (c', _) => c' = c | _ => false));

(*whether a simp rule with the part in it has a lambda applied to an argument*)
fun has_beta_redex ctxt part =
  simp_thms ctxt part |> exists (fn (th, _) =>
    Term.exists_subterm (fn Abs _ $ _ => true | _ => false) (Thm.prop_of th));

(*whether a simp rule with the part in it is permutative: its two sides
  differ, and only in their schematic variables*)
fun has_permutative ctxt part =
  simp_thms ctxt part |> exists (fn (th, _) =>
    let
      val (l, r) = Logic.dest_equals (Thm.concl_of th);
      val blank = Term.map_aterms (fn Var (_, T) => Var (("v", 0), T) | u => u);
    in not (l aconv r) andalso blank l aconv blank r end);

end
\<close>

concept 'a mon = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a grp = "'a mon" + inv :: "'a \<Rightarrow> 'a"
concept ('a, 'b) mhom = MA: "'a mon" + MB: "'b mon" + f :: "'a \<Rightarrow> 'b"
concept ('a, 'b) ghom = "('a, 'b) mhom" + GA: "'a grp" where mon = MA
  + GB: "'b grp" where mon = MB
concept 'a rng = "'a mon" + add: "'a grp" where carrier = carrier

axiomatization units :: "'a mon \<Rightarrow> 'a set"
  and tag_u tag_e tag_r tag_l :: "'a set \<Rightarrow> bool"
  and tag_d :: "'a set \<Rightarrow> nat \<Rightarrow> bool" and k0 k1 :: nat


section \<open>A node equation\<close>

lemma (in ghom) a1 [simp]: "tag_u (units (grp.mon (ghom.GA \<S>)))" sorry

ML_val \<open>
  \<^assert> (N.has_simp \<^context> "tag_u (units (mhom.MA (ghom.mhom");
  \<^assert> (not (N.has_simp \<^context> "tag_u (units (grp.mon"));
  \<^assert> (N.simp_proves \<^context> "ghom h \<Longrightarrow> tag_u (units (grp.mon (ghom.GA h)))");
  \<^assert> (N.simp_proves \<^context> "ghom h \<Longrightarrow> tag_u (units (mhom.MA (ghom.mhom h)))")
\<close>

context ghom begin
ML_val \<open>\<^assert> (N.simp_proves \<^context> "tag_u (units (grp.mon (ghom.GA \<S>)))")\<close>
end

text \<open>a rule stated with \<equiv>\<close>

lemma (in ghom) a1e [simp]: "tag_e (units (grp.mon (ghom.GA \<S>))) \<equiv> True" sorry

ML_val \<open>\<^assert> (N.simp_proves \<^context> "ghom h \<Longrightarrow> tag_e (units (grp.mon (ghom.GA h)))")\<close>

text \<open>a node equation whose right side has a node equation of its own: the
  result of a step is rewritten again\<close>

concept ('a, 'b) gh3 = "('a, 'b) ghom" + H: "'a grp" where mon = "grp.mon GA"

axiomatization tag_g :: "'a set \<Rightarrow> bool"

lemma (in gh3) g1 [simp]: "tag_g (units (grp.mon (gh3.H \<S>)))" sorry

ML_val \<open>
  \<^assert> (N.has_simp \<^context> "tag_g (units (mhom.MA (ghom.mhom (gh3.ghom");
  \<^assert> (N.simp_proves \<^context> "gh3 s \<Longrightarrow> tag_g (units (grp.mon (gh3.H s)))")
\<close>


section \<open>A leaf mapped by a header where\<close>

lemma (in rng) r1 [simp]: "tag_r (mon.carrier (grp.mon (rng.add \<S>)))" sorry

ML_val \<open>
  \<^assert> (not (N.has_simp \<^context> "rng.add"));
  \<^assert> (N.simp_proves \<^context> "rng s \<Longrightarrow> tag_r (mon.carrier (grp.mon (rng.add s)))")
\<close>

text \<open>a relation leaf at the root of a side: the leaf on the view, applied to
  its first arguments, is a proper subterm, which simp rewrites before it
  tries a rule at the root\<close>

concept 'a order = carrier :: "'a set" + le :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
concept 'a preorder = carrier :: "'a set" + rel :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + a: "'a order" where carrier = carrier  le = rel

lemma (in preorder) p1 [simp]: "order.le (preorder.a \<S>) x x" sorry

ML_val \<open>
  \<^assert> (N.has_simp_with \<^context> ["preorder.rel ", "?x ?x \<equiv> True"]);
  \<^assert> (not (N.has_simp \<^context> "order.le (preorder.a"));
  \<^assert> (N.simp_proves \<^context> "preorder s \<Longrightarrow> order.le (preorder.a s) y y")
\<close>

text \<open>the left-unit law, through a view that maps mult and one\<close>

concept 'a wrap = carrier :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + unit :: 'a
  + m: "'a mon" where carrier = carrier  mult = op  one = unit

lemma (in wrap) w1 [simp]: "mon.mult (wrap.m \<S>) (mon.one (wrap.m \<S>)) x = x"
  sorry

ML_val \<open>
  (*the left side is wrap.op _ (wrap.unit _) v, the right side v, whatever the name of v*)
  \<^assert> (N.simp_thms \<^context> "(wrap.unit " |> exists (fn (th, _) =>
    (case Logic.dest_equals (Thm.concl_of th) of
      (l as _ $ v, r) =>
        is_Var r andalso r = v andalso String.isSubstring "wrap.op " (N.show \<^context> l)
    | _ => false)));
  \<^assert> (not (N.has_simp \<^context> "wrap.m "));
  \<^assert> (N.simp_proves \<^context>
    "wrap s \<Longrightarrow> mon.mult (wrap.m s) (mon.one (wrap.m s)) y = y")
\<close>

text \<open>a function leaf given by a lambda: no beta redex is left, at the root of
  a side and inside an argument\<close>

concept 'a opp = carrier :: "'a set" + rel :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + d: "'a order" where carrier = carrier  le = "\<lambda>x y. rel y x"

axiomatization tag_b :: "bool \<Rightarrow> bool"

lemma (in opp) o1 [simp]: "order.le (opp.d \<S>) x x" sorry
lemma (in opp) o2 [simp]: "tag_b (order.le (opp.d \<S>) x y)" sorry

ML_val \<open>
  \<^assert> (not (N.has_beta_redex \<^context> "opp."));
  \<^assert> (N.has_simp_with \<^context> ["opp.rel ", "?x ?x \<equiv> True"]);
  \<^assert> (N.has_simp_with \<^context> ["tag_b (opp.rel ", "?y ?x) \<equiv> True"]);
  \<^assert> (N.simp_proves \<^context> "opp s \<Longrightarrow> order.le (opp.d s) c c");
  \<^assert> (N.simp_proves \<^context> "opp s \<Longrightarrow> tag_b (order.le (opp.d s) c b)")
\<close>

text \<open>the beta step at the root of a side can bring a node below the root,
  which is then rewritten too\<close>

axiomatization tag_p :: "'a set \<Rightarrow> bool"

concept 'a cs = sel :: "'a grp \<Rightarrow> bool"
concept ('a, 'b) cs2 = k: "('a, 'b) ghom"
  + v: "'a cs" where sel = "\<lambda>G. tag_p (units (grp.mon G))"

lemma (in cs2) s1 [simp]: "cs.sel (cs2.v \<S>) (ghom.GA (cs2.k \<S>))" sorry

ML_val \<open>
  \<^assert> (N.has_simp \<^context> "tag_p (units (mhom.MA (ghom.mhom (cs2.k");
  \<^assert> (not (N.has_simp \<^context> "tag_p (units (grp.mon"));
  \<^assert> (N.simp_proves \<^context>
    "cs2 s \<Longrightarrow> cs.sel (cs2.v s) (ghom.GA (cs2.k s))")
\<close>


section \<open>A rule whose two sides become one term is kept as it is written\<close>

lemma (in ghom) a5 [simp]: "units (grp.mon (ghom.GA \<S>)) = units (mhom.MA (ghom.mhom \<S>))"
  sorry

ML_val \<open>
  \<^assert> (N.has_simp \<^context> "units (grp.mon (ghom.GA");
  \<^assert> (Simplifier.dest_simps (Simplifier.simpset_of \<^context>) |> forall (fn (_, th) =>
    (case Thm.concl_of th of
      Const (\<^const_name>\<open>Pure.eq\<close>, _) $ l $ r => not (l aconv r)
    | _ => true)))
\<close>

declare ghom.a5 [simp del]

text \<open>also where the two sides are two different upper writings of one term:
  with only its left side rewritten, the rule would make simp loop\<close>

concept 'a rng2 = "'a mon" + add: "'a grp" where carrier = carrier
  + neg: "'a grp" where carrier = carrier

lemma (in rng2) c2 [simp]:
  "tag_r (mon.carrier (grp.mon (rng2.add \<S>))) =
    tag_r (mon.carrier (grp.mon (rng2.neg \<S>)))"
  sorry

ML_val \<open>
  \<^assert> (N.has_simp_with \<^context>
    ["tag_r (mon.carrier (grp.mon (rng2.add",
     "\<equiv> tag_r (mon.carrier (grp.mon (rng2.neg"])
\<close>

declare rng2.c2 [simp del]

text \<open>a rule about the node itself keeps its left side: the side itself is not
  rewritten, only what is below it\<close>

axiomatization foo :: "('a, 'b) ghom \<Rightarrow> 'a mon"

lemma (in ghom) a6 [simp]: "grp.mon (ghom.GA \<S>) = foo \<S>" sorry

ML_val \<open>\<^assert> (N.has_simp_with \<^context> ["grp.mon (ghom.GA", "\<equiv> foo"])\<close>

declare ghom.a6 [simp del]


section \<open>Both sides of a rule\<close>

text \<open>a permutative rule in the upper writing stays permutative, so that simp
  applies it by the term order\<close>

lemma (in ghom) comm [simp]:
  "mon.mult (grp.mon (ghom.GA \<S>)) x y = mon.mult (grp.mon (ghom.GA \<S>)) y x"
  sorry

ML_val \<open>
  \<^assert> (N.has_permutative \<^context> "mon.mult (mhom.MA (ghom.mhom");
  \<^assert> (not (N.has_simp \<^context> "mon.mult (grp.mon"));
  \<^assert> (Timeout.apply (Time.fromSeconds 10) (N.simp_proves \<^context>)
    ("ghom h \<Longrightarrow> mon.mult (grp.mon (ghom.GA h)) b c = " ^
      "mon.mult (mhom.MA (ghom.mhom h)) c b"))
\<close>

declare ghom.comm [simp del]

text \<open>a rule turned round by simp flip: has its new left side rewritten too\<close>

axiomatization bar :: "('a, 'b) ghom \<Rightarrow> bool" and tag_f :: "'a set \<Rightarrow> bool"

lemma (in ghom) fl: "bar \<S> = tag_f (units (grp.mon (ghom.GA \<S>)))" sorry

ML_val \<open>
  val ctxt = Simplifier.flip_simps @{thms ghom.fl} \<^context>;
  \<^assert> (N.has_simp_with ctxt ["tag_f (units (mhom.MA (ghom.mhom", "\<equiv> bar"]);
  \<^assert> (N.simp_proves ctxt
    "ghom h \<Longrightarrow> tag_f (units (grp.mon (ghom.GA h))) = bar h")
\<close>


section \<open>The branches of if and case\<close>

text \<open>simp rewrites the condition of an if and the argument that a case
  inspects, and leaves the branches as they are written until the condition is
  decided (the congruence rules if_weak_cong and case_cong_weak): so does a
  rule, whose condition is rewritten and whose branches are kept\<close>

axiomatization tag_i tag_c :: "'a set \<Rightarrow> bool" and opt_of :: "'a set \<Rightarrow> nat option"
  and tag_j :: "('a, 'b) ghom \<Rightarrow> 'a set"

lemma (in ghom) i1 [simp]:
  "tag_i (if tag_c (units (grp.mon (ghom.GA \<S>))) then units (grp.mon (ghom.GA \<S>)) else {})"
  sorry

lemma (in ghom) i2 [simp]:
  "tag_i (case opt_of (units (grp.mon (ghom.GA \<S>))) of
    None \<Rightarrow> units (grp.mon (ghom.GA \<S>)) | Some n \<Rightarrow> {})"
  sorry

ML_val \<open>
  val ctxt = \<^context>;
  fun lower t = String.isPrefix "units (mhom.MA (ghom.mhom " (N.show ctxt t);
  fun upper t = String.isPrefix "units (grp.mon (ghom.GA " (N.show ctxt t);
  val lhss = map #1 (N.simp_sides ctxt \<^const_name>\<open>tag_i\<close>);
  \<^assert> (lhss |> exists
    (fn _ $ (Const (\<^const_name>\<open>If\<close>, _) $ (_ $ c) $ x $ _) =>
        lower c andalso upper x
      | _ => false));
  \<^assert> (lhss |> exists
    (fn _ $ (Const (\<^const_name>\<open>case_option\<close>, _) $ x $ _ $ (_ $ s)) =>
        lower s andalso upper x
      | _ => false));
  \<^assert> (N.simp_proves ctxt
    ("ghom h \<Longrightarrow> tag_i (if tag_c (units (grp.mon (ghom.GA h))) " ^
      "then units (grp.mon (ghom.GA h)) else {})"));
  \<^assert> (N.simp_proves ctxt
    ("ghom h \<Longrightarrow> tag_i (case opt_of (units (grp.mon (ghom.GA h))) of " ^
      "None \<Rightarrow> units (grp.mon (ghom.GA h)) | Some n \<Rightarrow> {})"))
\<close>

text \<open>an if at the root of a side: its branches are kept too\<close>

lemma (in ghom) i3 [simp]:
  "tag_j \<S> =
    (if tag_c (units (grp.mon (ghom.GA \<S>))) then units (grp.mon (ghom.GA \<S>)) else {})"
  sorry

ML_val \<open>
  val ctxt = \<^context>;
  \<^assert> (N.simp_sides ctxt \<^const_name>\<open>tag_j\<close> |> exists
    (fn (_, Const (\<^const_name>\<open>If\<close>, _) $ (_ $ c) $ x $ _) =>
        String.isPrefix "units (mhom.MA (ghom.mhom " (N.show ctxt c) andalso
        String.isPrefix "units (grp.mon (ghom.GA " (N.show ctxt x)
      | _ => false))
\<close>

text \<open>the congruence rules are those of the context: under if_cong, which rewrites the
  branches, the rule's branch is rewritten as the goal's is; and the simpset made for if_cong is
  not used again where if_weak_cong is in force\<close>

axiomatization tag_k :: "'a set \<Rightarrow> bool"

ML_val \<open>
  val ctxt = \<^context>;
  val goal =
    "tag_k (if tag_c (units (grp.mon (ghom.GA (h :: ('a, 'b) ghom)))) " ^
    "then units (grp.mon (ghom.GA h)) else {})";
  val rule = Skip_Proof.make_thm \<^theory> (N.prop ctxt goal);
  val strong = Simplifier.add_cong @{thm if_cong} ctxt;
  \<^assert> (N.simp_proves (Simplifier.add_simps [rule] strong) goal);
  \<^assert> (N.simp_proves (Simplifier.add_simps [rule] ctxt) goal)
\<close>

text \<open>the simpset made for one theory is not used in an unrelated one whose congruence rule
  has the same statement (a theory checked again)\<close>

axiomatization wk :: "bool \<Rightarrow> 'a set \<Rightarrow> 'a set"

ML_val \<open>
  val ctxt = \<^context>;
  val cong = N.prop ctxt "?b = ?c \<Longrightarrow> wk ?b ?x = wk ?c ?x";
  val rule = Skip_Proof.make_thm \<^theory>
    (N.prop ctxt "tag_l (wk c (units (grp.mon (ghom.GA (h :: ('a, 'b) ghom)))))");
  fun sibling name =
    let val thy = Sign.add_path name \<^theory>
    in Proof_Context.init_global thy |> Simplifier.add_cong (Skip_Proof.make_thm thy cong) end;
  val _ = Simplifier.add_simps [rule] (sibling "s1");
  \<^assert> (can (Simplifier.add_simps [rule]) (sibling "s2"))
\<close>


section \<open>Deletion\<close>

text \<open>simp del removes a rule as it was declared, also after a later instance whose equation of
  rewrites enters the selector Simpset\<close>

lemma (in ghom) a2 [simp]: "tag_d (units (grp.mon (ghom.GA \<S>))) k0" sorry
lemma (in ghom) a2b [simp]: "tag_d (units (grp.mon (ghom.GB \<S>))) k0" sorry
lemma (in ghom) a2c [simp]: "tag_d (units (grp.mon (ghom.GB \<S>))) (Suc k0)" sorry

concept_instance mon0: mon where carrier = "UNIV :: nat set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites r: "k0 = k1"
  sorry

ML_val \<open>
  val ctxt = \<^context>;
  \<^assert> (N.has_simp_with ctxt ["tag_d (units (mhom.MA (ghom.mhom", "))) k0 \<equiv>"]);
  \<^assert> (not (N.has_simp_with (Simplifier.del_simps @{thms ghom.a2} ctxt)
    ["tag_d (units (mhom.MA (ghom.mhom", "))) k0 \<equiv>"]))
\<close>

declare ghom.a2 [simp del]
declare (in ghom) a2b [simp del]

ML_val \<open>
  \<^assert> (not (N.has_simp_with \<^context> ["tag_d (units (mhom.MA (ghom.mhom", "))) k0 \<equiv>"]));
  \<^assert> (not (N.has_simp_with \<^context> ["tag_d (units (mhom.MB (ghom.mhom", "))) k0 \<equiv>"]))
\<close>

context ghom begin
declare a2c [simp del]
ML_val \<open>\<^assert> (not (N.has_simp \<^context> "(Suc k0)"))\<close>
end

ML_val \<open>\<^assert> (not (N.has_simp \<^context> "(Suc k0)"))\<close>


section \<open>What is left as it is\<close>

text \<open>the selector Simpset: a rule that an ML user adds to it keeps its left side\<close>

axiomatization tag_s :: "'a set \<Rightarrow> bool"
  where sel_ax: "tag_s (units (grp.mon (ghom.GA h)))"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms sel_ax}))\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val t = N.prop ctxt "tag_s (units (grp.mon (ghom.GA (h :: ('a, 'b) ghom))))";
  \<^assert>
    (Option.map (N.show ctxt o Thm.term_of o Thm.rhs_of)
      (Concept_Type.selector_rewrite ctxt (Thm.cterm_of ctxt t)) =
     SOME "tag_s (units (mhom.MA (ghom.mhom h)))")
\<close>

text \<open>a fact with a hypothesis, in a proof: it is rewritten as a theorem is, so it meets the
  goal that simp has rewritten.  So is a premise that simp assumes without simplifying it
  (asm_simp_tac), also one under a quantifier; without the handler none of them proves the
  goal\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val goal = "tag_l (units (grp.mon (ghom.GA (h :: ('a, 'b) ghom))))";
  val fact = Thm.assume (Thm.cterm_of ctxt (N.prop ctxt goal));
  val off = Simplifier.del_mksimps_handler "concept_normalize";
  \<^assert> (N.simp_proves (Simplifier.add_simps [fact] ctxt) goal);
  \<^assert> (not (N.simp_proves (Simplifier.add_simps [fact] (off ctxt)) goal));
  val premise = goal ^ " \<Longrightarrow> " ^ goal;
  \<^assert> (N.proves asm_simp_tac ctxt premise);
  \<^assert> (not (N.proves asm_simp_tac (off ctxt) premise));
  val all =
    "\<forall>h :: ('a, 'b) ghom. x \<in> mon.carrier (grp.mon (ghom.GA h)) \<Longrightarrow> " ^
    "x \<in> mon.carrier (grp.mon (ghom.GA (hk :: ('a, 'b) ghom)))";
  \<^assert> (N.proves asm_simp_tac ctxt all);
  \<^assert> (not (N.proves asm_simp_tac (off ctxt) all))
\<close>

text \<open>a premise with an if: its branches are kept as written, as are those of the goal
  (if_weak_cong), so the premise meets the goal\<close>

ML_val \<open>
  \<^assert> (N.simp_proves \<^context>
    ("tag_l (if c then units (grp.mon (ghom.GA (h :: ('a, 'b) ghom))) else A) \<Longrightarrow> " ^
      "Q \<or> tag_l (if c then units (grp.mon (ghom.GA h)) else A)"))
\<close>

text \<open>a premise that assumption destruction takes apart, through the handler "concept", which
  gives the rules of the handlers after it: rewritten too, and taken apart\<close>

axiomatization fg :: "'a mon \<Rightarrow> 'a grp"

ML_val \<open>
  val ctxt = \<^context>;
  val P = "grp (fg (grp.mon (ghom.GA (h :: ('a, 'b) ghom))))";
  val fact = Thm.assume (Thm.cterm_of ctxt (N.prop ctxt P));
  val goal = "Q \<or> " ^ P;
  val off = Simplifier.del_mksimps_handler "concept_normalize";
  \<^assert> (N.simp_proves (Simplifier.add_simps [fact] ctxt) goal);
  \<^assert> (not (N.simp_proves (Simplifier.add_simps [fact] (off ctxt)) goal));
  val premise = P ^ " \<Longrightarrow> " ^ goal;
  \<^assert> (N.proves asm_simp_tac ctxt premise);
  \<^assert> (not (N.proves asm_simp_tac (off ctxt) premise));
  val (rules, ctxt') = Simplifier.mksimps_context fact ctxt;
  \<^assert> (rules |> exists (fn th =>
    String.isSubstring "fg (mhom.MA (ghom.mhom " (N.show ctxt (Thm.prop_of th))));
  \<^assert> (Concept_Reasoner.handled_premises ctxt' |> exists (fn {prop, ...} =>
    prop aconv Thm.prop_of fact))
\<close>

text \<open>simp only: without the selector simproc the goal stays as it is written,
  and so does the rule\<close>

ML_val \<open>
  \<^assert> (N.simp_proves
    (Simplifier.add_simps @{thms ghom.a1} (Simplifier.clear_simpset \<^context>))
    "ghom h \<Longrightarrow> tag_u (units (grp.mon (ghom.GA h)))")
\<close>

text \<open>a field on an instance that the switch opens (transparent): its value, as the user's simp
  rewrites it (the decision of 2026-12-31; more in Normalize_Simp_Instance_Test)\<close>

lemma b1 [simp]: "tag_r (mon.carrier mon0)" sorry

ML_val \<open>
  \<^assert> (N.has_simp \<^context> "tag_r UNIV");
  \<^assert> (not (N.has_simp \<^context> "tag_r (mon.carrier mon0)"))
\<close>

text \<open>a view with a source, where there is a projection equation too: the projection
  equation comes first, as in the selector simproc, then the source that the user's
  simp uses, whose equation has no premise, he0 being a global instance\<close>

concept ('a, 'b) hw = h: "('a, 'b) ghom"
concept ('a, 'b) he = d: "('a, 'b) ghom" + v: "('a, 'b) hw" where h = d

concept_instance g0: grp
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  sorry
concept_instance gh0: ghom where GA = g0 (transparent)  GB = g0 (transparent)  f = "id :: int \<Rightarrow> int" (transparent)
  sorry
concept_instance he0: he where v.h = gh0 (transparent)
  sorry

axiomatization tag_h :: "('a, 'b) ghom \<Rightarrow> bool"

lemma h0 [simp]: "tag_h (hw.h (he.v he0))" sorry

ML_val \<open>
  \<^assert> (N.has_simp \<^context> "tag_h gh0");
  \<^assert> (not (N.has_simp \<^context> "tag_h (hw.h (he.v he0))"));
  \<^assert> (not (N.has_simp \<^context> "tag_h (he.d he0)"));
  \<^assert> (N.simp_proves \<^context> "tag_h (hw.h (he.v he0))")
\<close>


section \<open>The test whether concept_equation_conv may rewrite a theorem\<close>

text \<open>Concept_Type.has_concept_equation_redex, by which the notation table and the block's import
  into its own structure variable skip a theorem (the handler has a wider test), holds
  at a redex of a projection equation, and at a field on a view only where the field has a
  value there: not in the lower form, which simp itself gives; on a field that a header where
  gives a term (opp.d).  A field whose structure has the variable of a binder above it passes:
  a skeleton cannot take a loose bound variable, so its value is not looked up\<close>

ML_val \<open>
  val ctxt = \<^context>;
  fun has_redex src =
    Concept_Type.has_concept_equation_redex \<^theory>
      (Syntax.read_term ctxt (Syntax.implode_input src));
  \<^assert> (not (has_redex \<open>x \<in> mon.carrier (mhom.MA (ghom.mhom hg))\<close>));
  \<^assert> (has_redex \<open>x \<in> mon.carrier (grp.mon (ghom.GA hg))\<close>);
  \<^assert> (has_redex \<open>order.le (opp.d s) x y\<close>);
  \<^assert> (has_redex \<open>\<forall>hg. x \<in> mon.carrier (mhom.MA (ghom.mhom hg))\<close>)
\<close>

end
