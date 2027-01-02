theory Normalize_Simp_Instance_Test
  imports Concept.Concept
begin

text \<open>The handler concept_normalize on rules about instances: the steps of the selector simproc
  without premises, read by the switch, bring both sides of a simp rule to the form that the
  user's simp gives; a rule in whose conclusion a view with a conditional source occurs, or comes
  in by those steps, is walked, its variables fixed and its premises assumed, so that the step with
  premises is taken where the context proves its condition (CONCEPT_DESIGN_T_TYPE_LAYER.md 7.2;
  decision of 2026-12-31, arm 11 of 2027-01-01).\<close>

declare [[quick_and_dirty, auto_concept_extraction]]

ML \<open>
structure NI =
struct

fun prop ctxt s = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s;

(*the same, with the type variables that the context does not fix schematic*)
fun schematic_prop ctxt s = singleton (Variable.polymorphic ctxt) (prop ctxt s);

(*the rules that mksimps_context makes of a theorem, with the handler and without it*)
fun rules ctxt th = map Thm.prop_of (#1 (Simplifier.mksimps_context th ctxt));
fun rules_without ctxt =
  rules (Simplifier.del_mksimps_handler "concept_normalize" ctxt);

(*the same for a premise that is assumed as the simplifier assumes it*)
fun prem_rules ctxt th = map Thm.prop_of (#1 (Simplifier.mksimps_prem th ctxt));
fun prem_rules_without ctxt =
  prem_rules (Simplifier.del_mksimps_handler "concept_normalize" ctxt);

(*two propositions the same up to the names of their schematic variables*)
fun same ctxt (t, u) =
  let val thy = Proof_Context.theory_of ctxt
  in Pattern.matches thy (t, u) andalso Pattern.matches thy (u, t) end;

(*th makes the rules ss, in this order*)
fun stored_as_rules ctxt th ss = eq_list (same ctxt) (rules ctxt th, map (schematic_prop ctxt) ss);

(*th makes one rule, the proposition s*)
fun stored_as ctxt th s = stored_as_rules ctxt th [s];

(*the handler leaves th as the simpset without it makes it*)
fun unchanged ctxt th = eq_list (op aconv) (rules ctxt th, rules_without ctxt th);
fun unchanged_prem ctxt th = eq_list (op aconv) (prem_rules ctxt th, prem_rules_without ctxt th);

(*whether a simp rule of the context is the proposition s*)
fun has_simp ctxt s =
  Simplifier.dest_simps (Simplifier.simpset_of ctxt)
  |> exists (fn (_, th) => same ctxt (Thm.prop_of th, schematic_prop ctxt s));

(*whether the tactic proves the goal*)
fun proves tac ctxt s =
  (case Seq.pull (ALLGOALS (tac ctxt) (Goal.init (Thm.cterm_of ctxt (prop ctxt s)))) of
    SOME (st, _) => Thm.nprems_of st = 0
  | NONE => false);

val simp_proves = proves asm_full_simp_tac;

end
\<close>

concept 'a mon = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a grp = "'a mon" + inv :: "'a \<Rightarrow> 'a"

concept_instance (in mon) submon: mon
  where carrier = H (transparent) others = \<S> (transparent)
  for H :: "'a set"
  sorry

concept_instance zop: mon where carrier = "UNIV :: int set"  mult = "(+)"  one = 0
  sorry

concept_instance int_add: mon
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = 0 (transparent)
  sorry

concept_instance (in grp) subg: grp
  where carrier = H (transparent) others = \<S> (transparent)
  if sub: "H \<subseteq> mon.carrier (grp.mon \<S>)"
  for H :: "'a set"
  sorry

concept_instance (in grp) nrm: "'a grp" = "subg N" (transparent)
  if sg: "subg N" and ne: "N \<noteq> {}"
  for N :: "'a set"
  sorry

consts uu :: "'a mon \<Rightarrow> 'a set"
  tag_a :: "'a \<Rightarrow> bool"  tag_b :: "'a \<Rightarrow> bool"  tag_c :: "'a \<Rightarrow> bool"  tag_d :: "'a \<Rightarrow> bool"
  tag_e :: "'a \<Rightarrow> bool"  tag_f :: "'a \<Rightarrow> bool"  tag_g :: "'a \<Rightarrow> bool"  tag_h :: "'a \<Rightarrow> bool"
  tag_k :: "'a \<Rightarrow> bool"  tag_l :: "'a \<Rightarrow> bool"  tag_m :: "'a \<Rightarrow> bool"  tag_n :: "'a \<Rightarrow> bool"
  tag_p :: "'a \<Rightarrow> bool"  tag_q :: "'a \<Rightarrow> bool"  tag_r :: "'a \<Rightarrow> bool"  tag_s :: "'a \<Rightarrow> bool"
  tag_t :: "'a \<Rightarrow> bool"  tag_v :: "'a \<Rightarrow> bool"  tag_w :: "'a \<Rightarrow> bool"


section \<open>Steps without premises\<close>

text \<open>a field of an instance that unfolds: its value\<close>

lemma f1 [simp]: "tag_a (mon.carrier (mon.submon zop H))" sorry

ML_val \<open>
  \<^assert> (NI.stored_as \<^context> @{thm f1} "tag_a (?H :: int set) \<equiv> True");
  \<^assert> (NI.has_simp \<^context> "tag_a (?H :: int set) \<equiv> True");
  \<^assert> (NI.simp_proves \<^context> "tag_a (mon.carrier (mon.submon zop K))")
\<close>

text \<open>simp del removes the rule as it was stored, which would prove every goal tag_a _\<close>

declare f1 [simp del]

ML_val \<open>
  \<^assert> (not (NI.has_simp \<^context> "tag_a (?H :: int set) \<equiv> True"));
  \<^assert> (not (NI.simp_proves \<^context> "tag_a (mon.carrier (mon.submon zop K))"))
\<close>

text \<open>a field of an instance taken over from the structure: the field on that structure, which
  does not unfold; a field that is a function, on its arguments\<close>

lemma f2 [simp]: "tag_b (mon.one (mon.submon zop H))" sorry
lemma f3 [simp]: "mon.mult int_add x (mon.one int_add) = x" sorry

ML_val \<open>
  \<^assert> (NI.stored_as \<^context> @{thm f2} "tag_b (mon.one zop) \<equiv> True");
  \<^assert> (NI.simp_proves \<^context> "tag_b (mon.one (mon.submon zop K))");
  \<^assert> (NI.stored_as \<^context> @{thm f3} "?x + (0 :: int) \<equiv> ?x");
  \<^assert> (NI.has_simp \<^context> "?x + (0 :: int) \<equiv> ?x")
\<close>

text \<open>simp del removes the rule as it was declared\<close>

declare f3 [simp del]

ML_val \<open>\<^assert> (not (NI.has_simp \<^context> "?x + (0 :: int) \<equiv> ?x"))\<close>

text \<open>a field that does not unfold: the rule stays as the simpset without the handler makes it\<close>

lemma f4 [simp]: "tag_c (mon.one zop)" sorry

ML_val \<open>
  \<^assert> (not (Concept_Type.has_normalize_redex \<^theory> (Thm.concl_of @{thm f4})));
  \<^assert> (NI.unchanged \<^context> @{thm f4})
\<close>

text \<open>a field taken over in a family: the field read on the member it continues\<close>

concept_family fam
concept_instance fam: mon where carrier = "UNIV :: int set"  mult = "(+)"  one = 0
  sorry
concept_instance fam: grp where inv = uminus
  sorry

lemma f5 [simp]: "tag_d (mon.one (grp.mon fam.grp))" sorry

ML_val \<open>
  \<^assert> (NI.stored_as \<^context> @{thm f5} "tag_d (mon.one fam.mon) \<equiv> True");
  \<^assert> (NI.simp_proves \<^context> "tag_d (mon.one (grp.mon fam.grp))")
\<close>

text \<open>a view of an instance whose source has an equation without premises: the source\<close>

concept_instance zg: grp where carrier = "UNIV :: int set"  mult = "(+)"  one = 0  inv = uminus
  sorry
concept_instance za: "int grp" = zg (transparent)
  sorry

lemma v1 [simp]: "tag_e (uu (grp.mon za))" sorry

ML_val \<open>
  \<^assert> (not (Concept_Type.has_conditional_view \<^theory> (Thm.concl_of @{thm v1})));
  \<^assert> (NI.stored_as \<^context> @{thm v1} "tag_e (uu (grp.mon zg)) \<equiv> True");
  \<^assert> (NI.simp_proves \<^context> "tag_e (uu (grp.mon za))")
\<close>

text \<open>a view whose source has an equation with premises, at an instance whose hidden field is True
  there: the step has no premises, and it is taken on a rule that is not walked\<close>

concept_instance zc: "int grp" = zg (transparent) if b: "bb" for bb :: bool
  sorry

lemma v2 [simp]: "tag_q (uu (grp.mon (zc True))) \<or> tag_r (x :: 'a)" sorry

ML_val \<open>
  \<^assert> (NI.stored_as \<^context> @{thm v2} "tag_q (uu (grp.mon zg)) \<or> tag_r ?x \<equiv> True");
  \<^assert> (NI.simp_proves \<^context> "tag_q (uu (grp.mon (zc True))) \<or> tag_r y")
\<close>

declare v2 [simp del]


section \<open>Walks: a view whose source has an equation with premises\<close>

text \<open>a rule with premises: the step is taken where its premises give the condition\<close>

lemma w1 [simp]: "grp (grp.nrm G N) \<Longrightarrow> tag_f (uu (grp.mon (grp.nrm G N)))" sorry

ML_val \<open>
  \<^assert> (Concept_Type.has_conditional_view \<^theory> (Thm.concl_of @{thm w1}));
  \<^assert> (NI.stored_as \<^context> @{thm w1}
    "grp (grp.nrm ?G ?N) \<Longrightarrow> tag_f (uu (grp.mon (grp.subg ?G ?N))) \<equiv> True");
  \<^assert> (NI.has_simp \<^context>
    "grp (grp.nrm ?G ?N) \<Longrightarrow> tag_f (uu (grp.mon (grp.subg ?G ?N))) \<equiv> True");
  \<^assert> (NI.simp_proves \<^context> "grp (grp.nrm G M) \<Longrightarrow> tag_f (uu (grp.mon (grp.nrm G M)))");
  \<^assert> (not (NI.simp_proves \<^context> "tag_f (uu (grp.mon (grp.nrm G M)))"))
\<close>

text \<open>simp del removes the walked rule\<close>

declare w1 [simp del]

ML_val \<open>
  \<^assert> (not (NI.has_simp \<^context>
    "grp (grp.nrm ?G ?N) \<Longrightarrow> tag_f (uu (grp.mon (grp.subg ?G ?N))) \<equiv> True"));
  \<^assert> (not (NI.simp_proves \<^context> "grp (grp.nrm G M) \<Longrightarrow> tag_f (uu (grp.mon (grp.nrm G M)))"))
\<close>

text \<open>a conditional view that a step without premises brings in, here the value of a field that
  unfolds: the rule is walked\<close>

concept_instance cz: mon where carrier = "uu (grp.mon (grp.nrm zg {0::int}))" (transparent)
  mult = "(+)"  one = 0
  sorry

lemma c1 [simp]: "grp (grp.nrm zg {0::int}) \<Longrightarrow> tag_l (mon.carrier cz)" sorry

ML_val \<open>
  \<^assert> (not (Concept_Type.has_conditional_view \<^theory> (Thm.concl_of @{thm c1})));
  \<^assert> (NI.stored_as \<^context> @{thm c1}
    "grp (grp.nrm zg {0::int}) \<Longrightarrow> tag_l (uu (grp.mon (grp.subg zg {0::int}))) \<equiv> True");
  \<^assert> (NI.simp_proves \<^context> "grp (grp.nrm zg {0::int}) \<Longrightarrow> tag_l (mon.carrier cz)")
\<close>

text \<open>the rules of a bounded quantifier, which share their premises: each walked\<close>

lemma ball1 [simp]: "\<forall>x\<in>H. grp (grp.nrm G x) \<longrightarrow>
  tag_m (uu (grp.mon (grp.nrm G x))) \<and> tag_n (uu (grp.mon (grp.nrm G x)))"
  sorry

ML_val \<open>
  \<^assert> (NI.stored_as_rules \<^context> @{thm ball1}
    ["\<lbrakk>?x \<in> ?H; grp (grp.nrm ?G ?x)\<rbrakk> \<Longrightarrow> tag_m (uu (grp.mon (grp.subg ?G ?x))) \<equiv> True",
     "\<lbrakk>?x \<in> ?H; grp (grp.nrm ?G ?x)\<rbrakk> \<Longrightarrow> tag_n (uu (grp.mon (grp.subg ?G ?x))) \<equiv> True"]);
  \<^assert> (NI.simp_proves \<^context>
    "\<lbrakk>y \<in> K; grp (grp.nrm G y)\<rbrakk> \<Longrightarrow> tag_n (uu (grp.mon (grp.nrm G y)))")
\<close>

declare ball1 [simp del]

text \<open>a premise is no rewrite rule in a walk: it closes the conditions of the steps and leaves
  the left side to the steps alone\<close>

lemma pr1: "grp (grp.nrm G N) \<Longrightarrow> N = M \<Longrightarrow> tag_s (uu (grp.mon (grp.nrm G N)))" sorry
lemma pr2: "grp (grp.nrm G N) \<Longrightarrow> tag_t (uu (grp.mon (grp.nrm G N))) \<Longrightarrow>
  tag_t (uu (grp.mon (grp.nrm G N)))"
  sorry

ML_val \<open>
  \<^assert> (NI.stored_as \<^context> @{thm pr1}
    "\<lbrakk>grp (grp.nrm ?G ?N); ?N = ?M\<rbrakk> \<Longrightarrow> tag_s (uu (grp.mon (grp.subg ?G ?N))) \<equiv> True");
  (*whatever the simpset keeps of pr2, no left side became True*)
  \<^assert>
    (NI.rules \<^context> @{thm pr2} |> forall (fn r =>
      (case try Logic.dest_equals (Logic.strip_imp_concl r) of
        SOME (l, _) => not (l aconv \<^term>\<open>True\<close>)
      | NONE => true)))
\<close>

text \<open>a rule that a condition of its own gives says nothing as written: it stays as written, and
  the simpset leaves it out as without the handler, in either order of the premises and without
  schematic variables; so declare pr2 [simp del] has nothing to delete after declare pr2 [simp]\<close>

lemma pr2s: "tag_t (uu (grp.mon (grp.nrm G N))) \<Longrightarrow> grp (grp.nrm G N) \<Longrightarrow>
  tag_t (uu (grp.mon (grp.nrm G N)))"
  sorry

ML_val \<open>
  fun left_out th =
    null (Simplifier.mk_rrules \<^context> th) andalso NI.unchanged \<^context> th;
  \<^assert> (left_out @{thm pr2});
  \<^assert> (left_out @{thm pr2s});
  \<^assert> (left_out @{thm pr2 [of a b]})
\<close>

text \<open>a rule whose conclusion has the view that the steps make of its condition says something
  as written, and is stored; with the two exchanged, the walk makes the conclusion its own
  condition, and the simpset leaves it out: where the condition of the step holds only by a simp
  rule, the step does not take place and the rule is missed, as any rule that the walk rewrites\<close>

lemma pr4: "grp (grp.nrm G N) \<Longrightarrow> tag_v (uu (grp.mon (grp.nrm G N))) \<Longrightarrow>
  tag_v (uu (grp.mon (grp.subg G N)))"
  sorry
lemma pr3: "grp (grp.nrm G N) \<Longrightarrow> tag_t (uu (grp.mon (grp.subg G N))) \<Longrightarrow>
  tag_t (uu (grp.mon (grp.nrm G N)))"
  sorry

ML_val \<open>
  \<^assert> (length (Simplifier.mk_rrules \<^context> @{thm pr4}) = 1);
  \<^assert> (null (Simplifier.mk_rrules \<^context> @{thm pr3}))
\<close>

text \<open>a premise that is a rule: no step is taken under it, the rule stays as written\<close>

lemma r1: "(grp (grp.nrm G N) \<Longrightarrow> tag_f (uu (grp.mon (grp.nrm G N)))) \<Longrightarrow>
  tag_g (uu (grp.mon (grp.nrm G N)))"
  sorry

ML_val \<open>\<^assert> (NI.unchanged \<^context> @{thm r1})\<close>

text \<open>a rule without premises and without schematic variables: the step is taken where the
  context proves the condition, as in a proof with the fact; in a context without it the rule
  stays as written\<close>

axiomatization where g1: "tag_g (uu (grp.mon (grp.nrm G N)))"

lemma assumes F: "grp (grp.nrm a b)" shows "tag_g (uu (grp.mon (grp.nrm a b)))"
proof -
  note g1 [of a b, simp]
  ML_val \<open>
    \<^assert> (NI.stored_as \<^context> @{thm g1 [of a b]}
      "tag_g (uu (grp.mon (grp.subg a b))) \<equiv> True");
    \<^assert> (NI.has_simp \<^context> "tag_g (uu (grp.mon (grp.subg a b))) \<equiv> True")
  \<close>
  note g1 [of a b, simp del]
  ML_val \<open>
    \<^assert> (not (NI.has_simp \<^context> "tag_g (uu (grp.mon (grp.subg a b))) \<equiv> True"));
    \<^assert> (not (NI.simp_proves \<^context> "tag_g (uu (grp.mon (grp.nrm a b)))"))
  \<close>
  note g1 [of a b, simp]
  show ?thesis by simp
qed

lemma assumes F: "grp (grp.nrm a b)" and h: "tag_h (uu (grp.mon (grp.nrm a b)))"
  shows "tag_h (uu (grp.mon (grp.nrm a b)))"
  by (simp add: h)

lemma fixes a :: "'a grp" and b :: "'a set" shows True
proof -
  ML_val \<open>\<^assert> (NI.stored_as \<^context> @{thm g1 [of a b]}
    "tag_g (uu (grp.mon (grp.nrm a b))) \<equiv> True")\<close>
  show True ..
qed

text \<open>a fact of a context block that assumes the condition: walked there as a rule without
  premises; outside the block, as a rule with the assumption as premise\<close>

context
  fixes a :: "'a grp" and b :: "'a set"
  assumes F: "grp (grp.nrm a b)"
begin

lemma e1 [simp]: "tag_p (uu (grp.mon (grp.nrm a b)))" sorry

ML_val \<open>
  \<^assert> (NI.stored_as \<^context> @{thm e1} "tag_p (uu (grp.mon (grp.subg a b))) \<equiv> True");
  \<^assert> (NI.simp_proves \<^context> "tag_p (uu (grp.mon (grp.nrm a b)))")
\<close>

end

ML_val \<open>
  \<^assert> (NI.stored_as \<^context> @{thm e1}
    "grp (grp.nrm ?a ?b) \<Longrightarrow> tag_p (uu (grp.mon (grp.subg ?a ?b))) \<equiv> True");
  \<^assert> (NI.simp_proves \<^context> "grp (grp.nrm G M) \<Longrightarrow> tag_p (uu (grp.mon (grp.nrm G M)))")
\<close>

text \<open>a rule without premises with schematic variables is not walked: it stays as written\<close>

ML_val \<open>
  \<^assert> (NI.stored_as \<^context> @{thm g1} "tag_g (uu (grp.mon (grp.nrm ?G ?N))) \<equiv> True");
  \<^assert> (NI.unchanged \<^context> @{thm g1})
\<close>

text \<open>a premise that simp assumes is not walked: with the fact in the context, simp proves the goal
  by simplifying the premise, simp (no_asm_simp), which does not simplify it, does not\<close>

lemma assumes F: "grp (grp.nrm a b)" shows True
proof -
  ML_val \<open>
    val goal = "tag_k (uu (grp.mon (grp.nrm a b))) \<Longrightarrow> tag_k (uu (grp.mon (grp.subg a b)))";
    \<^assert> (NI.simp_proves \<^context> goal);
    \<^assert> (not (NI.proves asm_simp_tac \<^context> goal))
  \<close>
  show True ..
qed

text \<open>a premise with premises of its own that simp assumes is not walked either: simp proves the
  goal by simplifying the premise, also written in HOL, simp (no_asm_simp) does not; such a premise
  is stored as written\<close>

ML_val \<open>
  val goal =
    "(\<And>x. grp (grp.nrm a x) \<Longrightarrow> tag_w (uu (grp.mon (grp.nrm a x)))) \<Longrightarrow> grp (grp.nrm a b) \<Longrightarrow>\n\
    \  tag_w (uu (grp.mon (grp.nrm a b)))";
  val hol =
    "(\<forall>x. grp (grp.nrm a x) \<longrightarrow> tag_w (uu (grp.mon (grp.nrm a x)))) \<Longrightarrow> grp (grp.nrm a b) \<Longrightarrow>\n\
    \  tag_w (uu (grp.mon (grp.nrm a b)))";
  \<^assert> (NI.simp_proves \<^context> goal);
  \<^assert> (not (NI.proves asm_simp_tac \<^context> goal));
  \<^assert> (NI.simp_proves \<^context> hol);
  val assumed =
    Thm.assume (Thm.cterm_of \<^context>
      (NI.prop \<^context> "\<And>x. grp (grp.nrm a x) \<Longrightarrow> tag_w (uu (grp.mon (grp.nrm a x)))"));
  \<^assert> (NI.unchanged_prem \<^context> assumed)
\<close>

text \<open>the same theorem given as a rule is walked, whatever its hypotheses: the simplifier tells
  which of the two the handler has got (Simplifier.assuming_prem), the theorem does not\<close>

ML_val \<open>
  val assumed =
    Thm.assume (Thm.cterm_of \<^context>
      (NI.prop \<^context> "\<And>x. grp (grp.nrm a x) \<Longrightarrow> tag_w (uu (grp.mon (grp.nrm a x)))"));
  \<^assert> (eq_list (NI.same \<^context>) (NI.rules \<^context> assumed,
    [NI.prop \<^context> "grp (grp.nrm a ?x) \<Longrightarrow> tag_w (uu (grp.mon (grp.subg a ?x))) \<equiv> True"]))
\<close>

text \<open>an assumed premise that is an if simp cannot decide keeps its branches as written: the rule
  made of it is not walked, and simp does not prove the goal\<close>

lemma assumes F: "grp (grp.nrm a b)" shows True
proof -
  ML_val \<open>
    \<^assert> (not (NI.simp_proves \<^context>
      "(if grp (grp.nrm a b) then tag_v (uu (grp.mon (grp.nrm a b))) else False) \<Longrightarrow>\n\
      \  tag_v (uu (grp.mon (grp.nrm a b)))"))
  \<close>
  show True ..
qed

text \<open>the same premise from an assumption of the context, as using inserts it, is a premise that
  simp assumes too: simp proves the goal, simp (no_asm_simp) does not; given as a rule, simp add: H,
  it is walked, and simp (no_asm_simp) proves the goal\<close>

lemma assumes F: "grp (grp.nrm a b)" and H: "tag_k (uu (grp.mon (grp.nrm a b)))"
  shows "tag_k (uu (grp.mon (grp.subg a b)))"
proof -
  ML_val \<open>
    \<^assert> (not (NI.proves (fn ctxt => Method.insert_tac ctxt @{thms H} THEN' asm_simp_tac ctxt)
      \<^context> "tag_k (uu (grp.mon (grp.subg a b)))"))
  \<close>
  have "tag_k (uu (grp.mon (grp.subg a b)))" using H by simp
  show ?thesis by (simp (no_asm_simp) add: H)
qed

text \<open>simp only: keeps the rule as written\<close>

lemma "tag_a (mon.carrier (mon.submon zop K))" by (simp only: f1)
lemma "grp (grp.nrm G M) \<Longrightarrow> tag_f (uu (grp.mon (grp.nrm G M)))" by (simp only: w1)


section \<open>The wider test\<close>

text \<open>Concept_Type.has_normalize_redex, by which the handler skips a theorem: at a field that
  unfolds, at a field taken over from the member, at a view with a source that the user's simp
  uses, at what has_concept_equation_redex takes; not at a field that does not unfold nor at a
  term without a structure.  Concept_Type.has_conditional_view: at a view whose source has an
  equation with premises only\<close>

ML_val \<open>
  val ctxt = \<^context>;
  fun read src = Syntax.read_term ctxt (Syntax.implode_input src);
  val redex = Concept_Type.has_normalize_redex \<^theory> o read;
  val conditional = Concept_Type.has_conditional_view \<^theory> o read;
  \<^assert> (redex \<open>x \<in> mon.carrier (mon.submon zop K)\<close>);
  \<^assert> (redex \<open>tag_d (mon.one (grp.mon fam.grp))\<close>);
  \<^assert> (redex \<open>uu (grp.mon za)\<close>);
  \<^assert> (redex \<open>uu (grp.mon (grp.nrm G M))\<close>);
  \<^assert> (not (redex \<open>mon.one zop = y\<close>));
  \<^assert> (not (redex \<open>x \<in> (K :: int set)\<close>));
  \<^assert> (conditional \<open>uu (grp.mon (grp.nrm G M))\<close>);
  \<^assert> (not (conditional \<open>uu (grp.mon za)\<close>));
  \<^assert> (not (conditional \<open>x \<in> mon.carrier (mon.submon zop K)\<close>))
\<close>

end
