(*test of the attribute xOF (concept A1, 2026-12-09)*)
theory Xof_Test
  imports Concept.Concept
begin

text \<open>Every case is written to xof_test.out in this directory; the check at the end fails the
  theory where a case is wrong.\<close>

ML \<open>
structure Test =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "xof_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);

fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

(*Isabelle's own printing, without the uncheck phases of packages*)
fun shown_term ctxt t =
  let val ctxt' = Config.put show_types false ctxt in
    XML.content_of (YXML.parse_body (Pretty.string_of
      (Syntax.unparse_term ctxt' (singleton (Proof_Context.standard_term_uncheck ctxt') t))))
  end;

fun shown ctxt th = shown_term ctxt (Thm.prop_of th);

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

(*the fact of this name is one theorem that is shown as this text*)
fun fact ctxt name text =
  (case try (Proof_Context.get_thms ctxt) name of
    SOME [th] => (out ("  " ^ name ^ ": " ^ shown ctxt th); shown ctxt th = text)
  | SOME ths => (out ("  " ^ name ^ ": " ^ string_of_int (length ths) ^ " theorems"); false)
  | NONE => (out ("  " ^ name ^ ": no such fact"); false));

(*the two facts are one theorem*)
fun same ctxt (a, b) =
  (case (Proof_Context.get_thms ctxt a, Proof_Context.get_thms ctxt b) of
    ([th], [th']) => Thm.eq_thm_prop (th, th')
  | _ => false);

(*the first error of the commands of a text, run in the theory, without markup*)
fun error_of thy text =
  let
    fun run [] _ = "no error"
      | run (tr :: trs) st =
          (case Toplevel.command_errors tr st of
            ([], SOME st') => run trs st'
          | (errs, _) => cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs));
    val result =
      run (Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text)
        (Toplevel.make_state (SOME (Context.Theory thy)));
    val _ = out ("  " ^ text ^ "\n    " ^ space_implode "\n    " (split_lines result));
  in result end;

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("xof_test: " ^ commas (rev (! failures))));

end
\<close>


section \<open>As OF\<close>

consts P :: "nat \<Rightarrow> bool" Q :: "nat \<Rightarrow> bool" A :: bool B :: bool C :: bool D :: bool

lemma p0: "P 0" sorry
lemma a: A sorry
lemma b: B sorry
lemma c: C sorry
lemma all_pq: "\<forall>x. P x \<longrightarrow> Q x" sorry
lemma a_all_pq: "A \<Longrightarrow> \<forall>x. P x \<longrightarrow> Q x" sorry
lemma all_p: "\<forall>x. P x" sorry
lemma meta_p: "(\<And>x. P x) \<Longrightarrow> A" sorry

lemmas skip_second = conjI[xOF b _]
lemmas skip_first = conjI[xOF _ b]
lemmas conclusion = all_pq[xOF p0]
lemmas premise_then_conclusion = a_all_pq[xOF a p0]
lemmas read_as_rule = meta_p[xOF all_p]
lemmas left_open = all_pq[xOF _]

ML \<open>
val _ = Test.check "a position skipped" (Test.fact \<^context> "skip_second" "?Q \<Longrightarrow> B \<and> ?Q");
val _ = Test.check "the first position skipped" (Test.fact \<^context> "skip_first" "?P \<Longrightarrow> ?P \<and> B");
val _ = Test.check "the conclusion read as a rule" (Test.fact \<^context> "conclusion" "Q 0");
val _ = Test.check "a premise, then the conclusion read as a rule"
  (Test.fact \<^context> "premise_then_conclusion" "Q 0");
val _ = Test.check "the fact read as a rule" (Test.fact \<^context> "read_as_rule" "A");
val _ = Test.check "the conclusion read as a rule and atomized back"
  (Test.fact \<^context> "left_open" "P ?x \<longrightarrow> Q ?x");
val _ = Test.check "more facts than premises"
  (Test.error_of \<^theory> "lemmas x = TrueI[xOF TrueI]" =
    "xOF is given 1 fact, but the rule \"True\" takes none");
val _ = Test.check "more facts than positions, some positions"
  (Test.error_of \<^theory> "lemmas x = conjI[xOF b c b]" =
    "xOF is given 3 facts, but the rule \"\<lbrakk>?P; ?Q\<rbrakk> \<Longrightarrow> ?P \<and> ?Q\" takes at most 2");
val _ = Test.check "a fact that does not fit"
  (Test.error_of \<^theory> "lemmas x = mp[xOF TrueI TrueI]" =
    "\"True\" (line 1) cannot fill premise 1, which is \"?P \<longrightarrow> ?Q\"");
\<close>

text \<open>a bounded quantifier in the conclusion is read as a rule as rule_format reads it\<close>

consts Nset :: "nat set"

lemma a_ball_pq: "A \<Longrightarrow> \<forall>x\<in>Nset. Q x" sorry
lemma n0: "0 \<in> Nset" sorry

lemmas ball_filled = a_ball_pq[xOF a n0]
lemmas ball_left_open = a_ball_pq[xOF a _]

ML \<open>
val _ = Test.check "a bounded quantifier in the conclusion read as a rule"
  (Test.fact \<^context> "ball_filled" "Q 0" andalso
    Thm.eq_thm_prop
      (the_single (Proof_Context.get_thms \<^context> "ball_filled"),
        @{thm a_ball_pq[rule_format, OF a n0]}));
val _ = Test.check "a bounded quantifier read as a rule and atomized back"
  (Test.fact \<^context> "ball_left_open" "?x \<in> Nset \<longrightarrow> Q ?x");
\<close>

text \<open>the same where the body of a quantifier is not an abstraction\<close>

consts Pset :: "(nat \<Rightarrow> bool) set"

lemma a_ball_q: "A \<Longrightarrow> Ball Nset Q" sorry
lemma a_ball_var: "A \<Longrightarrow> Ball S R" sorry
lemma ball_ball: "Ball Pset (Ball Nset)" sorry
lemma all_ball: "All (Ball Nset)" sorry
lemma q_pset: "Q \<in> Pset" sorry

lemmas ball_plain_filled = a_ball_q[xOF a n0]
lemmas ball_plain_left_open = a_ball_q[xOF a _]
lemmas ball_var_filled = a_ball_var[xOF a n0]
lemmas ball_ball_filled = ball_ball[xOF q_pset n0]
lemmas all_ball_filled = all_ball[xOF n0]

ML \<open>
val _ = Test.check "the body of this bounded quantifier is not an abstraction"
  (case Thm.concl_of @{thm a_ball_q} of
    \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>Ball _ for _ \<open>Const _\<close>\<close>\<close>\<close> => true
  | _ => false);
val _ = Test.check "a bounded quantifier without an abstraction read as a rule"
  (Test.fact \<^context> "ball_plain_filled" "Q 0");
val _ = Test.check "a bounded quantifier without an abstraction atomized back"
  (Test.fact \<^context> "ball_plain_left_open" "?x \<in> Nset \<longrightarrow> Q ?x");
val _ = Test.check "a bounded quantifier without an abstraction gives one premise"
  (Test.error_of \<^theory> "lemmas x = a_ball_q[xOF a n0 b]" =
    "xOF is given 3 facts, but the rule \"A \<Longrightarrow> Ball Nset Q\" takes at most 2");
val _ = Test.check "a bounded quantifier whose body is a variable"
  (Test.fact \<^context> "ball_var_filled" "?R 0");
val _ = Test.check "a bounded quantifier whose body is a bounded quantifier, without abstractions"
  (Test.fact \<^context> "ball_ball_filled" "Q 0");
val _ = Test.check "a quantifier whose body is a bounded quantifier, without abstractions"
  (Test.fact \<^context> "all_ball_filled" "?x 0");
\<close>


section \<open>Iffs and definitions\<close>

lemma iff1: "A \<longleftrightarrow> B \<and> C" sorry
lemma iff2: "A \<longleftrightarrow> (\<forall>x. P x \<longrightarrow> Q x) \<and> C \<and> D" sorry

lemma nab: "\<not> A \<or> B" sorry

lemmas iff_filled = iff1[xOF b c]
lemmas iff_rule = iff1[xOF]
lemmas iff_parts = iff2[xOF]
lemmas left_kept = imp_conv_disj[xOF nab]
lemmas left_kept_rule = all_conj_distrib[xOF]

ML \<open>
val _ = Test.check "an iff filled" (Test.fact \<^context> "iff_filled" "A");
val _ = Test.check "an iff read as its rule" (Test.fact \<^context> "iff_rule" "\<lbrakk>B; C\<rbrakk> \<Longrightarrow> A");
val _ = Test.check "the left side of an iff kept as it is"
  (Test.fact \<^context> "left_kept" "A \<longrightarrow> B");
val _ = Test.check "the left side kept in the rule of an iff"
  (Test.fact \<^context> "left_kept_rule"
    "\<lbrakk>\<And>x. ?P x; \<And>x. ?Q x\<rbrakk> \<Longrightarrow> \<forall>x. ?P x \<and> ?Q x");
val _ = Test.check "its conjuncts read as rules"
  (Test.fact \<^context> "iff_parts" "\<lbrakk>\<And>x. P x \<Longrightarrow> Q x; C; D\<rbrakk> \<Longrightarrow> A");
\<close>

text \<open>the definition of a concept whose last assumption is a conjunction: one premise for it\<close>

concept 'a pt = carrier :: "'a set" + one :: 'a
  + assumes one_in: "one \<in> carrier"
    and both: "carrier \<noteq> {} \<and> one = one"

lemmas pt_rule = pt_def[xOF]

ML \<open>
val _ = Test.check "a definition read as its rule, by the number of its assumptions"
  (Test.fact \<^context> "pt_rule"
    "\<lbrakk>concept ?\<S>; pt.one ?\<S> \<in> pt.carrier ?\<S>; pt.carrier ?\<S> \<noteq> {} \<and> pt.one ?\<S> = pt.one ?\<S>\<rbrakk> \<Longrightarrow> pt ?\<S>");
\<close>


section \<open>Concept facts\<close>

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
    and one_closed: "one \<in> carrier"
    and r_one: "x \<in> carrier \<Longrightarrow> mult x one = x"

lemma (in monoid) r_one' [simp]:
  "x \<in> monoid.carrier \<S> \<Longrightarrow> monoid.mult \<S> x (monoid.one \<S>) = x"
  sorry

concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
  + assumes l_inv: "x \<in> carrier \<Longrightarrow> mult (inv x) x = one"

lemma (in group) l_inv' [simp]:
  "x \<in> monoid.carrier (group.monoid \<S>) \<Longrightarrow>
    monoid.mult (group.monoid \<S>) (group.inv \<S> x) x = monoid.one (group.monoid \<S>)"
  sorry

concept_instance zint: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

concept_instance zg: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  by (auto simp: algebra_simps)

concept_instance (in monoid) sub: monoid
  where carrier = H (transparent)  mult = "monoid.mult \<S>" (transparent)  one = "monoid.one \<S>" (transparent)
  if closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult \<S> x y \<in> H"
    and one_in: "monoid.one \<S> \<in> H"
    and both: "H \<subseteq> monoid.carrier \<S> \<and> H \<noteq> {}"
  for H :: "'a set"
  sorry

lemma gz: "group zg" by concept_fact
lemma mz: "monoid zint" by concept_fact
lemma h3: "(3::int) \<in> monoid.carrier (group.monoid zg)" sorry
lemma h3': "(3::int) \<in> UNIV" by simp

consts P2 :: "'a monoid \<Rightarrow> 'b monoid \<Rightarrow> bool"
lemma two: "monoid M \<Longrightarrow> monoid N \<Longrightarrow> P2 M N" sorry

lemma twog: "monoid M \<Longrightarrow> group N \<Longrightarrow> P2 M (group.monoid N)" sorry
lemma p_left: "P 0 \<Longrightarrow> monoid M \<Longrightarrow> P2 M M" sorry

lemmas two_desc = two[xOF mz gz]
lemmas plain_left = p_left[xOF p0 mz]
lemmas by_descendant = monoid.r_one'[xOF gz]
lemmas by_of_concept = monoid.r_one'[of_concept "group zg"]
lemmas other_first = monoid.r_one'[xOF gz h3]
lemmas two_both = two[xOF gz mz]
lemmas two_second = two[xOF _ mz]
lemmas sub_rule = monoid.sub[xOF]

text \<open>an iff of another predicate with the instance term and the right side of the iff of the
  instance: any other iff, each conjunct a premise\<close>

consts Q_sub :: "'a monoid \<Rightarrow> bool"
lemma other_head:
  "Q_sub (monoid.sub M H) \<longleftrightarrow> monoid M \<and> (\<forall>x y. x \<in> H \<longrightarrow> y \<in> H \<longrightarrow> monoid.mult M x y \<in> H) \<and>
    monoid.one M \<in> H \<and> H \<subseteq> monoid.carrier M \<and> H \<noteq> {}"
  sorry
lemmas other_head_rule = other_head[xOF]

ML \<open>
val _ = Test.check "a fact of a descendant, the copy rewritten, the premise that became True dropped"
  (Test.fact \<^context> "by_descendant" "?x + 0 = ?x");
val _ = Test.check "the same theorem as of_concept" (Test.same \<^context> ("by_descendant", "by_of_concept"));
val _ = Test.check "another fact meets its premise as written; the result rewritten"
  (Test.fact \<^context> "other_first" "3 + 0 = 3");
val _ = Test.check "a fact in the rewritten form does not fit the premise as written"
  (Test.error_of \<^theory> "lemmas x = monoid.r_one'[xOF gz h3']" =
    "\"3 \<in> UNIV\" (line 1) cannot fill premise 2, which is \"?x \<in> carrier\<^bsub>?\<S>\<^esub>\"");
val _ = Test.check "two concept premises: the first by the copy, the second filled"
  (Test.fact \<^context> "two_both" "P2 (group.monoid zg) zint");
val _ = Test.check "two concept premises, the first skipped"
  (Test.fact \<^context> "two_second" "Xof_Test.monoid ?M \<Longrightarrow> P2 ?M zint");
val _ = Test.check "a fact of no descendant: the approved text"
  (String.isPrefix
    "\"Xof_Test.monoid zint\" (line 1) cannot fill the premise, which needs a fact of \"group\" or of a descendant of it"
    (Test.error_of \<^theory> "lemmas x = group.l_inv'[xOF mz]"));
val _ = Test.check "a fact of a descendant at the second concept premise"
  (Test.fact \<^context> "two_desc" "P2 zint (group.monoid zg)");
val _ = Test.check "a plain fact left of the copy moves it"
  (Test.fact \<^context> "plain_left" "P2 zint zint");
val _ = Test.check "a fact of no descendant at the second concept premise: the approved text"
  (String.isPrefix
    "\"Xof_Test.monoid zint\" (line 1) cannot fill the premise, which needs a fact of \"group\" or of a descendant of it"
    (Test.error_of \<^theory> "lemmas x = twog[xOF mz mz]"));
val _ = Test.check "the iff of an instance, by the premises of the instance"
  (Thm.nprems_of (the_single (Proof_Context.get_thms \<^context> "sub_rule")) = 4 andalso
    String.isSubstring "?H \<subseteq> monoid.carrier ?\<S> \<and> ?H \<noteq> {}"
      (Test.shown \<^context> (the_single (Proof_Context.get_thms \<^context> "sub_rule"))));
val _ = Test.check "another predicate on the right side of the iff of an instance: each conjunct"
  (Pattern.matches \<^theory>
    (HOLogic.dest_Trueprop (Thm.prop_of @{thm monoid.sub}) |> HOLogic.dest_eq |> #2,
     HOLogic.dest_Trueprop (Thm.prop_of @{thm other_head}) |> HOLogic.dest_eq |> #2) andalso
   Thm.nprems_of (the_single (Proof_Context.get_thms \<^context> "other_head_rule")) = 5);
\<close>

text \<open>in a proof: the other fact is assumed\<close>

lemma
  assumes h: "(5::int) \<in> monoid.carrier (group.monoid zg)"
  shows "5 + 0 = (5::int)"
  by (rule monoid.r_one'[xOF gz h])

text \<open>The premise is matched up to eta: a fact that writes the structure another way fills
  it, at a premise of a concept and at one of the predicate concept, and the rule keeps its own
  writing\<close>

concept 'a comm_monoid = "'a monoid"
consts Pz :: "int \<Rightarrow> bool"  R2 :: "'a monoid \<Rightarrow> 'b monoid \<Rightarrow> bool"
lemma cm_short: "comm_monoid (monoid.sub zint (Collect Pz))" sorry
lemma cm_long: "comm_monoid (monoid.sub zint {x. Pz x})" sorry
lemma m_short: "monoid (monoid.sub zint (Collect Pz))" sorry
lemma along: "monoid M \<Longrightarrow> monoid (monoid.sub zint {x. Fz x}) \<Longrightarrow> R2 M (monoid.sub zint {x. Fz x})"
  sorry
lemma base:
  "monoid M \<Longrightarrow> concept (monoid.sub zint {x. Fz x}) \<Longrightarrow> R2 M (monoid.sub zint {x. Fz x})"
  sorry
lemma rigid:
  "monoid M \<Longrightarrow> monoid (monoid.sub zint (Collect Pz)) \<Longrightarrow> R2 M (monoid.sub zint (Collect Pz))"
  sorry
lemma base_rigid:
  "monoid M \<Longrightarrow> concept (monoid.sub zint (Collect Pz)) \<Longrightarrow> R2 M (monoid.sub zint (Collect Pz))"
  sorry

lemmas along_short = along[xOF mz cm_short]
lemmas base_short = base[xOF mz m_short]
lemmas rigid_long = rigid[xOF mz cm_long]
lemmas base_rigid_long = base_rigid[xOF mz cm_long]

ML \<open>
val _ = Test.check "a fact of a descendant that writes the structure eta-short"
  (Test.fact \<^context> "along_short" "R2 zint (monoid.sub zint {x. Pz x})");
val _ = Test.check "a fact at a premise of the predicate concept that writes the structure eta-short"
  (Test.fact \<^context> "base_short" "R2 zint (monoid.sub zint {x. Pz x})");
val _ = Test.check "a fact of a descendant that writes the structure eta-long"
  (Test.fact \<^context> "rigid_long" "R2 zint (monoid.sub zint (Collect Pz))");
val _ =
  Test.check "a fact at a premise of the predicate concept that writes the structure eta-long"
    (Test.fact \<^context> "base_rigid_long" "R2 zint (monoid.sub zint (Collect Pz))");
\<close>


section \<open>A fact that as a whole is its premise, the hypotheses included\<close>

text \<open>it closes the premise, as the method \<open>fact\<close> closes a goal; filled as by OF, the hypotheses
  would be left to be proved from themselves\<close>

consts Md :: "nat \<Rightarrow> int monoid" Zm :: "int monoid \<Rightarrow> bool" Nice :: "int monoid \<Rightarrow> bool"

lemma pq: "P x \<Longrightarrow> Q x" sorry
lemma qp: "Q x \<Longrightarrow> P x" sorry
lemma q_any: "Q x" sorry
lemma q_if: "C \<Longrightarrow> Q x" sorry
lemma p_if: "C \<Longrightarrow> P x" sorry
lemma a_if: "C \<Longrightarrow> A" sorry
lemma ab: "A \<Longrightarrow> B" sorry
lemma all_b: "\<forall>x::nat. B" sorry
lemma p_step: "P n \<Longrightarrow> P (Suc n)" sorry
lemma md_if: "P n \<Longrightarrow> monoid (Md n)" sorry
lemma all_hyp: "(\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> A" sorry
lemma one_hyp: "(P n \<Longrightarrow> Q n) \<Longrightarrow> P (Suc n)" sorry
lemma two_hyp: "(\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> B \<Longrightarrow> (\<And>x. Q x \<Longrightarrow> P x) \<Longrightarrow> A" sorry
lemma md_hyp: "(\<And>n. P n \<Longrightarrow> monoid (Md n)) \<Longrightarrow> A" sorry
lemma chain: "(X \<Longrightarrow> Y) \<Longrightarrow> (Y \<Longrightarrow> Z) \<Longrightarrow> X \<longrightarrow> Z" sorry
lemma c_if: "D \<Longrightarrow> C" sorry
lemma about: "monoid M \<Longrightarrow> (Zm M \<Longrightarrow> A) \<Longrightarrow> Nice M" sorry
lemma zm_z: "Zm zint \<Longrightarrow> A" sorry
lemma zm_md: "Zm (Md 3) \<Longrightarrow> A" sorry
lemma then_imp: "(\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> A \<longrightarrow> B" sorry
lemma two_md_hyp: "monoid M \<Longrightarrow> (\<And>n. P n \<Longrightarrow> monoid (Md n)) \<Longrightarrow> Nice M" sorry
lemma same_hyps: "(\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> (\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> A" sorry

lemmas stated = all_hyp[xOF pq]
lemmas stated_no_all = one_hyp[xOF pq]
lemmas stated_by_vars = impI[xOF ab]
lemmas only_conclusion = all_hyp[xOF q_any]
lemmas only_conclusion_if = all_hyp[xOF q_if]
lemmas atomic_if = conjI[xOF ab _]
lemmas stated_and_resolved = two_hyp[xOF pq b p_if]
lemmas resolved_and_stated = two_hyp[xOF q_if b qp]
lemmas skipped_and_stated = two_hyp[xOF _ _ qp]
lemmas stated_one_by_one = two_hyp[xOF pq all_b qp]
lemmas stated_in_iff = iff2[xOF pq c]
lemmas stated_concept = md_hyp[xOF md_if]
lemmas concept_if = two[xOF mz md_if]
lemmas judged_last = nat_induct[xOF p0 p_step]
lemmas one_of_two = iffI[xOF ab a_if]
lemmas one_of_two_in_chain = chain[xOF ab c_if]
lemmas beside_concept = about[xOF mz zm_z]
lemmas beside_other_concept = about[xOF mz zm_md]
lemmas closed_then_conclusion = then_imp[xOF pq a]
lemmas second_concept = two_md_hyp[xOF mz md_if]
lemmas at_two_positions = same_hyps[xOF pq pq]
lemmas applied_variable = ballI[xOF spec]
lemmas applied_variable_closes = impI[xOF spec]
lemmas no_guess = nat_induct[xOF _ asm_rl]

lemma by_assumption:
  assumes h: "\<And>x. P x \<Longrightarrow> Q x"
  shows A
  by (rule all_hyp[xOF h])

ML \<open>
val _ = Test.check "a fact that states a premise with a quantifier and a hypothesis"
  (Test.fact \<^context> "stated" "A");
val _ = Test.check "a fact that states a premise with a hypothesis and no quantifier"
  (Test.fact \<^context> "stated_no_all" "P (Suc ?n)");
val _ = Test.check "a hypothesis that is a variable of the rule takes the premise of the fact"
  (Test.fact \<^context> "stated_by_vars" "A \<longrightarrow> B");
val _ = Test.check "a fact that states only the conclusion of its premise: as OF"
  (Test.fact \<^context> "only_conclusion" "A");
val _ = Test.check "a fact that states only the conclusion, under another condition: as OF"
  (Test.fact \<^context> "only_conclusion_if" "(\<And>x. P x \<Longrightarrow> C) \<Longrightarrow> A");
val _ = Test.check "a premise without hypotheses: as OF"
  (Test.fact \<^context> "atomic_if" "\<lbrakk>A; ?Q\<rbrakk> \<Longrightarrow> B \<and> ?Q");
val _ = Test.check "one fact states its premise, a later one only the conclusion"
  (Test.fact \<^context> "stated_and_resolved" "(\<And>x. Q x \<Longrightarrow> C) \<Longrightarrow> A");
val _ = Test.check "one fact states its premise, an earlier one only the conclusion"
  (Test.fact \<^context> "resolved_and_stated" "(\<And>x. P x \<Longrightarrow> C) \<Longrightarrow> A");
val _ = Test.check "positions skipped before a premise that its fact states"
  (Test.fact \<^context> "skipped_and_stated" "\<lbrakk>\<And>x. P x \<Longrightarrow> Q x; B\<rbrakk> \<Longrightarrow> A");
val _ = Test.check "facts that state their premises beside one that is read as a rule"
  (Test.fact \<^context> "stated_one_by_one" "A");
val _ = Test.check "a fact that states a conjunct of an iff"
  (Test.fact \<^context> "stated_in_iff" "D \<Longrightarrow> A");
val _ = Test.check "a concept fact that states a concept premise with a hypothesis"
  (Test.fact \<^context> "stated_concept" "A");
val _ = Test.check "a concept fact with a condition at a concept premise without hypotheses: as OF"
  (Test.fact \<^context> "concept_if" "P ?n \<Longrightarrow> P2 zint (Md ?n)");
val _ = Test.check "a fact that is its premise once another fact has instantiated the rule"
  (Test.fact \<^context> "judged_last" "P ?n");
val _ = Test.check "the same alone, where it is the premise in several ways: as OF"
  (Test.error_of \<^theory> "lemmas x = nat_induct[xOF _ p_step]" =
    "\"P ?n \<Longrightarrow> P (Suc ?n)\" (line 1) cannot fill premise 2, which is \"\<And>n. ?P n \<Longrightarrow> ?P (Suc n)\"");
val _ = Test.check "two facts of which one is its premise once the other's conclusion is in"
  (Test.fact \<^context> "one_of_two" "(B \<Longrightarrow> C) \<Longrightarrow> A = B");
val _ = Test.check "the same, where the premise closed instantiates the conclusion"
  (Test.fact \<^context> "one_of_two_in_chain" "(B \<Longrightarrow> D) \<Longrightarrow> A \<longrightarrow> C");
val _ = Test.check "a premise closed beside a concept fact about the same structure"
  (Test.fact \<^context> "beside_concept" "Nice zint");
val _ = Test.check "a premise closed would leave none for the concept fact: as OF"
  (Test.fact \<^context> "beside_other_concept" "(Zm zint \<Longrightarrow> Zm (Md 3)) \<Longrightarrow> Nice zint");
val _ = Test.check "a premise closed, then the conclusion read as a rule"
  (Test.fact \<^context> "closed_then_conclusion" "B");
val _ = Test.check "a concept fact that closes the second concept premise"
  (Test.fact \<^context> "second_concept" "Nice zint");
val _ = Test.check "one fact at two positions" (Test.fact \<^context> "at_two_positions" "A");
val _ = Test.check "a fact that closes nothing, its conclusion a variable applied: as OF"
  (Test.fact \<^context> "applied_variable"
      "(\<And>x. x \<in> ?A \<Longrightarrow> \<forall>xa. ?P x xa) \<Longrightarrow> \<forall>x\<in>?A. ?P x (?x x)");
val _ = Test.check "such a fact that closes its premise"
  (Test.fact \<^context> "applied_variable_closes" "(\<forall>x. ?P x) \<longrightarrow> ?P ?x");
val _ = Test.check "a fact that would close its premise only by a guess: as OF"
  (Test.fact \<^context> "no_guess"
    "\<lbrakk>?P 0; \<And>n. ?P n \<Longrightarrow> ?P (Suc n)\<rbrakk> \<Longrightarrow> ?P ?n");
\<close>


section \<open>Case tags\<close>

text \<open>kept as of keeps them: a consumed premise filled lowers what is consumed by one, the
  premises of its fact are consumed; a case premise filled loses its case, the premises of its
  fact are named ""\<close>

ML \<open>
(*what the theorem of this name consumes, and its cases with the names of their hypotheses,
  NONE where it names none*)
fun cases_of ctxt name =
  let
    val th = the_single (Proof_Context.get_thms ctxt name);
    val cases =
      if AList.defined (op =) (Thm.get_tags th) "case_names"
      then SOME (map #1 (#1 (Rule_Cases.get th))) else NONE;
    val _ =
      Test.out ("  " ^ name ^ ": consumes " ^ string_of_int (Rule_Cases.get_consumes th) ^
        ", cases " ^ \<^make_string> cases);
  in (Rule_Cases.get_consumes th, cases) end;
\<close>

consts Sc :: "nat set" pc :: "nat \<Rightarrow> bool" pz :: "'a \<Rightarrow> bool"

lemma tb [consumes 1, case_names yes [hy] no [hn]]:
  "x \<in> Sc \<Longrightarrow> (pc x \<Longrightarrow> R) \<Longrightarrow> (\<not> pc x \<Longrightarrow> R) \<Longrightarrow> R" sorry
lemma s0: "0 \<in> Sc" sorry
lemma ds0: "D \<Longrightarrow> 0 \<in> Sc" sorry
lemma all_sc: "\<forall>x. x \<in> Sc" sorry
lemma cb: "C \<Longrightarrow> B" sorry
lemma cdb: "C \<Longrightarrow> D \<Longrightarrow> B" sorry
lemma tagged_all [consumes 1, case_names one]: "A \<Longrightarrow> \<forall>x. P x \<longrightarrow> Q x" sorry
lemma tc [consumes 1]:
  "x \<in> Sc \<Longrightarrow> (pc x \<Longrightarrow> R) \<Longrightarrow> (\<not> pc x \<Longrightarrow> R) \<Longrightarrow> R" sorry
lemma tf [consumes 1, case_names yes]:
  "x \<in> Sc \<Longrightarrow> (pc x \<Longrightarrow> R) \<Longrightarrow> (\<not> pc x \<Longrightarrow> R) \<Longrightarrow> R" sorry
lemma tcc [consumes 1, case_names yes no, case_conclusion yes a1 a2]:
  "x \<in> Sc \<Longrightarrow> (pc x \<Longrightarrow> R) \<Longrightarrow> (\<not> pc x \<Longrightarrow> R) \<Longrightarrow> R" sorry

lemmas tb_major = tb[xOF s0]
lemmas tb_major_prem = tb[xOF ds0]
lemmas tb_by_rule = tb[xOF all_sc]
lemmas tb_case = tb[xOF _ b]
lemmas tb_case_prem = tb[xOF _ cb]
lemmas tb_last_case = tb[xOF _ _ b]
lemmas tagged_all_read = tagged_all[xOF a p0]
lemmas tb_both_cases = tb[xOF _ cb b]
lemmas tb_left_moves = tb[xOF s0 cb]
lemmas tb_two_prems = tb[xOF s0 cdb]
lemmas tb_one_by_one = tb[xOF all_sc cb]
lemmas tc_major = tc[xOF s0]
lemmas tf_case = tf[xOF _ b]
lemmas tf_unnamed = tf[xOF _ _ cb]
lemmas tcc_major = tcc[xOF s0]

ML \<open>
val _ = Test.check "a consumed premise filled: one fewer consumed, the cases kept"
  (cases_of \<^context> "tb_major" = (0, SOME [("yes", ["hy"]), ("no", ["hn"])]));
val _ = Test.check "a consumed premise filled by a fact with a premise: that premise consumed"
  (cases_of \<^context> "tb_major_prem" = (1, SOME [("yes", ["hy"]), ("no", ["hn"])]));
val _ = Test.check "a consumed premise filled by a fact read as a rule"
  (cases_of \<^context> "tb_by_rule" = (0, SOME [("yes", ["hy"]), ("no", ["hn"])]));
val _ = Test.check "a case premise filled: its case gone"
  (cases_of \<^context> "tb_case" = (1, SOME [("no", ["hn"])]));
val _ = Test.check "a case premise filled by a fact with a premise: that premise named \"\""
  (cases_of \<^context> "tb_case_prem" = (1, SOME [("", []), ("no", ["hn"])]));
val _ = Test.check "the last case premise filled"
  (cases_of \<^context> "tb_last_case" = (1, SOME [("yes", ["hy"])]));
val _ = Test.check "a rule without case tags gets none" (cases_of \<^context> "skip_second" = (0, NONE));
val _ = Test.check "the conclusion read as a rule: no premises, no case tags"
  (Test.fact \<^context> "tagged_all_read" "Q 0" andalso
    cases_of \<^context> "tagged_all_read" = (0, NONE));
val _ = Test.check "both case premises filled, the first by a fact with a premise: no case"
  (cases_of \<^context> "tb_both_cases" = (1, SOME []));
val _ = Test.check "a consumed premise and a case premise filled at once"
  (cases_of \<^context> "tb_left_moves" = (0, SOME [("", []), ("no", ["hn"])]));
val _ = Test.check "a case premise filled by a fact with two premises"
  (cases_of \<^context> "tb_two_prems" = (0, SOME [("", []), ("", []), ("no", ["hn"])]));
val _ = Test.check "two premises filled one by one, the fact of the first read as a rule"
  (cases_of \<^context> "tb_one_by_one" = (0, SOME [("", []), ("no", ["hn"])]));
val _ = Test.check "a count without case names" (cases_of \<^context> "tc_major" = (0, NONE));
val _ = Test.check "fewer names than cases: the named one filled"
  (cases_of \<^context> "tf_case" = (1, SOME []));
val _ = Test.check "fewer names than cases: an unnamed one filled"
  (cases_of \<^context> "tf_unnamed" = (1, SOME [("yes", [])]));
val _ = Test.check "the conclusions of a case kept"
  (cases_of \<^context> "tcc_major" = (0, SOME [("yes", []), ("no", [])]) andalso
    map #2 (#1 (Rule_Cases.get (the_single (Proof_Context.get_thms \<^context> "tcc_major")))) =
      [["a1", "a2"], []]);
\<close>

text \<open>a premise closed by a fact that states it: nothing in its place, so a consumed one is no more
  consumed, and a case premise loses its case\<close>

lemma th [consumes 1, case_names yes [hy] no [hn]]:
  "(\<And>y. P y \<Longrightarrow> y \<in> Sc) \<Longrightarrow> (pc x \<Longrightarrow> R) \<Longrightarrow> (\<not> pc x \<Longrightarrow> R) \<Longrightarrow> R" sorry
lemma p_sc: "P y \<Longrightarrow> y \<in> Sc" sorry
lemma pc_a: "pc y \<Longrightarrow> A" sorry

lemmas th_major = th[xOF p_sc]
lemmas tb_stated = tb[xOF _ pc_a]
lemmas th_both = th[xOF p_sc pc_a]

ML \<open>
val _ = Test.check "a consumed premise that its fact states: one fewer consumed, the cases kept"
  (Test.fact \<^context> "th_major" "\<lbrakk>pc ?x \<Longrightarrow> ?R; \<not> pc ?x \<Longrightarrow> ?R\<rbrakk> \<Longrightarrow> ?R" andalso
    cases_of \<^context> "th_major" = (0, SOME [("yes", ["hy"]), ("no", ["hn"])]));
val _ = Test.check "a case premise that its fact states: its case gone"
  (Test.fact \<^context> "tb_stated" "\<lbrakk>?x \<in> Sc; \<not> pc ?x \<Longrightarrow> A\<rbrakk> \<Longrightarrow> A" andalso
    cases_of \<^context> "tb_stated" = (1, SOME [("no", ["hn"])]));
val _ = Test.check "a consumed premise and a case premise that their facts state"
  (Test.fact \<^context> "th_both" "(\<not> pc ?x \<Longrightarrow> A) \<Longrightarrow> A" andalso
    cases_of \<^context> "th_both" = (0, SOME [("no", ["hn"])]));
\<close>

text \<open>the cases of the rule filled, in a proof\<close>

lemma "A"
proof (cases rule: tb[xOF s0])
  case yes
  from \<open>pc 0\<close> show ?thesis sorry
next
  case no
  from \<open>\<not> pc 0\<close> show ?thesis sorry
qed

lemma "B"
  using s0
proof (cases rule: tb[xOF _ cb])
  show "pc 0 \<Longrightarrow> C" sorry
next
  case no
  then show ?thesis sorry
qed

text \<open>concept premises: the first by the copy, a second along parent edges, a plain one
  consumed\<close>

lemma two_cases [case_names yes no]:
  "monoid M \<Longrightarrow> monoid N \<Longrightarrow> (P2 M N \<Longrightarrow> R) \<Longrightarrow> (\<not> P2 M N \<Longrightarrow> R) \<Longrightarrow> R"
  sorry

lemma two_mc [consumes 1, case_names yes no]:
  "monoid M \<Longrightarrow> monoid N \<Longrightarrow> x \<in> Sc \<Longrightarrow> (P2 M N \<Longrightarrow> R) \<Longrightarrow> (\<not> P2 M N \<Longrightarrow> R) \<Longrightarrow> R"
  sorry

lemma mz_if: "A \<Longrightarrow> monoid zint" sorry

lemma (in monoid) mc [consumes 1, case_names yes no]:
  "x \<in> carrier \<Longrightarrow> (pz x \<Longrightarrow> R) \<Longrightarrow> (\<not> pz x \<Longrightarrow> R) \<Longrightarrow> R"
  sorry

lemmas two_cases_both = two_cases[xOF gz mz]
lemmas two_cases_prem = two_cases[xOF mz mz_if]
lemmas two_mc_concepts = two_mc[xOF gz mz]
lemmas two_mc_all = two_mc[xOF gz mz s0]
lemmas mc_concept = monoid.mc[xOF gz]
lemmas mc_both = monoid.mc[xOF gz h3]

ML \<open>
val _ = Test.check "two concept premises in front, cases named, no count stored"
  (cases_of \<^context> "two_cases" = (0, SOME [("yes", []), ("no", [])]));
val _ = Test.check "both concept premises filled, the second along parent edges"
  (cases_of \<^context> "two_cases_both" = (0, SOME [("yes", []), ("no", [])]));
val _ = Test.check "no count stored, a premise in front by a fact: the count stored"
  (cases_of \<^context> "two_cases_prem" = (1, SOME [("yes", []), ("no", [])]));
val _ = Test.check "two concept premises and an own one counted"
  (cases_of \<^context> "two_mc" = (3, SOME [("yes", []), ("no", [])]));
val _ = Test.check "both concept premises filled, the count lowered by two"
  (cases_of \<^context> "two_mc_concepts" = (1, SOME [("yes", []), ("no", [])]));
val _ = Test.check "all consumed premises filled"
  (cases_of \<^context> "two_mc_all" = (0, SOME [("yes", []), ("no", [])]));
val _ = Test.check "a rule of a concept, its concept premise counted"
  (cases_of \<^context> "monoid.mc" = (2, SOME [("yes", []), ("no", [])]));
val _ = Test.check "its concept premise filled by the copy, which prunes the premise become True"
  (Test.fact \<^context> "mc_concept" "\<lbrakk>pz ?x \<Longrightarrow> ?R; \<not> pz ?x \<Longrightarrow> ?R\<rbrakk> \<Longrightarrow> ?R" andalso
    cases_of \<^context> "mc_concept" = (0, SOME [("yes", []), ("no", [])]));
val _ = Test.check "the concept premise and a consumed own premise filled"
  (cases_of \<^context> "mc_both" = (0, SOME [("yes", []), ("no", [])]));
\<close>

ML \<open>Test.finish ()\<close>

end
