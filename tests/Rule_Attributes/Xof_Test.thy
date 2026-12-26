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

ML \<open>Test.finish ()\<close>

end
