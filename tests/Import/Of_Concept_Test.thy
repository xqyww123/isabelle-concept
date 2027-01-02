(*test of r[of_concept _] as automatic reasoning on the rule's first concept premise (concept E,
  2027-01-01)*)
theory Of_Concept_Test
  imports Concept.Concept
begin

text \<open>Design E 10.5 (approved 2027-01-01): the steps 0 to 3, facts at hand, the block's rule, the
  four kinds of instance context, recording, and the failure text of 10.6, with no warning at the
  goal limit; and of_concept_copy on a premise under a quantifier or with premises of its own,
  with the case tags and r[xOF th] beside r[of_concept "P"].  The cases are those of zone E's
  decision, its review, the check of that premise and the review of the change
  (ai-artifacts/concept_E_import/of_concept_bare_20261231, rsn/, impl/review/), with stock where
  for Minilang's xwhere, and whereN, stock where that keeps the name of the rule, for a variant of
  xwhere that keeps it.  Every case is written to of_concept_test.out in this directory; the check
  at the end fails the theory where a case is wrong.\<close>

ML_file "../thread_messages.ML"

ML \<open>
structure Test =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "of_concept_test.out");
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

(*a theorem with its hypotheses and its name*)
fun shown ctxt th =
  shown_term ctxt (Thm.prop_of th) ^
  (case Thm.hyps_of th of [] => "" | hyps => "   [hyps " ^ commas (map (shown_term ctxt) hyps) ^ "]") ^
  (if Thm.has_name_hint th then "   [name " ^ Thm_Name.print (Thm.get_name_hint th) ^ "]" else "");

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

fun clean msg = XML.content_of (YXML.parse_body (Protocol_Message.clean_output msg));

(*the theorems of a fact text, as a proof text reads it*)
fun read_thms ctxt text =
  let
    val toks =
      Token.explode (Thy_Header.get_keywords' ctxt) Position.none text |> filter Token.is_proper;
    val (fact, _) = (Parse.thm --| Scan.ahead Parse.eof) (toks @ [Token.eof]);
  in Attrib.eval_thms ctxt [fact] end;

(*what a fact text gives: its theorems, or its error*)
fun result ctxt text =
  (case Exn.result (fn () => read_thms ctxt text) () of
    Exn.Res ths => space_implode "  ///  " (map (shown ctxt) ths)
  | Exn.Exn (ERROR msg) => "ERROR " ^ clean msg
  | Exn.Exn exn =>
      if Exn.is_interrupt exn then Exn.reraise exn
      else "EXCEPTION " ^ clean (Runtime.exn_message exn));

(*the fact text gives this*)
fun gives ctxt label text expected =
  let val r = result ctxt text
  in out ("  " ^ text ^ "\n    " ^ r); check label (r = expected) end;

(*the same, with these warnings printed*)
fun warned ctxt label text expected warnings =
  let val (r, ws) = Thread_Messages.warnings (fn () => result ctxt text) in
    out ("  " ^ text ^ "\n    " ^ r);
    List.app (fn w => out ("    warning: " ^ w)) ws;
    check label (r = expected andalso ws = warnings)
  end;

(*whether the two fact texts, each giving one theorem, give the same one, with the same
  hypotheses; NONE where one does not give one theorem*)
fun equal ctxt a b =
  try (apply2 (the_single o read_thms ctxt)) (a, b) |> Option.map (fn (x, y) =>
    Thm.eq_thm_prop (x, y) andalso eq_set (op aconv) (Thm.hyps_of x, Thm.hyps_of y));

(*the two fact texts give one theorem, with the same hypotheses*)
fun same ctxt label a b = (out ("  " ^ a ^ " = " ^ b); check label (equal ctxt a b = SOME true));

(*the two fact texts give one theorem each, not the same*)
fun differ ctxt label a b =
  (out ("  " ^ a ^ " <> " ^ b); check label (equal ctxt a b = SOME false));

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

fun fails thy label text expected = check label (error_of thy text = expected);

(*the use of the rule of the concept by these base names at the structure term is recorded*)
fun used ctxt label (concept, rule) s expected =
  let
    val qualified = Long_Name.qualify (Context.theory_base_name (Proof_Context.theory_of ctxt));
    val place = {rule = (qualified (concept ^ "." ^ rule), 0), concept = qualified concept, term = s};
    val u = Concept_Import_Cache.is_used ctxt place;
  in out ("  used: " ^ Value.print_bool u); check label (u = expected) end;

(*the fact text, its use recorded or not*)
fun recorded ctxt label text expected (concept, rule) s expected_use =
  (Concept_Import_Cache.reset ();
   gives ctxt label text expected;
   used ctxt (label ^ ": recorded") (concept, rule) s expected_use);

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("of_concept_test: " ^ commas (rev (! failures))));

end
\<close>

text \<open>stock where, with the name of the rule kept, as an attribute before of_concept may keep it\<close>

attribute_setup whereN =
  \<open>Scan.lift
    (Parse.and_list1
      (Parse.position Args.var -- (Args.$$$ "=" |-- Parse.!!! Parse.embedded_inner_syntax)) --
      Parse.for_fixes) >>
    (fn (insts, fixes) => Thm.rule_attribute [] (fn context => fn thm =>
      Rule_Insts.where_rule (Context.proof_of context) insts fixes thm
      |> Concept_Package.save_hint thm))\<close>


section \<open>The world\<close>

consts good :: "'a \<Rightarrow> bool"

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

lemma (in monoid) l_one: "monoid.mult \<S> (monoid.one \<S>) x = x"
  sorry
lemma (in monoid) r_one: "x \<in> monoid.carrier \<S> \<Longrightarrow> monoid.mult \<S> x (monoid.one \<S>) = x"
  sorry
lemma (in monoid) closed:
  "x \<in> monoid.carrier \<S> \<Longrightarrow> y \<in> monoid.carrier \<S> \<Longrightarrow>
    monoid.mult \<S> x y \<in> monoid.carrier \<S>"
  sorry
lemma (in monoid) named_one [simp]: "monoid.mult \<S> x x = monoid.one \<S>"
  sorry
lemma (in monoid) plain: "good \<S> \<Longrightarrow> good (0::nat)"
  sorry
lemma (in monoid) tg [consumes 1, case_names base step]:
  "good x \<Longrightarrow> (good (monoid.one \<S>) \<Longrightarrow> P) \<Longrightarrow> (\<And>y. good (monoid.mult \<S> y y) \<Longrightarrow> P) \<Longrightarrow> P"
  sorry

concept_instance (in monoid) sub: monoid
  where carrier = H (transparent)  mult = "monoid.mult \<S>" (transparent)
    one = "monoid.one \<S>" (transparent)
  if h: "H \<subseteq> monoid.carrier \<S>"
  for H :: "'a set"
  sorry

definition f :: "int \<Rightarrow> int \<Rightarrow> int" where "f x y = x + y + 1"
definition e :: int where "e = -1"
definition g :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "g n x y = (x + y) mod n"
definition app :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where "app xs ys = xs @ ys"
definition h :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "h n x y = (x + y) mod n"

concept_instance zf: monoid
  where carrier = UNIV (transparent)  mult = f (transparent)  one = e (transparent)
  sorry

concept_instance md: monoid
  where carrier = "{0..<n}" (transparent)  mult = "g n" (transparent)  one = "0" (transparent)
  for n :: nat
  sorry

concept_instance cnd: monoid
  where carrier = "{..<n}" (transparent)  mult = "h n" (transparent)  one = "0" (transparent)
  if pos: "0 < n"
  for n :: nat
  sorry

concept_instance lst: monoid
  where carrier = "UNIV :: 'a list set" (transparent)  mult = app (transparent)
    one = "[]" (transparent)
  sorry

consts cm :: "int monoid"

lemma cm_one [concept_import_simp]: "monoid.one cm = e"
  sorry

text \<open>a second concept on the major chain, a view, a registered entailment\<close>

concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
  + assumes l_inv_ax: "mult (inv x) x = one"

lemma (in group) l_inv:
  "monoid.mult (group.monoid \<S>) (group.inv \<S> x) x = monoid.one (group.monoid \<S>)"
  sorry

concept 'a ring = "'a monoid" + add: "'a group" where carrier = carrier

concept 'a fing = "'a group" + assumes fin: "finite carrier"
concept 'a cgroup = "'a group" + assumes comm: "mult x y = mult y x"

lemma cc [concept_intro]: "fing G \<Longrightarrow> cgroup G"
  sorry

lemma (in cgroup) comm':
  "monoid.mult (group.monoid \<S>) x y = monoid.mult (group.monoid \<S>) y x"
  sorry

definition ng :: "int \<Rightarrow> int" where "ng x = - x - 2"

concept_instance zg: group
  where carrier = UNIV (transparent)  mult = f (transparent)  one = e (transparent)
    inv = ng (transparent)
  sorry

text \<open>a structure of which nothing is known\<close>

consts cm2 :: "int monoid"

text \<open>a view whose concept is not on the major chain, and an instance of it\<close>

concept 'a gp = carrier :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + unit :: 'a
lemma (in gp) gp_l: "gp.op \<S> (gp.unit \<S>) x = x" sorry
concept 'a rg = "'a monoid" + ad: "'a gp" where carrier = carrier

concept_instance zrg: rg
  where carrier = "UNIV :: int set" (transparent)  mult = f (transparent)  one = e (transparent)
    ad.op = "(+)" (transparent)  ad.unit = "0" (transparent)
  sorry

consts pm :: "'a monoid"


section \<open>At the level of a theory\<close>

text \<open>No fact of a block or instance context and no fact at hand: a determined premise is proved
  by the search as by of_concept "P"; a premise with a variable that gets no value fails with the
  attribute's text\<close>

ML \<open>
val ctxt = \<^context>;
val _ = Test.gives ctxt "T1 where S = zf, of_concept (bare)" "monoid.l_one[where \<S> = zf, of_concept]"
  "f e ?x = ?x";
val _ = Test.gives ctxt "T2 where S = zf, of_concept _" "monoid.l_one[where \<S> = zf, of_concept _]"
  "f e ?x = ?x";
val _ = Test.same ctxt "T2s as of_concept \"monoid zf\""
  "monoid.l_one[where \<S> = zf, of_concept _]" "monoid.l_one[of_concept \"monoid zf\"]";
val _ = Test.gives ctxt "T3 of zf, of_concept _" "monoid.l_one[of zf, of_concept _]" "f e ?x = ?x";
val _ = Test.gives ctxt "T4 a variable, nothing at hand" "monoid.l_one[of_concept _]"
  "ERROR concept_fact could not prove \"Of_Concept_Test.monoid ?\<S>\"";
val _ = Test.gives ctxt "T4b the same, bare" "monoid.l_one[of_concept]"
  "ERROR concept_fact could not prove \"Of_Concept_Test.monoid ?\<S>\"";
val _ = Test.gives ctxt "T5 md 5" "monoid.r_one[where \<S> = \"md 5\", of_concept _]"
  "?x \<in> {0..<5} \<Longrightarrow> g 5 ?x 0 = ?x";
val _ = Test.same ctxt "T5s as of_concept \"monoid (md 5)\""
  "monoid.r_one[where \<S> = \"md 5\", of_concept _]" "monoid.r_one[of_concept \"monoid (md 5)\"]";
val _ = Test.gives ctxt "T6 cnd 3" "monoid.r_one[where \<S> = \"cnd 3\", of_concept _]"
  "?x \<in> {..<3} \<Longrightarrow> h 3 ?x 0 = ?x";
val _ = Test.same ctxt "T6s as of_concept \"monoid (cnd 3)\""
  "monoid.r_one[where \<S> = \"cnd 3\", of_concept _]" "monoid.r_one[of_concept \"monoid (cnd 3)\"]";
val _ = Test.gives ctxt "T7 cnd n for n: the condition left"
  "monoid.r_one[where \<S> = \"cnd n\" for n, of_concept _]"
  "\<lbrakk>0 < ?n; ?x \<in> {..<?n}\<rbrakk> \<Longrightarrow> h ?n ?x 0 = ?x";
val _ = Test.gives ctxt "T7r of_concept \"monoid (cnd ?n)\"" "monoid.r_one[of_concept \"monoid (cnd ?n)\"]"
  "\<lbrakk>0 < ?n; ?x \<in> {..<?n}\<rbrakk> \<Longrightarrow> h ?n ?x 0 = ?x   [name Of_Concept_Test.monoid.r_one]";
val _ = Test.gives ctxt "T8 lst, a type variable alone: the general copy" "monoid.l_one[where \<S> = lst, of_concept _]"
  "app [] ?x = ?x";
val _ = Test.gives ctxt "T9 md ?k: the search proves it for every k"
  "monoid.r_one[where \<S> = \"md k\" for k, of_concept _]" "?x \<in> {0..<?k} \<Longrightarrow> g ?k ?x 0 = ?x";
val _ = Test.gives ctxt "T9r of_concept \"monoid (md ?k)\"" "monoid.r_one[of_concept \"monoid (md ?k)\"]"
  "?x \<in> {0..<?k} \<Longrightarrow> g ?k ?x 0 = ?x   [name Of_Concept_Test.monoid.r_one]";
val _ = Test.gives ctxt "T10 step 0: no concept premise" "refl[of_concept _]" "?t = ?t   [name HOL.refl]";
val _ = Test.gives ctxt "T11 a structure of which nothing is known"
  "monoid.l_one[where \<S> = cm2, of_concept _]"
  "ERROR concept_fact could not prove \"Of_Concept_Test.monoid cm2\"";
val _ = Test.gives ctxt "T11r of_concept \"monoid cm2\"" "monoid.l_one[of_concept \"monoid cm2\"]"
  "ERROR concept_fact could not prove \"Of_Concept_Test.monoid cm2\"";
val _ = Test.gives ctxt "T12 a rule of group at zg" "group.l_inv[where \<S> = zg, of_concept _]"
  "f (ng ?x) ?x = e";
val _ = Test.gives ctxt "T13 a rule of monoid at group.monoid zg"
  "monoid.l_one[where \<S> = \"group.monoid zg\", of_concept _]" "f e ?x = ?x";
val _ = Test.gives ctxt "T14 a destruction lemma, nothing at hand" "monoid.sub.h[of_concept _]"
  "ERROR concept_fact could not prove \"concept (sub\<^bsub>?\<S>\<^esub> ?H)\"";
val _ = Test.gives ctxt "T14r of_concept \"concept (monoid.sub ?S ?H)\""
  "monoid.sub.h[of_concept \"concept (monoid.sub ?S ?H)\"]"
  "ERROR concept_fact could not prove \"concept (sub\<^bsub>?S\<^esub> ?H)\"";
val _ = Test.gives ctxt "T16 two attributes after"
  "monoid.r_one[where \<S> = zf, of_concept _, where x = \"3::int\"]" "f 3 e = 3";
val _ = Test.gives ctxt "T17 of_concept _ on what of_concept _ gave"
  "monoid.l_one[where \<S> = zf, of_concept _, of_concept _]" "f e ?x = ?x";
\<close>

text \<open>the failure points at the attribute's name, which is on line 2, in both writings\<close>

ML \<open>
val _ = Test.fails \<^theory> "F1 the failure points at the attribute's name"
  "thm monoid.l_one[\nof_concept _]"
  "concept_fact could not prove \"Of_Concept_Test.monoid ?\<S>\" (line 2)";
val _ = Test.fails \<^theory> "F2 the same, bare" "thm monoid.l_one[\nof_concept]"
  "concept_fact could not prove \"Of_Concept_Test.monoid ?\<S>\" (line 2)";
val _ = Test.fails \<^theory> "F3 a determined premise" "thm monoid.l_one[where \<S> = cm2,\nof_concept _]"
  "concept_fact could not prove \"Of_Concept_Test.monoid cm2\" (line 2)";
\<close>

text \<open>in commands\<close>

thm monoid.l_one[where \<S> = zf, of_concept _]
lemmas l_one_zf = monoid.l_one[where \<S> = zf, of_concept _]
declare monoid.r_one[where \<S> = zf, of_concept _, simp]
lemma "f x e = x"
  by simp

ML \<open>val _ = Test.gives \<^context> "E4 lemmas l_one_zf" "l_one_zf" "f e ?x = ?x   [name Of_Concept_Test.l_one_zf]"\<close>


section \<open>Two concept premises\<close>

lemma two: "monoid A \<Longrightarrow> monoid B \<Longrightarrow> good A \<Longrightarrow> good B"
  sorry

ML \<open>
val ctxt = \<^context>;
val _ = Test.gives ctxt "E3 two concept premises, nothing at hand" "two[of_concept _]"
  "ERROR concept_fact could not prove \"Of_Concept_Test.monoid ?A\"";
val _ = Test.gives ctxt "E3b the first determined" "two[where A = zf, of_concept _]"
  "\<lbrakk>Of_Concept_Test.monoid ?B; good zf\<rbrakk> \<Longrightarrow> good ?B";
val _ = Test.gives ctxt "E3c both determined, twice"
  "two[where A = zf and B = \"md 5\", of_concept _, of_concept _]" "good zf \<Longrightarrow> good (md 5)";
\<close>


section \<open>A premise under a quantifier or with premises of its own\<close>

text \<open>The copy function makes nothing there: the theorem of the premise is composed with it, its
  conditions kept as premises in the place of the premise, else resolved with it as by OF.
  r[of_concept _] and r[of_concept "P"] take one path, so they give one theorem.  r[xOF th], th
  the theorem of P, gives it too (design E 10.1), except where th is conditions \<Longrightarrow> P and P has
  premises of its own: xOF fills the premise with th as OF does (zone A, 2027-01-02)\<close>

lemma hh: "(\<And>x. good x \<Longrightarrow> monoid (cnd x)) \<Longrightarrow> good (0::nat)"
  sorry
lemma hh2: "(\<And>x. good x \<Longrightarrow> monoid (cnd (n + x))) \<Longrightarrow> good n"
  sorry
lemma hp: "(\<And>x. 0 < x \<Longrightarrow> monoid (cnd x)) \<Longrightarrow> good (0::nat)"
  sorry
lemma hm: "(\<And>x. good x \<Longrightarrow> monoid (md x)) \<Longrightarrow> good (0::nat)"
  sorry
lemma hq: "(good k \<Longrightarrow> monoid (cnd k)) \<Longrightarrow> good (k::nat)"
  sorry
lemma hr: "monoid (md 5) \<Longrightarrow> good (0::nat)"
  sorry

ML \<open>
val ctxt = \<^context>;
val _ = Test.gives ctxt "E1 a premise under a quantifier and a premise, no variable" "hh[of_concept _]"
  "(\<And>x. good x \<Longrightarrow> 0 < x) \<Longrightarrow> good 0";
val _ = Test.same ctxt "E1r = E1" "hh[of_concept _]"
  "hh[of_concept \"\<And>x. good x \<Longrightarrow> monoid (cnd x)\"]";
(*intended: xOF fills a conditional fact as OF does (zone A, 2027-01-02)*)
val _ = Test.differ ctxt "E1x xOF differs from E1r"
  "hh[of_concept \"\<And>x. good x \<Longrightarrow> monoid (cnd x)\"]"
  "hh[xOF [[concept_fact \"\<And>x. good x \<Longrightarrow> monoid (cnd x)\"]]]";
val _ = Test.gives ctxt "X1 the premise's conclusion written" "hh[of_concept \"monoid (cnd ?x)\"]"
  "(\<And>x. good x \<Longrightarrow> 0 < x) \<Longrightarrow> good 0";
val _ = Test.same ctxt "X1x as xOF" "hh[of_concept \"monoid (cnd ?x)\"]"
  "hh[xOF [[concept_fact \"monoid (cnd ?x)\"]]]";
val _ = Test.gives ctxt "E2 the same with a variable" "hh2[of_concept _]"
  "(\<And>x. good x \<Longrightarrow> 0 < ?n + x) \<Longrightarrow> good ?n";
val _ = Test.same ctxt "E2r = E2" "hh2[of_concept _]"
  "hh2[of_concept \"\<And>x. good x \<Longrightarrow> monoid (cnd (?n + x))\"]";
(*intended: xOF fills a conditional fact as OF does (zone A, 2027-01-02)*)
val _ = Test.differ ctxt "E2x xOF differs from E2r"
  "hh2[of_concept \"\<And>x. good x \<Longrightarrow> monoid (cnd (?n + x))\"]"
  "hh2[xOF [[concept_fact \"\<And>x. good x \<Longrightarrow> monoid (cnd (?n + x))\"]]]";
val _ = Test.gives ctxt "X2 the premise's conclusion written, with a variable"
  "hh2[of_concept \"monoid (cnd (?n + ?x))\"]" "(\<And>x. good x \<Longrightarrow> 0 < ?n + x) \<Longrightarrow> good ?n";
val _ = Test.same ctxt "X2x as xOF" "hh2[of_concept \"monoid (cnd (?n + ?x))\"]"
  "hh2[xOF [[concept_fact \"monoid (cnd (?n + ?x))\"]]]";
val _ = Test.gives ctxt "X3 the premise's premise closes the condition"
  "hp[of_concept \"\<And>x. 0 < x \<Longrightarrow> monoid (cnd x)\"]" "good 0";
val _ = Test.same ctxt "X3b = X3" "hp[of_concept _]" "hp[of_concept \"\<And>x. 0 < x \<Longrightarrow> monoid (cnd x)\"]";
val _ = Test.same ctxt "X3x as xOF" "hp[of_concept \"\<And>x. 0 < x \<Longrightarrow> monoid (cnd x)\"]"
  "hp[xOF [[concept_fact \"\<And>x. 0 < x \<Longrightarrow> monoid (cnd x)\"]]]";
val _ = Test.gives ctxt "X4 no condition" "hm[of_concept \"\<And>x. good x \<Longrightarrow> monoid (md x)\"]"
  "good 0";
val _ = Test.same ctxt "X4b = X4" "hm[of_concept _]" "hm[of_concept \"\<And>x. good x \<Longrightarrow> monoid (md x)\"]";
val _ = Test.same ctxt "X4x as xOF" "hm[of_concept \"\<And>x. good x \<Longrightarrow> monoid (md x)\"]"
  "hm[xOF [[concept_fact \"\<And>x. good x \<Longrightarrow> monoid (md x)\"]]]";
val _ = Test.gives ctxt "X5 a premise with a premise" "hq[of_concept \"good ?k \<Longrightarrow> monoid (cnd ?k)\"]"
  "(good ?k \<Longrightarrow> 0 < ?k) \<Longrightarrow> good ?k";
val _ = Test.same ctxt "X5b = X5" "hq[of_concept _]" "hq[of_concept \"good ?k \<Longrightarrow> monoid (cnd ?k)\"]";
(*intended: xOF fills a conditional fact as OF does (zone A, 2027-01-02)*)
val _ = Test.differ ctxt "X5x xOF differs from X5" "hq[of_concept \"good ?k \<Longrightarrow> monoid (cnd ?k)\"]"
  "hq[xOF [[concept_fact \"good ?k \<Longrightarrow> monoid (cnd ?k)\"]]]";
val _ = Test.same ctxt "X5c its conclusion written = X5" "hq[of_concept \"monoid (cnd ?k)\"]"
  "hq[of_concept \"good ?k \<Longrightarrow> monoid (cnd ?k)\"]";
val _ = Test.same ctxt "X5cx as xOF" "hq[of_concept \"monoid (cnd ?k)\"]"
  "hq[xOF [[concept_fact \"monoid (cnd ?k)\"]]]";
val _ = Test.gives ctxt "X6 a quantified P on an atomic premise" "hr[of_concept \"\<And>n. monoid (md n)\"]"
  "good 0";
val _ = Test.same ctxt "X6x as xOF" "hr[of_concept \"\<And>n. monoid (md n)\"]"
  "hr[xOF [[concept_fact \"\<And>n. monoid (md n)\"]]]";
val _ = Test.gives ctxt "X6b P with a variable" "hr[of_concept \"monoid (md ?n)\"]" "good 0";
val _ = Test.same ctxt "X6bx as xOF" "hr[of_concept \"monoid (md ?n)\"]"
  "hr[xOF [[concept_fact \"monoid (md ?n)\"]]]";
val _ = Test.gives ctxt "X6c of_concept _: the copy, at md 5" "hr[of_concept _]"
  "good 0   [name Of_Concept_Test.hr]";
val _ = Test.gives ctxt "X7 a quantified P with a premise"
  "monoid.r_one[of_concept \"\<And>n. 0 < n \<Longrightarrow> monoid (cnd n)\"]"
  "\<lbrakk>0 < ?n; ?x \<in> {..<?n}\<rbrakk> \<Longrightarrow> h ?n ?x 0 = ?x   [name Of_Concept_Test.monoid.r_one]";
val _ = Test.same ctxt "X7x as xOF" "monoid.r_one[of_concept \"\<And>n. 0 < n \<Longrightarrow> monoid (cnd n)\"]"
  "monoid.r_one[xOF [[concept_fact \"\<And>n. 0 < n \<Longrightarrow> monoid (cnd n)\"]]]";
\<close>


section \<open>The first concept premise after another premise\<close>

text \<open>Where the copy function makes nothing, the theorem's conditions are kept as premises in the
  place of the concept premise, number 2 here, also by r[of_concept "P"]; the copy puts them first.
  More checks in the context of zf and in a proof with a fact at hand\<close>

lemma gm: "good x \<Longrightarrow> monoid S \<Longrightarrow> good S" for x :: nat and S :: "'a monoid"
  sorry
lemma gq: "good (k::nat) \<Longrightarrow> (good k \<Longrightarrow> monoid (cnd k)) \<Longrightarrow> good k"
  sorry
lemma gz: "good (0::nat) \<Longrightarrow> (\<And>x. good x \<Longrightarrow> monoid S) \<Longrightarrow> good (1::nat)" for S :: "int monoid"
  sorry

ML \<open>
val ctxt = \<^context>;
val _ = Test.gives ctxt "N1 premise 2, determined" "gm[where S = zf, of_concept _]" "good ?x \<Longrightarrow> good zf";
val _ = Test.gives ctxt "K1 premise 2, the condition left: first, by the copy"
  "gm[where S = \"cnd n\" for n, of_concept _]" "\<lbrakk>0 < ?n; good ?x\<rbrakk> \<Longrightarrow> good (cnd ?n)";
val _ = Test.gives ctxt "N4 premise 2 with a premise: composed, the condition in the place of premise 2"
  "gq[of_concept _]" "\<lbrakk>good ?k; good ?k \<Longrightarrow> 0 < ?k\<rbrakk> \<Longrightarrow> good ?k";
val _ = Test.same ctxt "N4r = N4" "gq[of_concept _]" "gq[of_concept \"good ?k \<Longrightarrow> monoid (cnd ?k)\"]";
\<close>


section \<open>In a proof: facts at hand\<close>

notepad begin
  fix M N :: "int monoid"
  ML_val \<open>
    val _ = Test.gives \<^context> "P0 a proof, nothing handed over" "monoid.l_one[of_concept _]"
      "ERROR concept_fact could not prove \"Of_Concept_Test.monoid ?\<S>\"";
  \<close>
  assume m0: "monoid M"
  ML_val \<open>
    val _ = Test.gives \<^context> "P3 a fact only assumed is not at hand" "monoid.l_one[of_concept _]"
      "ERROR concept_fact could not prove \"Of_Concept_Test.monoid ?\<S>\"";
  \<close>
  note m = m0[extract_concepts]
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "P1 one fact at hand" "monoid.l_one[of_concept _]"
      "monoid.mult M (monoid.one M) ?x = ?x   [hyps Of_Concept_Test.monoid M]   [name Of_Concept_Test.monoid.l_one]";
    val _ = Test.same ctxt "P1s as of_concept \"monoid M\""
      "monoid.l_one[of_concept _]" "monoid.l_one[of_concept \"monoid M\"]";
    val _ = Test.same ctxt "P1x as xOF" "monoid.l_one[of_concept _]" "monoid.l_one[xOF m0]";
    val _ = Test.gives ctxt "P1d a determined premise beside it"
      "monoid.l_one[where \<S> = zf, of_concept _]" "f e ?x = ?x";
    val _ = Test.gives ctxt "N7 the first concept premise is number 2" "gm[of_concept _]"
      "good ?x \<Longrightarrow> good M   [hyps Of_Concept_Test.monoid M]   [name Of_Concept_Test.gm]";
  \<close>
  assume n [extract_concepts]: "monoid N"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.warned ctxt "P2 two facts at hand: the newer, without a warning" "monoid.l_one[of_concept _]"
      "monoid.mult N (monoid.one N) ?x = ?x   [hyps Of_Concept_Test.monoid N]   [name Of_Concept_Test.monoid.l_one]"
      [];
    val _ = Test.gives ctxt "P2w the other one written" "monoid.l_one[where \<S> = M, of_concept _]"
      "monoid.mult M (monoid.one M) ?x = ?x   [hyps Of_Concept_Test.monoid M]";
  \<close>
end

notepad begin
  fix G :: "int group"
  assume g [extract_concepts]: "group G"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "P4a a fact of group, a rule of monoid" "monoid.l_one[of_concept _]"
      "monoid.mult (group.monoid G) (monoid.one (group.monoid G)) ?x = ?x   [hyps Of_Concept_Test.group G]   [name Of_Concept_Test.monoid.l_one]";
    val _ = Test.same ctxt "P4s as of_concept \"group G\""
      "monoid.l_one[of_concept _]" "monoid.l_one[of_concept \"group G\"]";
    val _ = Test.gives ctxt "P4b a fact of group, a rule of group" "group.l_inv[of_concept _]"
      "monoid.mult (group.monoid G) (group.inv G ?x) ?x = monoid.one (group.monoid G)   [hyps Of_Concept_Test.group G]   [name Of_Concept_Test.group.l_inv]";
  \<close>
end

notepad begin
  fix R :: "int ring"
  assume r [extract_concepts]: "ring R"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "P5a a fact of ring, a rule of monoid" "monoid.l_one[of_concept _]"
      "monoid.mult (ring.monoid R) (monoid.one (ring.monoid R)) ?x = ?x   [hyps ring R]   [name Of_Concept_Test.monoid.l_one]";
    val _ = Test.gives ctxt "P5b a fact of ring, a rule of group: the view" "group.l_inv[of_concept _]"
      "monoid.mult (group.monoid (ring.add R)) (group.inv (ring.add R) ?x) ?x = monoid.one (group.monoid (ring.add R))   [hyps ring R]   [name Of_Concept_Test.group.l_inv]";
    val _ = Test.gives ctxt "P5c xOF with the fact of ring, a rule of group" "group.l_inv[xOF r]"
      "ERROR \"ring R\" cannot fill the premise, which needs a fact of \"group\" or of a descendant of it";
  \<close>
end

notepad begin
  fix Z :: "int group"
  assume z [extract_concepts]: "fing Z"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "P6a no value through a registered entailment" "cgroup.comm'[of_concept _]"
      "ERROR concept_fact could not prove \"cgroup ?\<S>\"";
    val _ = Test.gives ctxt "P6b of_concept \"cgroup Z\"" "cgroup.comm'[of_concept \"cgroup Z\"]"
      "monoid.mult (group.monoid Z) ?x ?y = monoid.mult (group.monoid Z) ?y ?x   [hyps fing Z]   [name Of_Concept_Test.cgroup.comm']";
    val _ = Test.gives ctxt "P6c xOF z" "cgroup.comm'[xOF z]"
      "monoid.mult (group.monoid Z) ?x ?y = monoid.mult (group.monoid Z) ?y ?x   [hyps fing Z]   [name Of_Concept_Test.cgroup.comm']";
    val _ = Test.gives ctxt "P6d where S = Z, of_concept _" "cgroup.comm'[where \<S> = Z, of_concept _]"
      "monoid.mult (group.monoid Z) ?x ?y = monoid.mult (group.monoid Z) ?y ?x   [hyps fing Z]";
  \<close>
end

notepad begin
  fix k :: nat
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "P7a cnd ?n, nothing at hand: the condition left"
      "monoid.r_one[where \<S> = \"cnd n\" for n, of_concept _]"
      "\<lbrakk>0 < ?n; ?x \<in> {..<?n}\<rbrakk> \<Longrightarrow> h ?n ?x 0 = ?x";
    val _ = Test.gives ctxt "P7d cnd k, nothing at hand: the condition left"
      "monoid.r_one[where \<S> = \"cnd k\", of_concept _]"
      "\<lbrakk>0 < k; ?x \<in> {..<k}\<rbrakk> \<Longrightarrow> h k ?x 0 = ?x";
  \<close>
  assume c [extract_concepts]: "monoid (cnd k)"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "P7b cnd ?n, monoid (cnd k) at hand: its value"
      "monoid.r_one[where \<S> = \"cnd n\" for n, of_concept _]"
      "?x \<in> {..<k} \<Longrightarrow> h k ?x 0 = ?x   [hyps Of_Concept_Test.monoid (cnd k)]";
    val _ = Test.gives ctxt "P7c md ?n, which holds for every n: the general copy"
      "monoid.r_one[where \<S> = \"md n\" for n, of_concept _]" "?x \<in> {0..<?n} \<Longrightarrow> g ?n ?x 0 = ?x";
    val _ = Test.recorded ctxt "P7e R8 a variable, monoid (cnd k) at hand" "monoid.r_one[of_concept _]"
      "?x \<in> {..<k} \<Longrightarrow> h k ?x 0 = ?x   [hyps Of_Concept_Test.monoid (cnd k)]   [name Of_Concept_Test.monoid.r_one]"
      ("monoid", "r_one") (Syntax.read_term ctxt "cnd k") true;
  \<close>
end

notepad begin
  ML_val \<open>
    val _ = Test.gives \<^context> "V4n md ?n, nothing at hand" "monoid.r_one[where \<S> = \"md n\" for n, of_concept _]"
      "?x \<in> {0..<?n} \<Longrightarrow> g ?n ?x 0 = ?x";
  \<close>
  assume m7 [extract_concepts]: "monoid (md 7)"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "V4 md ?n, monoid (md 7) at hand: the general copy, no hypothesis"
      "monoid.r_one[where \<S> = \"md n\" for n, of_concept _]" "?x \<in> {0..<?n} \<Longrightarrow> g ?n ?x 0 = ?x";
    val _ = Test.gives ctxt "V4b a variable, monoid (md 7) at hand" "monoid.r_one[of_concept _]"
      "?x \<in> {0..<7} \<Longrightarrow> g 7 ?x 0 = ?x   [hyps Of_Concept_Test.monoid (md 7)]   [name Of_Concept_Test.monoid.r_one]";
  \<close>
end

notepad begin
  assume p [extract_concepts]: "monoid (pm :: int monoid)"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "V5 where S = pm: a type variable alone, proved for every type"
      "monoid.l_one[where \<S> = pm, of_concept _]"
      "ERROR concept_fact could not prove \"Of_Concept_Test.monoid pm\"";
    val _ = Test.gives ctxt "V5b a variable, monoid (pm :: int monoid) at hand" "monoid.l_one[of_concept _]"
      "monoid.mult pm (monoid.one pm) ?x = ?x   [hyps Of_Concept_Test.monoid pm]   [name Of_Concept_Test.monoid.l_one]";
  \<close>
end

notepad begin
  fix M :: "int monoid" and K :: "int set"
  assume s [extract_concepts]: "monoid (monoid.sub M K)"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "P8a a destruction lemma, the instance at hand" "monoid.sub.h[of_concept _]"
      "K \<subseteq> monoid.carrier M   [hyps Of_Concept_Test.monoid (monoid.sub M K)]   [name Of_Concept_Test.monoid.sub.h]";
    val _ = Test.gives ctxt "P8b a rule of monoid" "monoid.r_one[of_concept _]"
      "?x \<in> K \<Longrightarrow> monoid.mult M ?x (monoid.one M) = ?x   [hyps Of_Concept_Test.monoid (monoid.sub M K)]   [name Of_Concept_Test.monoid.r_one]";
  \<close>
end

notepad begin
  fix M N :: "int monoid" and x :: int
  assume m [extract_concepts]: "monoid M" and n [extract_concepts]: "monoid N"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "E5 two concept premises, two facts at hand" "two[of_concept _]"
      "\<lbrakk>Of_Concept_Test.monoid ?B; good N\<rbrakk> \<Longrightarrow> good ?B   [hyps Of_Concept_Test.monoid N]   [name Of_Concept_Test.two]";
    val _ = Test.gives ctxt "E5b twice" "two[of_concept _, of_concept _]"
      "good N \<Longrightarrow> good N   [hyps Of_Concept_Test.monoid N]   [name Of_Concept_Test.two]";
    val _ = Test.gives ctxt "E5c the second by a written value" "two[where B = M, of_concept _, of_concept _]"
      "good N \<Longrightarrow> good M   [hyps Of_Concept_Test.monoid M, Of_Concept_Test.monoid N]";
  \<close>
  have "monoid.mult N (monoid.one N) x = x"
    by (rule monoid.l_one[of_concept _])
  have "monoid.mult N (monoid.one N) x = x"
    using monoid.l_one[of_concept _] by simp
  have "monoid.mult N (monoid.one N) x = x"
    by (simp add: monoid.l_one[of_concept _])
end

consts F :: "nat \<Rightarrow> int monoid"

notepad begin
  have f [extract_concepts]: "\<And>i. monoid (F i)" sorry
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "E6 a fact at hand with a variable of its own" "monoid.l_one[of_concept _]"
      "monoid.mult (F ?i) (monoid.one (F ?i)) ?x = ?x   [name Of_Concept_Test.monoid.l_one]";
    val _ = Test.gives ctxt "E6b a premise on F 3" "monoid.l_one[where \<S> = \"F 3\", of_concept _]"
      "monoid.mult (F 3) (monoid.one (F 3)) ?x = ?x";
    val _ = Test.gives ctxt "E6c a premise on F ?j" "monoid.l_one[where \<S> = \"F j\" for j, of_concept _]"
      "monoid.mult (F ?j) (monoid.one (F ?j)) ?x = ?x";
  \<close>
end

declare [[auto_concept_extraction]]
notepad begin
  fix M :: "int monoid"
  assume m: "monoid M"
  ML_val \<open>
    val _ = Test.gives \<^context> "E7 auto_concept_extraction: an assumption is at hand"
      "monoid.l_one[of_concept _]"
      "monoid.mult M (monoid.one M) ?x = ?x   [hyps Of_Concept_Test.monoid M]   [name Of_Concept_Test.monoid.l_one]";
  \<close>
end
declare [[auto_concept_extraction = false]]

ML \<open>
val _ = Test.fails \<^theory> "E8 the older of two facts is not reached"
  "notepad begin fix M N :: \"int monoid\" and x :: int \
  \ assume m [extract_concepts]: \"monoid M\" and n [extract_concepts]: \"monoid N\" \
  \ have \"monoid.mult M (monoid.one M) x = x\" by (simp add: monoid.l_one[of_concept _]) end"
  "Failed to apply initial proof method (line 1):\ngoal (1 subgoal):\n 1. mult\<^bsub>M\<^esub> one\<^bsub>M\<^esub> x = x";
val _ = Test.fails \<^theory> "E9 a chained fact is not at hand"
  "notepad begin fix M :: \"int monoid\" and x :: int assume m: \"monoid M\" \
  \ from m have \"monoid.mult M (monoid.one M) x = x\" by (rule\nmonoid.l_one[of_concept _]) end"
  "concept_fact could not prove \"Of_Concept_Test.monoid ?\<S>\" (line 2)";
\<close>


section \<open>Tags\<close>

ML \<open>
fun tags ctxt label text expected =
  let
    val r =
      (case Exn.result (fn () => the_single (Test.read_thms ctxt text)) () of
        Exn.Res th =>
          Test.shown_term ctxt (Thm.prop_of th) ^ "   consumes " ^
            string_of_int (Rule_Cases.get_consumes th) ^ ", cases " ^
            commas (map (#1 o #1) (#1 (Rule_Cases.get th))) ^
            (if Thm.has_name_hint th then ", name " ^ Thm_Name.print (Thm.get_name_hint th)
             else ", no name")
      | Exn.Exn exn =>
          if Exn.is_interrupt exn then Exn.reraise exn
          else "FAILED " ^ Test.clean (Runtime.exn_message exn));
  in Test.out ("  " ^ text ^ "\n    " ^ r); Test.check label (r = expected) end;
val ctxt = \<^context>;
val _ = tags ctxt "G1 of_concept \"monoid zf\"" "monoid.tg[of_concept \"monoid zf\"]"
  "\<lbrakk>good ?x; good e \<Longrightarrow> ?P; \<And>y. good (f y y) \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P   consumes 1, cases base, step, name Of_Concept_Test.monoid.tg";
val _ = tags ctxt "G2 where S = zf, of_concept _" "monoid.tg[where \<S> = zf, of_concept _]"
  "\<lbrakk>good ?x; good e \<Longrightarrow> ?P; \<And>y. good (f y y) \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P   consumes 1, cases base, step, no name";
val _ = tags ctxt "G3 whereN S = zf, of_concept _" "monoid.tg[whereN \<S> = zf, of_concept _]"
  "\<lbrakk>good ?x; good e \<Longrightarrow> ?P; \<And>y. good (f y y) \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P   consumes 1, cases base, step, name Of_Concept_Test.monoid.tg";
\<close>

notepad begin
  fix M N :: "int monoid"
  assume m [extract_concepts]: "monoid M" and n [extract_concepts]: "monoid N"
  ML_val \<open>
    val _ = tags \<^context> "G5 a proof: of_concept _" "monoid.tg[of_concept _]"
      "\<lbrakk>good ?x; good (monoid.one N) \<Longrightarrow> ?P; \<And>y. good (monoid.mult N y y) \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P   consumes 1, cases base, step, name Of_Concept_Test.monoid.tg";
    val _ = tags \<^context> "G6 a proof: of_concept \"monoid N\"" "monoid.tg[of_concept \"monoid N\"]"
      "\<lbrakk>good ?x; good (monoid.one N) \<Longrightarrow> ?P; \<And>y. good (monoid.mult N y y) \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P   consumes 1, cases base, step, name Of_Concept_Test.monoid.tg";
  \<close>
end

text \<open>where the copy function makes nothing, the case tags are kept as xOF keeps them, with no name\<close>

lemma ht [consumes 1, case_names a b]:
  "good (x::nat) \<Longrightarrow> (\<And>y. good y \<Longrightarrow> monoid (md y)) \<Longrightarrow> (good (0::nat) \<Longrightarrow> P) \<Longrightarrow>
    (good (1::nat) \<Longrightarrow> P) \<Longrightarrow> P"
  sorry
lemma hq3 [consumes 1, case_names a b]:
  "good (x::nat) \<Longrightarrow> (good k \<Longrightarrow> monoid (md k)) \<Longrightarrow> (good (0::nat) \<Longrightarrow> P) \<Longrightarrow>
    (good (1::nat) \<Longrightarrow> P) \<Longrightarrow> P"
  sorry
lemma hb [consumes 1, case_names a b]:
  "good (x::nat) \<Longrightarrow> (good (0::nat) \<Longrightarrow> monoid (X :: 'b monoid)) \<Longrightarrow> (good X \<Longrightarrow> P) \<Longrightarrow>
    (good (1::nat) \<Longrightarrow> P) \<Longrightarrow> P"
  sorry

ML \<open>
val ctxt = \<^context>;
val _ = tags ctxt "G7 a premise under a quantifier: composed" "ht[of_concept _]"
  "\<lbrakk>good ?x; good 0 \<Longrightarrow> ?P; good 1 \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P   consumes 1, cases a, b, no name";
val _ = tags ctxt "G7r of_concept \"\<And>y. good y \<Longrightarrow> monoid (md y)\""
  "ht[of_concept \"\<And>y. good y \<Longrightarrow> monoid (md y)\"]"
  "\<lbrakk>good ?x; good 0 \<Longrightarrow> ?P; good 1 \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P   consumes 1, cases a, b, no name";
val _ = tags ctxt "G8 a premise with a premise: composed" "hq3[of_concept _]"
  "\<lbrakk>good ?x3; good 0 \<Longrightarrow> ?P3; good 1 \<Longrightarrow> ?P3\<rbrakk> \<Longrightarrow> ?P3   consumes 1, cases a, b, no name";
val _ = tags ctxt "G8r its conclusion written: resolved" "hq3[of_concept \"monoid (md ?k)\"]"
  "\<lbrakk>good ?x; good 0 \<Longrightarrow> ?P; good 1 \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P   consumes 1, cases a, b, no name";
\<close>

context monoid begin
ML \<open>
val ctxt = \<^context>;
val _ = tags ctxt "G9 block of monoid: by the block's fact as OF" "hb[of_concept _]"
  "\<lbrakk>good ?x; good \<S> \<Longrightarrow> ?P; good 1 \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P   consumes 1, cases a, b, no name";
val _ = tags ctxt "G9r of_concept \"monoid S\"" "hb[of_concept \"monoid \<S>\"]"
  "\<lbrakk>good ?x; good \<S> \<Longrightarrow> ?P; good 1 \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P   consumes 1, cases a, b, no name";
\<close>
end

ML \<open>
val _ = Test.fails \<^theory> "G10 cases rule: ht[of_concept _]"
  "lemma assumes \"good (3::nat)\" shows Q using assms \
  \ proof (cases rule: ht[of_concept _]) \
  \   case a from a have \"good (0::nat)\" . then show ?thesis sorry \
  \ next \
  \   case b from b have \"good (1::nat)\" . then show ?thesis sorry \
  \ qed"
  "no error";
\<close>


section \<open>A context with an assumption handed over\<close>

context
  fixes G :: "int group"
  assumes g [extract_concepts]: "group G"
begin
ML \<open>
val ctxt = \<^context>;
val _ = Test.gives ctxt "H1 a rule of group" "group.l_inv[of_concept _]"
  "monoid.mult (group.monoid G) (group.inv G ?x) ?x = monoid.one (group.monoid G)   [hyps Of_Concept_Test.group G]   [name Of_Concept_Test.group.l_inv]";
val _ = Test.gives ctxt "H2 a rule of monoid" "monoid.l_one[of_concept _]"
  "monoid.mult (group.monoid G) (monoid.one (group.monoid G)) ?x = ?x   [hyps Of_Concept_Test.group G]   [name Of_Concept_Test.monoid.l_one]";
\<close>
lemmas l_inv_G = group.l_inv[of_concept _]
end

ML \<open>
val _ = Test.gives \<^context> "H3 the fact of that context, outside it" "l_inv_G"
  "Of_Concept_Test.group ?G \<Longrightarrow> monoid.mult (group.monoid ?G) (group.inv ?G ?x) ?x = monoid.one (group.monoid ?G)   [name Of_Concept_Test.l_inv_G]";
\<close>


section \<open>In the block of a concept\<close>

text \<open>Step 1: the block's fact first, with what it gives along parent edges and views; the same
  theorem at every place in the block, also in a nested proof with another fact at hand\<close>

context monoid begin
ML \<open>
val ctxt = \<^context>;
val _ = Test.gives ctxt "B1 l_one[of_concept _]" "l_one[of_concept _]"
  "monoid.mult \<S> (monoid.one \<S>) ?x = ?x   [hyps Of_Concept_Test.monoid \<S>]   [name Of_Concept_Test.monoid.l_one]";
val _ = Test.gives ctxt "B1b bare" "l_one[of_concept]"
  "monoid.mult \<S> (monoid.one \<S>) ?x = ?x   [hyps Of_Concept_Test.monoid \<S>]   [name Of_Concept_Test.monoid.l_one]";
val _ = Test.gives ctxt "B2 where S = zf, of_concept" "l_one[where \<S> = zf, of_concept]" "f e ?x = ?x";
val _ = Test.gives ctxt "B4 a rule of group, nothing gives it" "group.l_inv[of_concept _]"
  "ERROR concept_fact could not prove \"Of_Concept_Test.group ?\<S>\"";
val _ = Test.gives ctxt "B6 no concept premise" "refl[of_concept _]" "?t = ?t   [name HOL.refl]";
val _ = Test.gives ctxt "B7 the destruction lemma of sub" "sub.h[of_concept _]"
  "ERROR concept_fact could not prove \"concept (sub\<^bsub>?\<S>\<^esub> ?H)\"";
val _ = Test.gives ctxt "B9 a determined premise on S itself"
  "Of_Concept_Test.monoid.l_one[where \<S> = \<S>, of_concept _]"
  "monoid.mult \<S> (monoid.one \<S>) ?x = ?x   [hyps Of_Concept_Test.monoid \<S>]";
\<close>
lemma l_one_local: "monoid.mult \<S> (monoid.one \<S>) x = x"
  by (rule l_one[of_concept _])
thm l_one[of_concept _]
notepad begin
  fix T :: "'a monoid" and K :: "'a set"
  assume t [extract_concepts]: "monoid T"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "B3 a proof with monoid T at hand: the block's fact" "l_one[of_concept _]"
      "monoid.mult \<S> (monoid.one \<S>) ?x = ?x   [hyps Of_Concept_Test.monoid \<S>]   [name Of_Concept_Test.monoid.l_one]";
    val _ = Test.same ctxt "B3s as of_concept \"monoid S\"" "l_one[of_concept _]" "l_one[of_concept \"monoid \<S>\"]";
    val _ = Test.gives ctxt "B3t T written" "l_one[where \<S> = T, of_concept _]"
      "monoid.mult T (monoid.one T) ?x = ?x   [hyps Of_Concept_Test.monoid T]";
  \<close>
  assume k [extract_concepts]: "monoid (monoid.sub \<S> K)"
  ML_val \<open>
    val _ = Test.gives \<^context> "B8 the destruction lemma of sub, the instance at hand" "sub.h[of_concept _]"
      "K \<subseteq> monoid.carrier \<S>   [hyps Of_Concept_Test.monoid (monoid.sub \<S> K)]   [name Of_Concept_Test.monoid.sub.h]";
  \<close>
  fix G :: "'a group"
  assume g [extract_concepts]: "group G"
  ML_val \<open>
    val _ = Test.gives \<^context> "B4p group G at hand: a rule of group" "group.l_inv[of_concept _]"
      "monoid.mult (group.monoid G) (group.inv G ?x) ?x = monoid.one (group.monoid G)   [hyps Of_Concept_Test.group G]   [name Of_Concept_Test.group.l_inv]";
  \<close>
end
end

ML \<open>
val _ = Test.fails \<^theory> "B4f in the block: a rule of group fails, at the attribute's name"
  "context monoid begin thm group.l_inv[\nof_concept _] end"
  "concept_fact could not prove \"Of_Concept_Test.group ?\<S>\" (line 2)";
\<close>

context ring begin
ML \<open>
val ctxt = \<^context>;
val _ = Test.gives ctxt "B5a block of ring: a rule of monoid" "monoid.l_one[of_concept _]"
  "monoid.mult (ring.monoid \<S>) (monoid.one (ring.monoid \<S>)) ?x = ?x   [hyps ring \<S>]   [name Of_Concept_Test.monoid.l_one]";
val _ = Test.gives ctxt "D1 B5b block of ring: a rule of group, by the view add" "group.l_inv[of_concept _]"
  "monoid.mult (group.monoid (ring.add \<S>)) (group.inv (ring.add \<S>) ?x) ?x = monoid.one (group.monoid (ring.add \<S>))   [hyps ring \<S>]   [name Of_Concept_Test.group.l_inv]";
val _ = Test.same ctxt "D1d as of_concept \"group (ring.add S)\""
  "group.l_inv[of_concept _]" "group.l_inv[of_concept \"group (ring.add \<S>)\"]";
\<close>
notepad begin
  fix H :: "'a group"
  assume hh [extract_concepts]: "group H"
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = Test.gives ctxt "D2 V2 group H at hand: still the view of the block's fact"
      "group.l_inv[of_concept _]"
      "monoid.mult (group.monoid (ring.add \<S>)) (group.inv (ring.add \<S>) ?x) ?x = monoid.one (group.monoid (ring.add \<S>))   [hyps ring \<S>]   [name Of_Concept_Test.group.l_inv]";
    val _ = Test.same ctxt "D2s as of_concept \"group (ring.add S)\""
      "group.l_inv[of_concept _]" "group.l_inv[of_concept \"group (ring.add \<S>)\"]";
    val _ = Test.gives ctxt "D2m a rule of monoid" "monoid.l_one[of_concept _]"
      "monoid.mult (ring.monoid \<S>) (monoid.one (ring.monoid \<S>)) ?x = ?x   [hyps ring \<S>]   [name Of_Concept_Test.monoid.l_one]";
    val _ = Test.gives ctxt "D2h H written" "group.l_inv[of_concept \"group H\"]"
      "monoid.mult (group.monoid H) (group.inv H ?x) ?x = monoid.one (group.monoid H)   [hyps Of_Concept_Test.group H]   [name Of_Concept_Test.group.l_inv]";
    val _ = Test.gives ctxt "D2x xOF hh" "group.l_inv[xOF hh]"
      "monoid.mult (group.monoid H) (group.inv H ?x) ?x = monoid.one (group.monoid H)   [hyps Of_Concept_Test.group H]   [name Of_Concept_Test.group.l_inv]";
  \<close>
end
end

text \<open>xOF's step at the block's fact comes first: it goes through a registered entailment, which
  the way along parent edges and views does not take (P6a), and it is taken before a view that
  is shorter than the way along parent edges\<close>

context fing begin
ML \<open>
val _ = Test.gives \<^context> "B10 block of fing: a rule of cgroup, by the entailment cc"
  "cgroup.comm'[of_concept _]"
  "monoid.mult (group.monoid \<S>) ?x ?y = monoid.mult (group.monoid \<S>) ?y ?x   [hyps fing \<S>]   [name Of_Concept_Test.cgroup.comm']";
\<close>
end

concept 'a rng2 = "'a group" + mul: "'a monoid" where carrier = carrier

context rng2 begin
ML \<open>
val _ = Test.gives \<^context> "B11 block of rng2: a rule of monoid, by xOF's step, not by the view mul"
  "monoid.l_one[of_concept _]"
  "monoid.mult (group.monoid (rng2.group \<S>)) (monoid.one (group.monoid (rng2.group \<S>))) ?x = ?x   [hyps rng2 \<S>]   [name Of_Concept_Test.monoid.l_one]";
\<close>
end

context rg begin
ML \<open>
val _ = Test.gives \<^context> "D3d block of rg: gp.gp_l, by the view ad" "gp.gp_l[of_concept _]"
  "gp.op (rg.ad \<S>) (gp.unit (rg.ad \<S>)) ?x = ?x   [hyps rg \<S>]   [name Of_Concept_Test.gp.gp_l]";
\<close>
lemma gp_l_block: "gp.op (rg.ad \<S>) (gp.unit (rg.ad \<S>)) x = x"
  by (rule gp.gp_l[of_concept _])
notepad begin
  fix H :: "'a gp"
  assume hh [extract_concepts]: "gp H"
  ML_val \<open>
    val _ = Test.gives \<^context> "D4 W2 gp H at hand: still the view of the block's fact"
      "gp.gp_l[of_concept _]"
      "gp.op (rg.ad \<S>) (gp.unit (rg.ad \<S>)) ?x = ?x   [hyps rg \<S>]   [name Of_Concept_Test.gp.gp_l]";
  \<close>
  have "gp.op (rg.ad \<S>) (gp.unit (rg.ad \<S>)) y = y" for y
    by (rule gp.gp_l[of_concept _])
end
end


section \<open>In the context of an instance\<close>

context zf begin
ML \<open>
val ctxt = \<^context>;
val _ = Test.gives ctxt "I1 context zf: the rule by its full name" "Of_Concept_Test.monoid.l_one[of_concept _]"
  "f e ?x = ?x   [name Of_Concept_Test.monoid.l_one]";
val _ = Test.gives ctxt "I1b context zf: the named copy, given back" "named_one[of_concept _]"
  "f ?x ?x = e   [name Of_Concept_Test.zf.monoid.named_one]";
val _ = Test.gives ctxt "I1c context zf: another structure written"
  "Of_Concept_Test.monoid.r_one[where \<S> = \"md 5\", of_concept _]" "?x \<in> {0..<5} \<Longrightarrow> g 5 ?x 0 = ?x";
val _ = Test.gives ctxt "I1d context zf: a rule of group, nothing gives it" "group.l_inv[of_concept _]"
  "ERROR concept_fact could not prove \"Of_Concept_Test.group ?\<S>\"";
val _ = Test.gives ctxt "N5 context zf: the first concept premise is number 2" "gm[of_concept _]"
  "good ?x \<Longrightarrow> good zf   [name Of_Concept_Test.gm]";
val _ = Test.gives ctxt "N6 the same, under a quantifier: by the instance's fact as OF" "gz[of_concept _]"
  "good 0 \<Longrightarrow> good 1";
\<close>
end

lemma hbm0: "concept (md k) \<Longrightarrow> good (k::nat)"
  sorry
lemma hbm: "(good k \<Longrightarrow> concept (md k)) \<Longrightarrow> good (k::nat)"
  sorry

context md begin
ML \<open>
val ctxt = \<^context>;
val _ = Test.gives ctxt "I2 context md" "Of_Concept_Test.monoid.r_one[of_concept _]"
  "?x \<in> {0..<n} \<Longrightarrow> g n ?x 0 = ?x   [name Of_Concept_Test.monoid.r_one]";
val _ = Test.gives ctxt "I2b context md: a premise concept with a premise, by concept (md n) as OF"
  "hbm[of_concept _]" "good n";
val _ = Test.same ctxt "I2c the same as for the premise alone" "hbm[of_concept _]" "hbm0[of_concept _]";
\<close>
end
context cnd begin
ML \<open>
val ctxt = \<^context>;
val _ = Test.gives ctxt "I3 context cnd" "Of_Concept_Test.monoid.r_one[of_concept _]"
  "?x \<in> {..<n} \<Longrightarrow> h n ?x 0 = ?x   [hyps concept (cnd n)]   [name Of_Concept_Test.monoid.r_one]";
val _ = Test.gives ctxt "I3b context cnd: the term of the instance written"
  "Of_Concept_Test.monoid.r_one[where \<S> = \"cnd n\", of_concept _]"
  "?x \<in> {..<n} \<Longrightarrow> h n ?x 0 = ?x   [hyps concept (cnd n)]";
val _ = Test.gives ctxt "I3c context cnd: another value written"
  "Of_Concept_Test.monoid.r_one[where \<S> = \"cnd 3\", of_concept _]" "?x \<in> {..<3} \<Longrightarrow> h 3 ?x 0 = ?x";
val _ = Test.gives ctxt "I3d context cnd: a premise with a premise, by the instance's fact as OF"
  "hq[of_concept _]" "good n   [hyps concept (cnd n)]";
\<close>
end
context monoid.sub begin
ML \<open>
val ctxt = \<^context>;
val _ = Test.gives ctxt "I4 context monoid.sub" "Of_Concept_Test.monoid.r_one[of_concept _]"
  "?x \<in> H \<Longrightarrow> monoid.mult \<S> ?x (monoid.one \<S>) = ?x   [hyps concept (monoid.sub \<S> H)]   [name Of_Concept_Test.monoid.r_one]";
val _ = Test.gives ctxt "I4b context monoid.sub: its destruction lemma" "monoid.sub.h[of_concept _]"
  "H \<subseteq> monoid.carrier \<S>   [hyps concept (monoid.sub \<S> H)]   [name Of_Concept_Test.monoid.sub.h]";
val _ = Test.gives ctxt "I4c context monoid.sub: the host written"
  "Of_Concept_Test.monoid.r_one[where \<S> = \<S>, of_concept _]"
  "?x \<in> monoid.carrier \<S> \<Longrightarrow> monoid.mult \<S> ?x (monoid.one \<S>) = ?x   [hyps concept (monoid.sub \<S> H)]";
val _ = Test.gives ctxt "I4d context monoid.sub: of_concept \"monoid S\""
  "Of_Concept_Test.monoid.r_one[of_concept \"monoid \<S>\"]"
  "?x \<in> monoid.carrier \<S> \<Longrightarrow> monoid.mult \<S> ?x (monoid.one \<S>) = ?x   [hyps concept (monoid.sub \<S> H)]   [name Of_Concept_Test.monoid.r_one]";
\<close>
end
context zrg begin
ML \<open>
val ctxt = \<^context>;
val _ = Test.gives ctxt "D5 context zrg: gp.gp_l, by the view ad" "gp.gp_l[of_concept _]"
  "0 + ?x = ?x   [name Of_Concept_Test.gp.gp_l]";
val _ = Test.gives ctxt "D5m context zrg: monoid.l_one" "Of_Concept_Test.monoid.l_one[of_concept _]"
  "f e ?x = ?x   [name Of_Concept_Test.monoid.l_one]";
\<close>
notepad begin
  fix H :: "int gp"
  assume hh [extract_concepts]: "gp H"
  ML_val \<open>
    val _ = Test.gives \<^context> "D6 W1 context zrg, gp H at hand: still the view of the instance"
      "gp.gp_l[of_concept _]" "0 + ?x = ?x   [name Of_Concept_Test.gp.gp_l]";
  \<close>
end
end


section \<open>Recording\<close>

text \<open>Stock where drops the name of the rule, so nothing is recorded after it; where an attribute
  before of_concept keeps the name (whereN), the premise and the named copy are read from the
  rule that the text names\<close>

ML \<open>
val ctxt = \<^context>;
val _ = Test.recorded ctxt "R2 whereN, of_concept _" "monoid.l_one[whereN \<S> = zf, of_concept _]"
  "f e ?x = ?x   [name Of_Concept_Test.monoid.l_one]" ("monoid", "l_one") \<^term>\<open>zf\<close> true;
val _ = Test.recorded ctxt "R3 whereN, of_concept \"monoid zf\""
  "monoid.l_one[whereN \<S> = zf, of_concept \"monoid zf\"]"
  "f e ?x = ?x   [name Of_Concept_Test.monoid.l_one]" ("monoid", "l_one") \<^term>\<open>zf\<close> true;
val _ = Test.recorded ctxt "R4 whereN md 5, closed" "monoid.closed[whereN \<S> = \"md 5\", of_concept _]"
  "\<lbrakk>?x \<in> {0..<5}; ?y \<in> {0..<5}\<rbrakk> \<Longrightarrow> g 5 ?x ?y \<in> {0..<5}   [name Of_Concept_Test.monoid.closed]"
  ("monoid", "closed") \<^term>\<open>md 5\<close> true;
val _ = Test.recorded ctxt "R5 whereN, a rule with a named copy at zf"
  "monoid.named_one[whereN \<S> = zf, of_concept _]"
  "f ?x ?x = e   [name Of_Concept_Test.monoid.named_one]" ("monoid", "named_one") \<^term>\<open>zf\<close> false;
val _ = Test.recorded ctxt "R6 whereN with a value more"
  "monoid.r_one[whereN \<S> = zf and x = \"3::int\", of_concept _]"
  "f 3 e = 3   [name Of_Concept_Test.monoid.r_one]" ("monoid", "r_one") \<^term>\<open>zf\<close> true;
val _ = Test.recorded ctxt "R7 stock where" "monoid.l_one[where \<S> = zf, of_concept _]"
  "f e ?x = ?x" ("monoid", "l_one") \<^term>\<open>zf\<close> false;
val _ = Test.recorded ctxt "R9 of_concept \"monoid zf\" alone" "monoid.l_one[of_concept \"monoid zf\"]"
  "f e ?x = ?x   [name Of_Concept_Test.monoid.l_one]" ("monoid", "l_one") \<^term>\<open>zf\<close> true;
val _ = Test.recorded ctxt "R10 whereN, a rule that says nothing new at zf"
  "monoid.plain[whereN \<S> = zf, of_concept _]"
  "good zf \<Longrightarrow> good 0   [name Of_Concept_Test.monoid.plain]" ("monoid", "plain") \<^term>\<open>zf\<close> false;
val _ = Test.recorded ctxt "R11 whereN, l_one at cm" "monoid.l_one[whereN \<S> = cm, of_concept _]"
  "ERROR concept_fact could not prove \"Of_Concept_Test.monoid cm\"" ("monoid", "l_one") \<^term>\<open>cm\<close> false;
\<close>


section \<open>At the goal limit\<close>

text \<open>Six rules on the goal monoid (lw X), as in Looping_Rules_Test, each asking for a goal that
  nothing proves: at goal limit 3 the search stops there.  r[of_concept _] fails with the
  attribute's text alone, as r[of_concept "P"] does; the tactic's search before it prints no
  warning (10.6)\<close>

axiomatization lw :: "int monoid \<Rightarrow> int monoid"
    and lq1 :: "int monoid \<Rightarrow> int monoid" and lq2 :: "int monoid \<Rightarrow> int monoid"
    and lq3 :: "int monoid \<Rightarrow> int monoid" and lq4 :: "int monoid \<Rightarrow> int monoid"
    and lq5 :: "int monoid \<Rightarrow> int monoid" and lq6 :: "int monoid \<Rightarrow> int monoid"
  where lw_1: "monoid (lq1 X) \<Longrightarrow> monoid (lw X)"
    and lw_2: "monoid (lq2 X) \<Longrightarrow> monoid (lw X)"
    and lw_3: "monoid (lq3 X) \<Longrightarrow> monoid (lw X)"
    and lw_4: "monoid (lq4 X) \<Longrightarrow> monoid (lw X)"
    and lw_5: "monoid (lq5 X) \<Longrightarrow> monoid (lw X)"
    and lw_6: "monoid (lq6 X) \<Longrightarrow> monoid (lw X)"

declare lw_1 [concept_intro] and lw_2 [concept_intro] and lw_3 [concept_intro]
  and lw_4 [concept_intro] and lw_5 [concept_intro] and lw_6 [concept_intro]

declare [[concept_fact_goal_limit = 3]]

ML \<open>
val ctxt = \<^context>;
val _ = Test.warned ctxt "L1 a premise with a variable: the attribute's text, no warning"
  "monoid.l_one[where \<S> = \"lw X\" for X, of_concept _]"
  "ERROR concept_fact could not prove \"Of_Concept_Test.monoid (lw ?X1)\": it gave up after searching 3 goals\nIf you are sure that a larger search is needed, increase the limit by \"declare [[concept_fact_goal_limit = 6]]\""
  [];
val _ = Test.warned ctxt "L1r of_concept \"monoid (lw ?X)\"" "monoid.l_one[of_concept \"monoid (lw ?X)\"]"
  "ERROR concept_fact could not prove \"Of_Concept_Test.monoid (lw ?X)\": it gave up after searching 3 goals\nIf you are sure that a larger search is needed, increase the limit by \"declare [[concept_fact_goal_limit = 6]]\""
  [];
val _ = Test.warned ctxt "L2 a determined premise" "monoid.l_one[where \<S> = \"lw cm2\", of_concept _]"
  "ERROR concept_fact could not prove \"Of_Concept_Test.monoid (lw cm2)\": it gave up after searching 3 goals\nIf you are sure that a larger search is needed, increase the limit by \"declare [[concept_fact_goal_limit = 6]]\""
  [];
\<close>

declare [[concept_fact_goal_limit = 10000]]

ML \<open>Test.finish ()\<close>

end
