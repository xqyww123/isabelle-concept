(*The extraction rules read off the definitions of predicates (the section of this name in
  concept_reasoner.ML; ai-artifacts/concept_B7_guarded_definitions_2027-01-01,
  PREDICATE_DEFINITION_RULES_PLAN.md 2 and 3.6): which rules a definition gives, where, under
  which name, what deletes them, and what they change in later declarations.  The rules are
  compared as propositions, in their order, the names of schematic variables not counted.  What
  the rules do is asked of facts: an assumption of a proof.  Each check is an assertion, which
  fails the build; no NAME.out is written*)
theory Definition_Rules_Test
  imports Concept.Concept
begin

ML_file "../thread_messages.ML"

ML \<open>
structure DR =
struct

(*the rules of the theory that act on a fact of the constant c, in the order of their use*)
fun rules thy c =
  let
    val T = Sign.the_const_type thy c;
    val fact =
      list_comb (Const (c, T), map_index (fn (i, U) => Var (("x", i), U)) (binder_types T));
  in
    Concept_Search.forward_rules (Proof_Context.init_global thy) (HOLogic.mk_Trueprop fact)
  end;

(*a proposition, the names of its variables not counted*)
val normal = Logic.varify_global #> Envir.beta_eta_contract #> Concept_Reasoner.canonical;

(*a proposition written with free variables, as a rule states it*)
fun as_rule thy = normal o Syntax.read_prop (Proof_Context.init_global thy);

fun print thy = quote o Syntax.string_of_term_global thy;

(*the rules on c are these, each with the last part of its name, empty for none*)
fun check_named thy c expected =
  let
    val found =
      rules thy c |> map (fn {thm, name} =>
        (Concept_Reasoner.rule_prop thm, Long_Name.base_name (Thm_Name.short name)));
    val wanted = map (apfst (as_rule thy)) expected;
    val show = cat_lines o map (fn (t, a) => print thy t ^ " " ^ a);
  in
    if eq_list (eq_pair (op aconv) (op =)) (found, wanted) then ()
    else
      error ("The rules on " ^ quote c ^ " are\n" ^ show found ^ "\nand not\n" ^ show wanted)
  end;

(*the rules on c are these, without names, as the package registers them*)
fun check thy c = check_named thy c o map (rpair "");

(*the theory that the attribute text gives on th, and the warnings that it prints*)
fun declared text th thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val toks =
      Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
    val src =
      Attrib.check_src ctxt (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
  in
    Thread_Messages.warnings (fn () =>
      #2 (Thm.theory_attributes [Attrib.attribute_global thy src] th thy))
  end;

(*the same where it prints no warning*)
fun declared_silently text th thy =
  (case declared text th thy of
    (thy', []) => thy'
  | (_, warnings) => error ("Unexpected warnings:\n" ^ cat_lines warnings));

fun child name parents f =
  Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));

(*the state that the commands of a text leave, which are run from the theory, and what they
  print as warnings*)
fun run thy text =
  Thread_Messages.warnings (fn () =>
    fold Toplevel.command_exception
      (Outer_Syntax.parse_text thy (fn () => {skip_theory = false, theory = thy}) Position.start
        text)
      (Toplevel.make_state (SOME (Context.Theory thy))));

(*the declaration of an instance, a text, hands these subgoals to the user*)
fun check_subgoals thy text expected =
  let
    val {goal, ...} = Proof.goal (Toplevel.proof_of (#1 (run thy text)));
    val found = map normal (Thm.prems_of goal);
    val wanted = map (as_rule thy) expected;
  in
    if eq_list (op aconv) (found, wanted) then ()
    else
      error ("The subgoals are\n" ^ cat_lines (map (print thy) found) ^
        "\nand not\n" ^ cat_lines (map (print thy) wanted))
  end;

end
\<close>

concept 'a sgr = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a mon = "'a sgr" + one :: 'a
concept 'a cmon = "'a mon" + assumes comm: "mult x y = mult y x"
concept 'a grp = "'a mon" + inv :: "'a \<Rightarrow> 'a"
concept 'a cgrp = "'a grp" + assumes cm: "cmon (grp.mon \<S>)"
concept 'a rng = "'a mon" + add: "'a cgrp" where carrier = carrier
  + assumes distrib: "mult x (mult\<^bsub>add\<^esub> y z) = mult\<^bsub>add\<^esub> (mult x y) (mult x z)"
concept 'a crng = "'a rng" + assumes crng_cm: "cmon (rng.mon \<S>)"
concept 'a idom = "'a crng" + assumes nontrivial: "one \<noteq> one\<^bsub>add\<^esub>"
concept 'a fld = "'a idom" + assumes units: "x \<in> carrier \<Longrightarrow> \<exists>y\<in>carrier. mult x y = one"

text \<open>units has no condition; idl has one that is about no structure, and one with a premise of
  its own.\<close>

concept_instance (in mon) units: grp
  where carrier = carrier  mult = mult  one = one  inv = "\<lambda>x. x"
  sorry

concept_instance (in rng) idl: cgrp = add
  if sub: "I \<subseteq> carrier"
    and absorb: "\<And>a b. a \<in> carrier \<Longrightarrow> b \<in> I \<Longrightarrow> mult a b \<in> I"
  for I :: "'a set"
  sorry


section \<open>What is read\<close>

text \<open>In a block: the structure of the block by a literal conjunct; by the host of an instance,
  from its destruction lemma ambient; a concept stronger than that of the block; a predicate that
  is unfolded, twice, one rule.\<close>

definition (in rng) comax :: "'a set \<Rightarrow> 'a set \<Rightarrow> bool"
  where "comax I J \<longleftrightarrow> rng \<S> \<and> (\<exists>a\<in>I. \<exists>b\<in>J. mult\<^bsub>add\<^esub> a b = one)"
definition (in rng) prime :: "'a set \<Rightarrow> bool" where "prime I \<longleftrightarrow> cgrp (idl I) \<and> one \<notin> I"
definition (in mon) dvd2 :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  where "dvd2 a b \<longleftrightarrow> cmon \<S> \<and> (\<exists>c\<in>carrier. b = mult a c)"
definition (in mon) assoc2 :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where "assoc2 a b \<longleftrightarrow> dvd2 a b \<and> dvd2 b a"

ML \<open>
  val thy = \<^theory>;
  val _ = DR.check thy \<^const_name>\<open>rng.comax\<close> ["rng.comax R I J \<Longrightarrow> rng R"];
  val _ = DR.check thy \<^const_name>\<open>rng.prime\<close> ["rng.prime R I \<Longrightarrow> rng R"];
  val _ = DR.check thy \<^const_name>\<open>mon.dvd2\<close> ["mon.dvd2 M a b \<Longrightarrow> cmon M"];
  val _ = DR.check thy \<^const_name>\<open>mon.assoc2\<close> ["mon.assoc2 M a b \<Longrightarrow> cmon M"];
\<close>

text \<open>Outside a block, each parameter: the structures of a homomorphism.  sgr_hom on the views of
  M and K gives nothing more.  What is under \<open>\<or>\<close>, \<open>\<not>\<close>, \<open>\<longrightarrow>\<close> and if is not read, nor a concept fact
  about a view of a parameter.\<close>

definition sgr_hom :: "'a sgr \<Rightarrow> 'b sgr \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool"
  where "sgr_hom M K f \<longleftrightarrow> sgr M \<and> sgr K \<and>
    (\<forall>x y. f (sgr.mult M x y) = sgr.mult K (f x) (f y))"
definition mon_hom :: "'a mon \<Rightarrow> 'b mon \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool"
  where "mon_hom M K f \<longleftrightarrow> mon M \<and> mon K \<and> sgr_hom (mon.sgr M) (mon.sgr K) f \<and>
    f (mon.one M) = mon.one K"
definition grp_hom :: "'a grp \<Rightarrow> 'b grp \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool"
  where "grp_hom G H f \<longleftrightarrow> grp G \<and> grp H \<and> mon_hom (grp.mon G) (grp.mon H) f"
definition no_conjunct :: "'a grp \<Rightarrow> 'a rng \<Rightarrow> bool"
  where "no_conjunct G R \<longleftrightarrow> (grp G \<or> rng R) \<and> \<not> cgrp G \<and> (rng R \<longrightarrow> grp G) \<and>
    (if grp G then rng R else False) \<and> mon (grp.mon G) \<and> cgrp (rng.add R)"

ML \<open>
  val thy = \<^theory>;
  val _ =
    DR.check thy \<^const_name>\<open>mon_hom\<close> ["mon_hom M K f \<Longrightarrow> mon M", "mon_hom M K f \<Longrightarrow> mon K"];
  val _ =
    DR.check thy \<^const_name>\<open>grp_hom\<close> ["grp_hom G H f \<Longrightarrow> grp G", "grp_hom G H f \<Longrightarrow> grp H"];
  val _ = DR.check thy \<^const_name>\<open>no_conjunct\<close> [];
\<close>

text \<open>What stands under \<open>\<exists>\<close>, also bounded, nested or \<open>\<exists>!\<close>, is read at a variable that stands for the
  witness, what stands under \<open>\<forall>\<close> at any value: a concept fact about a parameter gives a rule, also
  one from an instance or from a predicate that is unfolded.  Of two bounded \<open>\<exists>\<close>, one in the other,
  Bex calls the variables alike (some_unit).\<close>

definition some_grp :: "'a grp \<Rightarrow> bool" where "some_grp G \<longleftrightarrow> (\<exists>x. grp G \<and> mult\<^bsub>G\<^esub> x x = x)"
definition (in mon) has_root :: "'a \<Rightarrow> bool" where "has_root x \<longleftrightarrow> (\<exists>a\<in>carrier. cmon \<S> \<and> mult a a = x)"
definition (in mon) some_unit :: bool
  where "some_unit \<longleftrightarrow> (\<exists>a\<in>carrier. \<exists>b\<in>carrier. cmon \<S> \<and> mult a b = one)"
definition mapped :: "'a grp \<Rightarrow> 'b grp \<Rightarrow> bool" where "mapped G H \<longleftrightarrow> (\<exists>f. grp_hom G H f)"
definition inverse_homs :: "'a grp \<Rightarrow> 'b grp \<Rightarrow> bool"
  where "inverse_homs G H \<longleftrightarrow> (\<exists>f g. grp_hom G H f \<and> (\<forall>x. g (f x) = x) \<and> grp_hom H G g)"
definition (in rng) has_prime :: bool where "has_prime \<longleftrightarrow> (\<exists>I. prime I)"
definition on_mapped :: "'a grp \<Rightarrow> 'b grp \<Rightarrow> bool" where "on_mapped G H \<longleftrightarrow> mapped G H \<and> G = G"
definition every_grp :: "'a grp \<Rightarrow> bool" where "every_grp G \<longleftrightarrow> (\<forall>x. grp G \<and> mult\<^bsub>G\<^esub> x x = x)"
definition every_some :: "'a grp \<Rightarrow> bool" where "every_some G \<longleftrightarrow> (\<forall>x. \<exists>y. grp G \<and> mult\<^bsub>G\<^esub> x y = x)"
definition one_grp :: "'a grp \<Rightarrow> bool" where "one_grp G \<longleftrightarrow> (\<exists>!x. grp G \<and> mult\<^bsub>G\<^esub> x x = x)"
definition unused :: "'a grp \<Rightarrow> bool" where "unused G \<longleftrightarrow> (\<exists>n::nat. grp G)"
definition at_image :: "'a grp \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool"
  where "at_image P Q \<longleftrightarrow> (\<exists>x. Q (Suc x) \<and> grp P \<and> Q (x + x))"

ML \<open>
  val thy = \<^theory>;
  val _ = DR.check thy \<^const_name>\<open>some_grp\<close> ["some_grp G \<Longrightarrow> grp G"];
  val _ = DR.check thy \<^const_name>\<open>mon.has_root\<close> ["mon.has_root M x \<Longrightarrow> cmon M"];
  val _ = DR.check thy \<^const_name>\<open>mon.some_unit\<close> ["mon.some_unit M \<Longrightarrow> cmon M"];
  val _ = DR.check thy \<^const_name>\<open>mapped\<close> ["mapped G H \<Longrightarrow> grp G", "mapped G H \<Longrightarrow> grp H"];
  val _ =
    DR.check thy \<^const_name>\<open>inverse_homs\<close>
      ["inverse_homs G H \<Longrightarrow> grp G", "inverse_homs G H \<Longrightarrow> grp H"];
  val _ = DR.check thy \<^const_name>\<open>rng.has_prime\<close> ["rng.has_prime R \<Longrightarrow> rng R"];
  val _ =
    DR.check thy \<^const_name>\<open>on_mapped\<close> ["on_mapped G H \<Longrightarrow> grp G", "on_mapped G H \<Longrightarrow> grp H"];
  val _ = DR.check thy \<^const_name>\<open>every_grp\<close> ["every_grp G \<Longrightarrow> grp G"];
  val _ = DR.check thy \<^const_name>\<open>every_some\<close> ["every_some G \<Longrightarrow> grp G"];
  val _ = DR.check thy \<^const_name>\<open>one_grp\<close> ["one_grp G \<Longrightarrow> grp G"];
  val _ = DR.check thy \<^const_name>\<open>unused\<close> ["unused G \<Longrightarrow> grp G"];
  val _ = DR.check thy \<^const_name>\<open>at_image\<close> ["at_image P Q \<Longrightarrow> grp P"];
\<close>

text \<open>Nothing under a bounded \<open>\<forall>\<close>, which holds for an empty set, nor under an implication; nor is a
  fact about the variable of the quantifier one about a parameter, also where the two are called
  alike.\<close>

definition (in mon) every_cmon :: bool where "every_cmon \<longleftrightarrow> (\<forall>a\<in>carrier. cmon \<S>)"
definition if_eq :: "'a grp \<Rightarrow> bool" where "if_eq G \<longleftrightarrow> (\<exists>x. x = one\<^bsub>G\<^esub> \<longrightarrow> grp G)"
definition if_all :: "'a grp \<Rightarrow> bool"
  where "if_all G \<longleftrightarrow> (\<forall>x. x = one\<^bsub>G\<^esub> \<longrightarrow> grp G) \<and> (\<forall>x\<in>carrier\<^bsub>G\<^esub>. grp G) \<and> G = G"
definition some_other :: "'a grp \<Rightarrow> bool"
  where "some_other G \<longleftrightarrow> (\<exists>H::'a grp. grp H \<and> carrier\<^bsub>H\<^esub> = carrier\<^bsub>G\<^esub>)"
definition same_name :: "'a grp \<Rightarrow> bool"
  where "same_name G \<longleftrightarrow> (\<exists>G::'a grp. grp G \<and> G = G) \<and> G = G"
definition every_other :: "'a grp \<Rightarrow> bool"
  where "every_other G \<longleftrightarrow> (\<forall>G::'a grp. grp G \<and> G = G) \<and> G = G"

ML \<open>
  val thy = \<^theory>;
  val _ =
    [\<^const_name>\<open>mon.every_cmon\<close>, \<^const_name>\<open>if_eq\<close>, \<^const_name>\<open>if_all\<close>, \<^const_name>\<open>some_other\<close>,
      \<^const_name>\<open>same_name\<close>, \<^const_name>\<open>every_other\<close>]
    |> List.app (fn c => DR.check thy c []);
\<close>

text \<open>Of several facts about one parameter those are left out that another one gives by the
  definitions of the concepts; concept_fact proves them from the predicate all the same.  The
  shapes are those of is_fraction_field and algebraic_extension of the algebra library.\<close>

definition is_loc :: "'a rng \<Rightarrow> 'a set \<Rightarrow> 'b rng \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool"
  where "is_loc R S K f \<longleftrightarrow> crng R \<and> crng K \<and> mon_hom (rng.mon R) (rng.mon K) f \<and> rng R"
definition is_frac :: "'a rng \<Rightarrow> 'b rng \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool"
  where "is_frac R K f \<longleftrightarrow> idom R \<and> is_loc R carrier\<^bsub>R\<^esub> K f"
definition (in fld) subf :: "'a set \<Rightarrow> bool" where "subf F \<longleftrightarrow> cgrp (idl F) \<and> fld \<S> \<and> one \<in> F"
definition (in fld) alg_ext :: "'a set \<Rightarrow> bool" where "alg_ext F \<longleftrightarrow> subf F \<and> (\<forall>x\<in>carrier. x = x)"
definition weak_strong :: "'a rng \<Rightarrow> bool" where "weak_strong R \<longleftrightarrow> rng R \<and> (\<exists>x. idom R \<and> x = one\<^bsub>R\<^esub>)"

ML \<open>
  val thy = \<^theory>;
  val _ =
    DR.check thy \<^const_name>\<open>is_frac\<close> ["is_frac R K f \<Longrightarrow> idom R", "is_frac R K f \<Longrightarrow> crng K"];
  val _ = DR.check thy \<^const_name>\<open>fld.alg_ext\<close> ["fld.alg_ext K F \<Longrightarrow> fld K"];
  val _ = DR.check thy \<^const_name>\<open>weak_strong\<close> ["weak_strong R \<Longrightarrow> idom R"];
\<close>

lemma assumes "is_frac R K f" shows "crng R" and "rng R" and "rng K" and "idom R"
  using assms by concept_fact+
lemma assumes "fld.alg_ext K F" shows "rng K" using assms by concept_fact

text \<open>A definition written without all of its arguments is read at all that its type has, also
  one in a block, and where it stands in another definition; so is one that is a quantifier by
  itself.\<close>

definition is_endo :: "'a grp \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> bool" where "is_endo G = grp_hom G G"
definition is_grp :: "'a grp \<Rightarrow> bool" where "is_grp = grp"
definition (in grp) hom_to :: "'b grp \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool" where "hom_to = grp_hom \<S>"
definition fixed :: "'a grp \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" where "fixed G f x \<longleftrightarrow> is_endo G f \<and> f x = x"
definition some_at :: "('a \<Rightarrow> bool) \<Rightarrow> bool" where "some_at = Ex"
definition every_at :: "('a \<Rightarrow> bool) \<Rightarrow> bool" where "every_at = All"
definition at_some :: "'a grp \<Rightarrow> bool"
  where "at_some G \<longleftrightarrow> some_at (\<lambda>x. grp G \<and> mult\<^bsub>G\<^esub> x x = x)"
definition at_every :: "'a grp \<Rightarrow> bool"
  where "at_every G \<longleftrightarrow> every_at (\<lambda>x. grp G \<and> mult\<^bsub>G\<^esub> x x = x)"

ML \<open>
  val thy = \<^theory>;
  val _ = DR.check thy \<^const_name>\<open>is_endo\<close> ["is_endo G f \<Longrightarrow> grp G"];
  val _ = DR.check thy \<^const_name>\<open>is_grp\<close> ["is_grp G \<Longrightarrow> grp G"];
  val _ =
    DR.check thy \<^const_name>\<open>grp.hom_to\<close>
      ["grp.hom_to G H f \<Longrightarrow> grp G", "grp.hom_to G H f \<Longrightarrow> grp H"];
  val _ = DR.check thy \<^const_name>\<open>fixed\<close> ["fixed G f x \<Longrightarrow> grp G"];
  val _ = DR.check thy \<^const_name>\<open>at_some\<close> ["at_some G \<Longrightarrow> grp G"];
  val _ = DR.check thy \<^const_name>\<open>at_every\<close> ["at_every G \<Longrightarrow> grp G"];
\<close>

text \<open>What stands at a parameter of a predicate that is unfolded is judged as it stands in the
  definition read: an instance gives its host (rep), a family and a predicate given as an argument
  are applied first.  The family and the predicate as parameters give nothing.\<close>

definition (in mon) rep :: "'b grp \<Rightarrow> ('b \<Rightarrow> 'a) \<Rightarrow> bool" where "rep G f \<longleftrightarrow> grp_hom G units f \<and> f = f"
definition member_of :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> nat \<Rightarrow> bool" where "member_of F i \<longleftrightarrow> grp (F i) \<and> i = i"
definition constant_family :: "'a grp \<Rightarrow> bool" where "constant_family G \<longleftrightarrow> member_of (\<lambda>i. G) 0"
definition holds_of :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where "holds_of P x \<longleftrightarrow> P x \<and> x = x"
definition rng_holds :: "'a rng \<Rightarrow> bool" where "rng_holds R \<longleftrightarrow> holds_of rng R"

ML \<open>
  val thy = \<^theory>;
  val _ =
    DR.check thy \<^const_name>\<open>mon.rep\<close> ["mon.rep M G f \<Longrightarrow> grp G", "mon.rep M G f \<Longrightarrow> mon M"];
  val _ = DR.check thy \<^const_name>\<open>member_of\<close> [];
  val _ = DR.check thy \<^const_name>\<open>constant_family\<close> ["constant_family G \<Longrightarrow> grp G"];
  val _ = DR.check thy \<^const_name>\<open>holds_of\<close> [];
  val _ = DR.check thy \<^const_name>\<open>rng_holds\<close> ["rng_holds R \<Longrightarrow> rng R"];
\<close>

text \<open>The predicate concept is a concept as any other.\<close>

definition any_grp :: "'a grp \<Rightarrow> bool" where "any_grp G \<longleftrightarrow> concept G \<and> grp.inv G = id"

ML \<open>val _ = DR.check \<^theory> \<^const_name>\<open>any_grp\<close> ["any_grp G \<Longrightarrow> concept G"]\<close>


section \<open>Instances\<close>

text \<open>An instance with conditions on its parameters: each is read; one with a premise of its own
  gives nothing.  One with a quantified variable and no premise is read at any value of it: a fact
  that does not depend on the variable counts (on_fam), one about the variable itself is about no
  parameter, also where the two are called alike (on_all).\<close>

concept_instance prod: grp
  where carrier = "carrier\<^bsub>G\<^esub> \<times> carrier\<^bsub>H\<^esub>"  mult = "\<lambda>x y. x"
    one = "(one\<^bsub>G\<^esub>, one\<^bsub>H\<^esub>)"  inv = "\<lambda>x. x"
  if G: "grp G" and H: "grp H"
  for G :: "'a grp" and H :: "'b grp"
  sorry

concept_instance cnd: mon = "grp.mon G"
  if G: "b \<Longrightarrow> grp G"
  for G :: "'a grp" and b :: bool
  sorry

concept_instance fam: mon = "grp.mon (F undefined)"
  if F: "\<And>i. grp (F i)"
  for F :: "'i \<Rightarrow> 'a grp"
  sorry

definition on_prod :: "'a grp \<Rightarrow> 'b grp \<Rightarrow> bool" where "on_prod G H \<longleftrightarrow> cgrp (prod G H)"
definition on_cnd :: "'a grp \<Rightarrow> bool \<Rightarrow> bool" where "on_cnd G b \<longleftrightarrow> mon (cnd G b)"
definition on_fam :: "'a grp \<Rightarrow> bool" where "on_fam G \<longleftrightarrow> mon (fam (\<lambda>i::nat. G))"
definition on_family :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> bool" where "on_family F \<longleftrightarrow> mon (fam F)"
definition on_all :: "'a grp \<Rightarrow> bool" where "on_all i \<longleftrightarrow> mon (fam (\<lambda>H::'a grp. H)) \<and> i = i"

ML \<open>
  val thy = \<^theory>;
  val _ =
    DR.check thy \<^const_name>\<open>on_prod\<close> ["on_prod G H \<Longrightarrow> grp G", "on_prod G H \<Longrightarrow> grp H"];
  val _ = DR.check thy \<^const_name>\<open>on_cnd\<close> [];
  val _ = DR.check thy \<^const_name>\<open>on_fam\<close> ["on_fam G \<Longrightarrow> grp G"];
  val _ = DR.check thy \<^const_name>\<open>on_family\<close> [];
  val _ = DR.check thy \<^const_name>\<open>on_all\<close> [];
\<close>

text \<open>A concept fact about a view of an instance along major parents gives what the instance does,
  one of the predicate concept too; a view with a qualifier gives nothing.\<close>

concept_instance (in rng) again: rng = \<S> if same: "rng \<S>" .

definition (in mon) units_comm :: bool where "units_comm \<longleftrightarrow> cmon (grp.mon units)"
definition (in mon) units_concept :: bool where "units_concept \<longleftrightarrow> concept (mon.sgr (grp.mon units))"
definition (in mon) units_concept' :: bool where "units_concept' \<longleftrightarrow> concept units"
definition (in rng) on_add :: bool where "on_add \<longleftrightarrow> grp (rng.add again)"

ML \<open>
  val thy = \<^theory>;
  val _ = DR.check thy \<^const_name>\<open>mon.units_comm\<close> ["mon.units_comm M \<Longrightarrow> mon M"];
  val _ = DR.check thy \<^const_name>\<open>mon.units_concept\<close> ["mon.units_concept M \<Longrightarrow> mon M"];
  val _ = DR.check thy \<^const_name>\<open>mon.units_concept'\<close> ["mon.units_concept' M \<Longrightarrow> mon M"];
  val _ = DR.check thy \<^const_name>\<open>rng.on_add\<close> [];
\<close>

text \<open>What stands in the definition is read as it stands: the selector Simpset, which takes the
  view rng.mon of mkr M to M, plays no part.\<close>

axiomatization mkr :: "'a mon \<Rightarrow> 'a rng" where mkr_mon: "rng.mon (mkr M) = M"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms mkr_mon}))\<close>

definition by_selector :: "'a mon \<Rightarrow> bool" where "by_selector M \<longleftrightarrow> cmon (rng.mon (mkr M))"

ML \<open>val _ = DR.check \<^theory> \<^const_name>\<open>by_selector\<close> []\<close>

text \<open>An instance whose host a hand-written rule gives from its condition: the iff of the one
  declared after the rule does not show the host, its destruction lemma ambient has it.  The
  predicates on the two have the same rule.  A predicate on the premise of the hand-written rule
  gets nothing from that rule, for definitions are read and not rules.\<close>

consts autos :: "'a rng \<Rightarrow> 'a set \<Rightarrow> ('a \<Rightarrow> 'a) set"

concept_instance (in fld) inv_before: mon = "rng.mon \<S>" if f: "f \<in> autos \<S> F" for f F sorry
lemma autos_fld [concept_extraction]: "f \<in> autos K F \<Longrightarrow> fld K" sorry
concept_instance (in fld) inv_after: mon = "rng.mon \<S>" if f: "f \<in> autos \<S> F" for f F sorry

lemma "mon (fld.inv_before K f F) \<longleftrightarrow> fld K \<and> f \<in> autos K F" by (rule fld.inv_before)
lemma "mon (fld.inv_after K f F) \<longleftrightarrow> f \<in> autos K F" by (rule fld.inv_after)

definition (in fld) on_before where "on_before f F \<longleftrightarrow> mon (inv_before f F)"
definition (in fld) on_after where "on_after f F \<longleftrightarrow> mon (inv_after f F)"
definition by_autos :: "'a rng \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> bool" where "by_autos K f \<longleftrightarrow> f \<in> autos K {} \<and> f = f"

ML \<open>
  val thy = \<^theory>;
  val _ = DR.check thy \<^const_name>\<open>fld.on_before\<close> ["fld.on_before K f F \<Longrightarrow> fld K"];
  val _ = DR.check thy \<^const_name>\<open>fld.on_after\<close> ["fld.on_after K f F \<Longrightarrow> fld K"];
  val _ = DR.check thy \<^const_name>\<open>by_autos\<close> [];
\<close>


section \<open>Where a definition stands\<close>

text \<open>In a stock locale; the predicate of a stock locale gets no rule and is read through; its
  author declares the fact of its assumption.  In the context of an instance.\<close>

locale loc = fixes R :: "'a rng" assumes r: "rng R"
begin
definition in_loc :: "'a set \<Rightarrow> bool" where "in_loc I \<longleftrightarrow> crng R \<and> I \<noteq> {}"
end
definition by_loc :: "'a rng \<Rightarrow> 'a \<Rightarrow> bool" where "by_loc R x \<longleftrightarrow> loc R \<and> x = x"

context mon.units begin
definition in_units :: "'b grp \<Rightarrow> bool" where "in_units H \<longleftrightarrow> grp_hom H units (\<lambda>_. one)"
end

ML \<open>
  val thy = \<^theory>;
  val _ = DR.check thy \<^const_name>\<open>loc.in_loc\<close> ["loc.in_loc R I \<Longrightarrow> crng R"];
  val _ = DR.check thy \<^const_name>\<open>loc\<close> [];
  val _ = DR.check thy \<^const_name>\<open>by_loc\<close> ["by_loc R x \<Longrightarrow> rng R"];
  val _ =
    DR.check thy \<^const_name>\<open>mon.units.in_units\<close>
      ["mon.units.in_units M H \<Longrightarrow> grp H", "mon.units.in_units M H \<Longrightarrow> mon M"];
  val _ =
    DR.check_named (DR.declared_silently "concept_extraction" @{thm loc.r} thy) \<^const_name>\<open>loc\<close>
      [("loc R \<Longrightarrow> rng R", "r")];
\<close>

text \<open>In a stock class: the constant inside the class has the rule, the one that stands for it
  outside has none; a predicate defined after the class is read through the second.\<close>

class cls = fixes op :: "'a \<Rightarrow> 'a"
begin
definition cls_pred :: "'a rng \<Rightarrow> bool" where "cls_pred R \<longleftrightarrow> rng R \<and> (\<forall>x. op x = x)"
end
definition after_cls :: "'a::cls rng \<Rightarrow> bool" where "after_cls R \<longleftrightarrow> cls_pred R \<and> R = R"

ML \<open>
  val thy = \<^theory>;
  val _ =
    DR.check thy \<^const_name>\<open>cls.cls_pred\<close> ["cls.cls_pred (op1 :: 'a \<Rightarrow> 'a) R \<Longrightarrow> rng R"];
  val _ = DR.check thy \<^const_name>\<open>cls_class.cls_pred\<close> [];
  val _ = DR.check thy \<^const_name>\<open>after_cls\<close> ["after_cls R \<Longrightarrow> rng R"];
\<close>

text \<open>An overloaded definition, an inductive predicate, two that are mutually inductive and a
  recursive function: no rule, nothing read through them, and no message.\<close>

consts overloaded_pred :: "'a \<Rightarrow> bool"

ML \<open>
  val (st, warnings) =
    DR.run \<^theory>
      "overloading overloaded_rng \<equiv> \"overloaded_pred :: nat rng \<Rightarrow> bool\" begin \
      \definition overloaded_rng :: \"nat rng \<Rightarrow> bool\" where \"overloaded_rng R \<longleftrightarrow> rng R\" end\n\
      \definition on_overloaded :: \"nat rng \<Rightarrow> bool\" where \
      \  \"on_overloaded R \<longleftrightarrow> overloaded_pred R \<and> R = R\"\n\
      \inductive ind :: \"'a rng \<Rightarrow> nat \<Rightarrow> bool\" for R where \"rng R \<Longrightarrow> ind R 0\"\n\
      \definition on_ind :: \"'a rng \<Rightarrow> bool\" where \"on_ind R \<longleftrightarrow> ind R 0 \<and> R = R\"\n\
      \inductive ev :: \"'a rng \<Rightarrow> nat \<Rightarrow> bool\" and od :: \"'a rng \<Rightarrow> nat \<Rightarrow> bool\" for R where \
      \  \"rng R \<Longrightarrow> ev R 0\" | \"ev R n \<Longrightarrow> od R (Suc n)\" | \"rng R \<Longrightarrow> od R n \<Longrightarrow> ev R (Suc n)\"\n\
      \definition on_ev :: \"'a rng \<Rightarrow> bool\" where \"on_ev R \<longleftrightarrow> ev R 0 \<and> R = R\"\n\
      \fun rec :: \"'a rng \<Rightarrow> nat \<Rightarrow> bool\" where \
      \  \"rec R 0 = rng R\" | \"rec R (Suc n) = (rng R \<and> rec R n)\"\n\
      \definition on_rec :: \"'a rng \<Rightarrow> bool\" where \"on_rec R \<longleftrightarrow> rec R 0 \<and> R = R\"\n";
  val thy = Toplevel.theory_of st;
  val _ = \<^assert> (null warnings);
  val _ =
    ["overloaded_pred", "on_overloaded", "ind", "on_ind", "ev", "od", "on_ev", "rec", "on_rec"]
    |> List.app (fn c => DR.check thy (Sign.intern_const thy c) []);
\<close>


section \<open>The rule is the proposition of the lemma that states it\<close>

text \<open>Stated outside the block, the structure as a variable.  Also where a type variable of the
  predicate has a class as its sort, which the definition as the theory has it lacks; and where
  a literal conjunct and an instance give the same fact.\<close>

lemma comax_rng: fixes R :: "'a rng" (structure) assumes "rng.comax R I J" shows "rng R"
  using assms by concept_fact
lemma prime_rng: "rng.prime R I \<Longrightarrow> rng R" by concept_fact
lemma dvd2_cmon: "mon.dvd2 M a b \<Longrightarrow> cmon M" by concept_fact
lemma grp_hom_source: "grp_hom G H f \<Longrightarrow> grp G" by concept_fact
lemma is_frac_idom: "is_frac R K f \<Longrightarrow> idom R" by concept_fact

definition ordered :: "'a::linorder rng \<Rightarrow> 'a \<Rightarrow> bool" where "ordered R x \<longleftrightarrow> rng R \<and> x \<le> mult\<^bsub>R\<^esub> x x"
lemma ordered_rng: "ordered R x \<Longrightarrow> rng R" by concept_fact

definition (in rng) twice_rng :: "'a set \<Rightarrow> bool"
  where "twice_rng I \<longleftrightarrow> rng \<S> \<and> cgrp (idl I) \<and> comax I I \<and> rng \<S>"

ML \<open>
  val thy = \<^theory>;
  fun is_rule c th =
    (case DR.rules thy c of
      [{thm, ...}] =>
        \<^assert> (Concept_Reasoner.rule_prop thm aconv Concept_Reasoner.rule_prop th)
    | _ => error ("not one rule on " ^ c));
  val _ = is_rule \<^const_name>\<open>rng.comax\<close> @{thm comax_rng};
  val _ = is_rule \<^const_name>\<open>ordered\<close> @{thm ordered_rng};
  val _ = DR.check thy \<^const_name>\<open>ordered\<close> ["ordered (R :: 'a::linorder rng) x \<Longrightarrow> rng R"];
  val _ = DR.check thy \<^const_name>\<open>rng.twice_rng\<close> ["rng.twice_rng R I \<Longrightarrow> rng R"];
  (*DR.rules joins the declarations of one rule: of all so far, none is there twice*)
  val _ =
    \<^assert> (not (has_duplicates (op aconv) (Concept_Reasoner.extraction_declarations thy)));
\<close>

text \<open>The deletion of that lemma takes the rule away and says nothing.  A predicate defined on
  the other one has its rule all the same, for definitions are read and not rules; it was defined
  before the deletion (assoc2) or is defined after it.  The deletion of the strongest rule of a
  parameter leaves no weaker one behind (is_frac).\<close>

ML \<open>
  val thy = \<^theory>;
  val del = DR.declared_silently "concept_extraction del";
  val _ = DR.check (del @{thm comax_rng} thy) \<^const_name>\<open>rng.comax\<close> [];
  val _ = DR.check (del @{thm ordered_rng} thy) \<^const_name>\<open>ordered\<close> [];
  val _ =
    DR.check (del @{thm is_frac_idom} thy) \<^const_name>\<open>is_frac\<close> ["is_frac R K f \<Longrightarrow> crng K"];
  val without = del @{thm dvd2_cmon} thy;
  val _ = DR.check without \<^const_name>\<open>mon.dvd2\<close> [];
  val _ = DR.check without \<^const_name>\<open>mon.assoc2\<close> ["mon.assoc2 M a b \<Longrightarrow> cmon M"];
  val later =
    Toplevel.theory_of (#1 (DR.run without
      "definition (in mon) assoc3 where \"assoc3 a b \<longleftrightarrow> dvd2 a b \<and> dvd2 b a\""));
  val _ =
    DR.check later (Sign.intern_const later "mon.assoc3") ["mon.assoc3 M a b \<Longrightarrow> cmon M"];
\<close>


section \<open>The declaration of the author and that of the package are one rule\<close>

text \<open>A copy that the author declares after the definition is used once with the generated rule,
  at the place of that and under the author's name; so also after a merge, in both orders, with a
  theory that lacks the copy, and where two theories declare a copy each: the first of them names
  it.  The deletion takes all of them.\<close>

lemma grp_hom_source': "grp_hom K L h \<Longrightarrow> grp K" by concept_fact
lemma some_grp_grp: "some_grp G \<Longrightarrow> grp G" by concept_fact

ML \<open>
  val thy = \<^theory>;
  val hom = \<^const_name>\<open>grp_hom\<close>;
  fun named a thy' =
    DR.check_named thy' hom [("grp_hom G H f \<Longrightarrow> grp G", a), ("grp_hom G H f \<Longrightarrow> grp H", "")];
  val copy = DR.declared_silently "concept_extraction";
  val _ = named "" thy;
  val _ = named "grp_hom_source" (copy @{thm grp_hom_source} thy);
  val _ =
    DR.check_named (copy @{thm some_grp_grp} thy) \<^const_name>\<open>some_grp\<close>
      [("some_grp G \<Longrightarrow> grp G", "some_grp_grp")];

  fun covered_by thy' th =
    (case Concept_Fact.covering (Proof_Context.init_global thy') th of
      Concept_Fact.By_Rules [{name, ...}] => Long_Name.base_name (Thm_Name.short name)
    | _ => error "not covered by one rule");
  val _ = \<^assert> (covered_by thy @{thm grp_hom_source} = "");
  val _ =
    \<^assert> (covered_by (copy @{thm grp_hom_source} thy) @{thm grp_hom_source'} = "grp_hom_source");

  val with_copy = DR.child "Definition_Rules_A" [thy] (copy @{thm grp_hom_source});
  val with_other = DR.child "Definition_Rules_B" [thy] (copy @{thm grp_hom_source'});
  val without = DR.child "Definition_Rules_C" [thy] I;
  fun merged name parents = DR.child name parents I;
  val _ = named "grp_hom_source" (merged "Definition_Rules_AC" [with_copy, without]);
  val _ = named "grp_hom_source" (merged "Definition_Rules_CA" [without, with_copy]);
  val both = merged "Definition_Rules_AB" [with_copy, with_other];
  val _ = named "grp_hom_source" both;
  val _ = named "grp_hom_source" (merged "Definition_Rules_BA" [with_other, with_copy]);
  val _ =
    DR.check (DR.declared_silently "concept_extraction del" @{thm grp_hom_source} both) hom
      ["grp_hom G H f \<Longrightarrow> grp H"];
\<close>


section \<open>What the rules give in a proof\<close>

text \<open>A fact of the predicate, an assumption of the proof, gives the concept fact to concept_fact
  and to simp; without the rule it does not.\<close>

lemma assumes "rng.comax R I J" shows "rng R" using assms by concept_fact
lemma assumes "rng.prime R I" shows "rng R" using assms by concept_fact
lemma "rng.prime R I \<Longrightarrow> mon (rng.mon R)" by simp
lemma assumes "mon.rep M G f" shows "mon M" and "grp G" using assms by concept_fact+
lemma assumes "has_root\<^bsub>M\<^esub> x" shows "cmon M" using assms by concept_fact
lemma assumes "inverse_homs G H" shows "grp G" and "grp H" using assms by concept_fact+

ML \<open>
  val thy = \<^theory>;
  fun gives thy' =
    is_some (Concept_Fact.host_premise thy'
      {host = \<^prop>\<open>rng (R :: 'a rng)\<close>, conditions = [\<^prop>\<open>rng.prime (R :: 'a rng) I\<close>]});
  val _ = \<^assert> (gives thy);
  val _ = \<^assert> (not (gives (DR.declared_silently "concept_extraction del" @{thm prime_rng} thy)));
\<close>


section \<open>What is declared after a definition\<close>

text \<open>A nested concept instance with a fact of the predicate among its conditions.  After the rule
  its iff leaves the host out and xOF has no place for it; after the deletion it shows the host.
  The destruction lemma ambient is there in both.  A host that is written as a condition
  stays.\<close>

definition (in rng) radical :: "'a set \<Rightarrow> bool" where "radical I \<longleftrightarrow> cgrp (idl I) \<and> one \<notin> I"
lemma radical_rng: "rng.radical R I \<Longrightarrow> rng R" by concept_fact

concept_instance (in rng) loc_with: mon = "rng.mon \<S>" if p: "radical I" and q: "I \<noteq> {}" for I sorry
concept_instance (in rng) loc_host: mon = "rng.mon \<S>" if r: "rng \<S>" and p: "radical I" for I sorry

lemma "mon (rng.loc_with R I) \<longleftrightarrow> rng.radical R I \<and> I \<noteq> {}" by (rule rng.loc_with)
lemma "mon (rng.loc_host R I) \<longleftrightarrow> rng R \<and> rng.radical R I" by (rule rng.loc_host)
lemma "concept (rng.loc_with R I) \<Longrightarrow> rng R" by (rule rng.loc_with.ambient)
lemma assumes p: "rng.radical R I" and q: "I \<noteq> {}" shows "mon (rng.loc_with R I)"
  by (rule rng.loc_with[xOF p q])

declare radical_rng [concept_extraction del]

concept_instance (in rng) loc_without: mon = "rng.mon \<S>" if p: "radical I" and q: "I \<noteq> {}" for I sorry

lemma "mon (rng.loc_without R I) \<longleftrightarrow> rng R \<and> rng.radical R I \<and> I \<noteq> {}" by (rule rng.loc_without)
lemma "concept (rng.loc_without R I) \<Longrightarrow> rng R" by (rule rng.loc_without.ambient)
lemma assumes r: "rng R" and p: "rng.radical R I" and q: "I \<noteq> {}"
  shows "mon (rng.loc_without R I)"
  by (rule rng.loc_without[xOF r p q])

text \<open>A predicate about a view of the host does not give the host: it stays in the iff.\<close>

concept_instance (in rng) at_view: mon = "rng.mon \<S>" if p: "mon.dvd2 (rng.mon \<S>) a b" for a b sorry

lemma "mon (rng.at_view R a b) \<longleftrightarrow> rng R \<and> mon.dvd2 (rng.mon R) a b" by (rule rng.at_view)

text \<open>A global instance whose concept asks for a concept of the structure of the condition:
  after the rule nothing is left to the user; after the deletion the axioms of rng are, for base,
  and the concept fact about its additive group, for others.\<close>

concept 'a alg = "'a cgrp" + base: "'a rng"

definition (in rng) nice :: "'a set \<Rightarrow> bool" where "nice I \<longleftrightarrow> rng \<S> \<and> one \<in> I"
lemma nice_rng: "rng.nice R I \<Longrightarrow> rng R" by concept_fact

ML \<open>
  val thy = \<^theory>;
  val instance = "concept_instance over: alg where others = \"rng.add R\"  base = R \
    \if p: \"rng.nice R J\" for R :: \"'a rng\" and J";
  val _ = DR.check_subgoals thy instance [];
  val deleted = DR.declared_silently "concept_extraction del" @{thm nice_rng} thy;
  val _ =
    DR.check_subgoals deleted instance
      ["cgrp (rng.add (R :: 'a rng))",
       "\<And>x y. mult\<^bsub>rng.add (R :: 'a rng)\<^esub> x y = mult\<^bsub>rng.add R\<^esub> y x",
       "\<And>x y z. mult\<^bsub>R :: 'a rng\<^esub> x (mult\<^bsub>rng.add R\<^esub> y z) = \
       \mult\<^bsub>rng.add R\<^esub> (mult\<^bsub>R\<^esub> x y) (mult\<^bsub>R\<^esub> x z)"];
\<close>

text \<open>A concept with an assumption on the predicate: an item rule of its own for what the rule
  gives beyond the header, which gives rng of the field by its type.\<close>

ML \<open>
  val thy = \<^theory>;
  fun check_items thy0 expected =
    let
      val thy' = Toplevel.theory_of (#1 (DR.run thy0
        "concept 'a frc = top: \"'a mon\" + base :: \"'a rng\" \
        \+ assumes frac: \"is_frac base base (\<lambda>x. x)\""));
      val items = Concept_Reasoner.item_rules_of thy' (Sign.intern_const thy' "frc");
    in
      \<^assert> (eq_list (op aconv)
        (map Concept_Reasoner.rule_prop items, map (DR.as_rule thy') expected))
    end;
  val _ = check_items thy ["frc S \<Longrightarrow> idom (frc.base S)"];
  val _ =
    check_items (DR.declared_silently "concept_extraction del" @{thm is_frac_idom} thy)
      ["frc S \<Longrightarrow> crng (frc.base S)"];
\<close>

text \<open>A lemma that only repeats a generated rule is covered by it, so a tool does not declare
  it.\<close>

ML \<open>
  val _ =
    (case Concept_Fact.covering \<^context> @{thm nice_rng} of
      Concept_Fact.By_Rules [{thm, name}] =>
        \<^assert> (Thm_Name.is_empty name andalso
          Concept_Reasoner.rule_prop thm aconv Concept_Reasoner.rule_prop @{thm nice_rng})
    | _ => error "not covered by one rule");
\<close>

end
