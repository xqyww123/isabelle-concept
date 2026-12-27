(*What a goal speaks of (Concept_Match.structures) and what a rule says there
  (Concept_Match.matches): the structures and their parts, their order and their number; the
  estimates against the copies that of_concept makes; what the caller does not ask for; whether a
  concept fact holds without a condition (Concept_Match.holds)*)
theory Match_Test
  imports Match_Base
begin

declare [[ML_print_depth = 0]]

ML \<open>
structure Check =
struct

fun read ctxt (goal, facts) = {goal = map (Test.prop ctxt) goal, facts = facts};

(*the structures of a goal, in their order; with ! where one comes from the proof*)
fun structures ctxt name args expected =
  Test.check_terms ctxt name
    (Concept_Match.structures ctxt (read ctxt args) |> map (fn {term, from_proof, ...} =>
      (term, if from_proof then "!" else "")))
    (map (apfst (Test.term ctxt)) expected);

(*the parts of the structures of a goal, as concept facts, but for the predicate concept*)
fun parts ctxt name args expected =
  let val base = Concept_Type.base_name (Proof_Context.theory_of ctxt) in
    Test.check_terms ctxt name
      (Concept_Match.structures ctxt (read ctxt args) |> maps #parts
        |> map_filter (fn (C, t) => if C = base then NONE else SOME (Concept_Type.holds C t, "")))
      (map (fn s => (Test.term ctxt s, "")) expected)
  end;

fun matches ctxt args rule =
  let val {goal, facts} = read ctxt args in
    Concept_Match.matches ctxt
      {goal = goal, structures = Concept_Match.structures ctxt {goal = goal, facts = facts}} rule
  end;

(*the structure terms where a rule matches, each with the number of the missing values, and with
  - where there is no estimate, * where the estimate applies to the goal*)
fun targets ctxt name args rule expected =
  Test.check_terms ctxt name
    (matches ctxt args rule |> map (fn {part, missing, estimate, ...} =>
      (part, string_of_int missing ^
        (case Lazy.force estimate of
          NONE => "-" | SOME {applies, ...} => if applies then "*" else ""))))
    (map (apfst (Test.term ctxt)) expected);

(*the estimates of a rule*)
fun estimates ctxt name args rule expected =
  Test.check_terms ctxt name
    (matches ctxt args rule |> map_filter (fn {estimate, ...} =>
      Lazy.force estimate |> Option.map (fn {prop, ...} => (prop, ""))))
    (map (fn s => (Test.prop ctxt s, "")) expected);

(*the copy says what the rule says, both without their concept premises*)
fun nothing_new thy rule copy =
  let
    fun own t =
      Logic.strip_horn t |>> filter_out (Concept_Reasoner.is_concept_premise thy)
      |> Logic.list_implies |> Envir.beta_eta_contract;
  in Pattern.matches thy (own (Thm.prop_of rule), own copy) end;

fun says_nothing copy =
  (case Logic.strip_imp_concl copy of
    \<^Const_>\<open>Trueprop for \<^Const_>\<open>HOL.eq _ for t u\<close>\<close> => t aconv u
  | t => t aconv \<^prop>\<open>True\<close>);

(*Of every rule, where its concept premise holds: the estimate is what the copy says that
  of_concept makes with the same fact; where there is none, the copy concludes True or t = t, or
  says nothing new.  The fact is what the attribute concept_fact gives, also its hypotheses.
  Gives how many estimates there were*)
fun agree ctxt args rules =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun match rule ({concept, part, fact, estimate, ...}: Concept_Match.match) =
      let
        val prop = HOLogic.mk_Trueprop (Concept_Type.holds concept part);
        val at = " of " ^ Syntax.string_of_term ctxt (Thm.prop_of rule) ^ " at " ^
          Syntax.string_of_term ctxt part;
      in
        (case (Lazy.force estimate, Exn.result Lazy.force fact) of
          (NONE, Exn.Exn (ERROR _)) => 0
        | (_, Exn.Exn exn) => Exn.reraise exn
        | (estimate, Exn.Res th) =>
            let
              val [named] =
                Sledgehammer_Util.thms_of_name ctxt (Concept_Fact.name_of ctxt prop);
              val _ =
                Test.check ("the fact" ^ at)
                  (Pattern.equiv thy (apply2 Thm.prop_of (th, named)) andalso
                    eq_set (op aconv) (apply2 Thm.hyps_of (th, named)));
              val copy =
                Concept_Import.copy_at ctxt {first = true} Position.none
                  (Concept_Import.concept_premise thy rule) rule th
                |> the |> Thm.prop_of |> Envir.beta_eta_contract;
            in
              (case estimate of
                SOME {prop, ...} =>
                  (Test.check_terms ctxt ("the estimate" ^ at) [(prop, "")] [(copy, "")]; 1)
              | NONE =>
                  (Test.check ("no estimate" ^ at ^ ", the copy being " ^
                      Syntax.string_of_term ctxt copy)
                    (says_nothing copy orelse nothing_new thy rule copy); 0))
            end)
      end;
  in Integer.sum (maps (fn rule => map (match rule) (matches ctxt args rule)) rules) end;

end
\<close>


section \<open>Structures\<close>

subsection \<open>The variables of a goal\<close>

ML \<open>
val structures = Check.structures \<^context>;
val parts = Check.parts \<^context>;
val targets = Check.targets \<^context>;
val estimates = Check.estimates \<^context>;

val _ = structures "a parameter of the subgoal" (["\<And>k x. gp k x (ge k) = x"], []) [("par ?k", "")];
val _ = structures "a quantified variable" (["\<forall>k x. gp k x (ge k) = x"], []) [("par ?k", "")];
val _ =
  structures "a variable that the context does not fix" (["gp k x (ge k) = x"], [])
    [("par ?k", "")];
\<close>

text \<open>A goal with a schematic variable of the same name: the new ones are others, and the same in
  each term of the goal.  A type variable: an instance at two types is two structures\<close>

ML \<open>
val _ = structures "a variable of the same name" (["gt k ?k x y = z"], []) [("two ?k1 ?k", "")];
val _ =
  let
    fun of_ge t = Term.head_of t aconv \<^Const>\<open>ge\<close> andalso Term.fastype_of t = \<^Type>\<open>nat\<close>;
    val found =
      Concept_Type.fold_goal_subterms \<^context> of_ge (insert (op aconv))
        (map (Test.prop \<^context>) ["gp k x ?k = x", "ge k = x"]) [];
  in
    Test.check "the same variable in each term"
      (eq_list (op aconv) (found, [Test.term \<^context> "ge ?k1"]))
  end;

val _ =
  let
    val ctxt = Variable.add_fixes_direct ["x"] \<^context>;
    val premise = Test.prop ctxt "gp k x ?k = x";
    val ts = [Test.prop ctxt "ge k = ?k5", premise];
    val i = fold Term.maxidx_term ts ~1 + 1;
    val k = Test.term ctxt "k :: nat";
    fun collect t = (Test.check "only selected subterms" (is_Var t); cons t);
    val found = Concept_Type.fold_goal_subterms ctxt (fn t => t aconv k) collect ts [];
  in
    Test.check "the same parameters in a premise and in the goal"
      (Concept_Type.schematic_params ctxt i premise aconv Test.prop ctxt "gp ?k6 x ?k = x" andalso
       eq_list (op aconv) (found, replicate 2 (Test.term ctxt "?k6 :: nat")))
  end;

val lists = (["xs @ [] = (xs :: 'c list)", "n # ms = ms @ (ms :: nat list)"], []);
val _ =
  structures "an instance at two types" lists
    [("lst :: 'c list monoid", ""), ("lst :: nat list monoid", "")];
val _ =
  targets "a rule there" lists @{thm monoid.r_one}
    [("lst :: 'c list monoid", "0*"), ("lst :: nat list monoid", "1*")];
val _ = Test.check "estimates there" (Check.agree \<^context> lists @{thms monoid.r_one
  monoid.in_carrier monoid.no_more monoid.bounded monoid.at_one monoid.in_or_out} > 5);
\<close>

text \<open>The goal as Sledgehammer takes it, with variables for its parameters that the context does not
  fix: the rule by its name at the structure found proves the subgoal in the context as it is\<close>

ML \<open>
val _ =
  let
    val ctxt = \<^context>;
    val prop = Syntax.read_prop ctxt "\<And>k x. gp k (gp k x (ge k)) (ge k) = x";
    val (_, hyp_ts, concl_t) =
      ATP_Util.strip_subgoal (Goal.init (Thm.cterm_of ctxt prop)) 1 ctxt;
    val goal = concl_t :: hyp_ts;
    val [{concept, part, ...}] =
      Concept_Match.matches ctxt
        {goal = goal, structures = Concept_Match.structures ctxt {goal = goal, facts = []}}
        @{thm monoid.r_one};
    val name =
      "monoid.r_one[of_concept " ^
        Symbol_Pos.quote_string_qq (the (Concept_Type.text_of Roundtrip_Syntax.string_of_term ctxt
          (Concept_Type.holds concept part))) ^ "]";
  in
    Goal.prove ctxt [] [] prop (fn {context, ...} =>
      Metis_Tactic.metis_tac [] ATP_Proof_Reconstruct.default_metis_lam_trans context
        (Sledgehammer_Util.thms_of_name context name) 1)
  end;
\<close>

text \<open>variables that the context fixes\<close>

notepad
begin
  fix k l :: nat
  ML_val \<open>
    val structures = Check.structures \<^context>;
    val _ = structures "both values at one parameter" (["gp k x (ge k) = x"], []) [("par k", "")];
    val _ =
      structures "one value at two parameters" (["gp k x y = gp l x y"], [])
        [("par k", ""), ("par l", "")];
    val apart = (["gp k x (ge l) = x"], []);
    val _ = structures "the values at two parameters" apart [("par l", ""), ("par k", "")];
    val _ =
      Check.targets \<^context> "one of two values is missing at each" apart @{thm monoid.r_one}
        [("par l", "1"), ("par k", "1")];
  \<close>
end

text \<open>a goal that speaks of no structure; one that has both values of an instance, each with a
  parameter of its own\<close>

ML \<open>
val _ = structures "no structure" (["P \<longrightarrow> Q \<or> P"], []) [];
val _ = structures "parameters spread over several values" (["fa a x (gb b) = x"], []) [];
\<close>


subsection \<open>Parts\<close>

text \<open>A part is written as the selector Simpset writes it, so a family takes one place, and a rule
  on monoids has one match there.  The component of zr has no other name\<close>

ML \<open>
val inverse = (["- (- x) = (x :: int)"], []);
val _ = structures "values of a family and of a component" inverse [("zr", ""), ("int.group", "")];
val _ =
  parts "their parts" inverse
    ["ring zr", "monoid (ring.monoid zr)", "comm_group (ring.add zr)",
     "comm_monoid (group.monoid (ring.add zr))", "group (ring.add zr)",
     "monoid (group.monoid (ring.add zr))", "group int.group", "monoid int.monoid"];
val _ =
  targets "a rule on monoids" inverse @{thm monoid.r_one}
    [("ring.monoid zr", "2"), ("group.monoid (ring.add zr)", "2"), ("int.monoid", "2")];
\<close>

text \<open>Concept facts of the proof, where they share a variable or a constant with the goal.  Nothing
  can be read of a variable, so the parts of R that are none of add R are left out, and nothing
  is left of G and of F i\<close>

notepad
begin
  fix G :: "'a group" and F :: "nat \<Rightarrow> 'a group" and H and R Q :: "'b ring" and h :: "int set"
  assume G [extract_concepts]: "group G" and R [extract_concepts]: "ring R"
    and Q [extract_concepts]: "ring Q" and F [extract_concepts]: "group (F i)"
  have s [extract_concepts]: "group (group.sub G H)" sorry
  have z [extract_concepts]: "group (group.sub int.group h)" sorry
  ML_val \<open>
    val facts = @{thms G R Q F s};
    val goal =
      ["ring.plus R x y = z", "monoid.one (group.monoid G) \<in> H", "group.inv (F i) u = u"];
    val _ =
      Check.structures \<^context> "concept facts of the proof" (goal, facts)
        [("R", "!"), ("group.sub G H", "!")];
    val _ =
      Check.parts \<^context> "their parts" (goal, facts)
        ["comm_group (ring.add R)", "comm_monoid (group.monoid (ring.add R))",
         "group (ring.add R)", "monoid (group.monoid (ring.add R))", "group (group.sub G H)",
         "monoid (group.monoid (group.sub G H))"];
    val _ =
      Check.structures \<^context> "the value of a component of a variable"
        (["ring.plus R x y = z"], []) [("R", "")];
    val _ =
      Check.structures \<^context> "a field that ring shares"
        (["x \<in> monoid.carrier (ring.monoid R)"], []) [];

    (*the estimates on them, and on a substructure of an instance*)
    val rules =
      @{thms monoid.r_one monoid.in_carrier monoid.no_more monoid.bounded monoid.at_one
        monoid.in_or_out monoid.pow_one monoid.dbl_eq monoid.loops comm_monoid.l_comm
        group.inv_inv group.m_inv_inv group.finite_sub group.one_sub group.hom_two
        comm_group.swap ring.plus_one};
    val n = Check.agree \<^context> (goal, facts) rules;
    val m = Check.agree \<^context> (["h = monoid.carrier M"], @{thms z}) rules;
    val _ = Test.check "there are estimates" (n > 10 andalso m > 5);
  \<close>
end


subsection \<open>More than eight\<close>

text \<open>nine instances with the values + and 0, one with the values tf and 0\<close>

concept_instance c1: monoid where carrier = "{0::int, 1}" (transparent)  mult = "(+)" (transparent)  one = 0 (transparent) sorry
concept_instance c2: monoid where carrier = "{0::int, 2}" (transparent)  mult = "(+)" (transparent)  one = 0 (transparent) sorry
concept_instance c3: monoid where carrier = "{0::int, 3}" (transparent)  mult = "(+)" (transparent)  one = 0 (transparent) sorry
concept_instance c4: monoid where carrier = "{0::int, 4}" (transparent)  mult = "(+)" (transparent)  one = 0 (transparent) sorry
concept_instance c5: monoid where carrier = "{0::int, 5}" (transparent)  mult = "(+)" (transparent)  one = 0 (transparent) sorry
concept_instance c6: monoid where carrier = "{0::int, 6}" (transparent)  mult = "(+)" (transparent)  one = 0 (transparent) sorry
concept_instance c7: monoid where carrier = "{0::int, 7}" (transparent)  mult = "(+)" (transparent)  one = 0 (transparent) sorry
concept_instance c8: monoid where carrier = "{0::int, 8}" (transparent)  mult = "(+)" (transparent)  one = 0 (transparent) sorry
concept_instance c9: monoid where carrier = "{0::int, 9}" (transparent)  mult = "(+)" (transparent)  one = 0 (transparent) sorry

consts tf :: "int \<Rightarrow> int \<Rightarrow> int"
concept_instance tm: monoid where carrier = UNIV (transparent)  mult = tf (transparent)  one = 0 (transparent) sorry

text \<open>The value tf, which one structure has, comes before + and 0; then the structure with more
  parts.  int.group takes one place, int.monoid none.  An instance written in the goal comes first,
  where the goal has no value of it but 0 as well\<close>

ML \<open>
val crowd = [("c1", ""), ("c2", ""), ("c3", ""), ("c4", ""), ("c5", "")];
val _ =
  Check.structures \<^context> "a rare value" (["tf (a + 0) b = tf a b"], [])
    ([("tm", ""), ("zr", ""), ("int.group", "")] @ crowd);
val _ =
  Check.structures \<^context> "an instance written in the goal" (["subgroup H int.group \<Longrightarrow> 0 \<in> H"], [])
    ([("int.group", ""), ("zr", "")] @ crowd @ [("c6", "")]);
\<close>

text \<open>structures of the proof with no part take no place\<close>

notepad
begin
  fix G1 G2 G3 G4 G5 G6 G7 G8 :: "'a group" and k :: nat
  assume G [extract_concepts]: "group G1" "group G2" "group G3" "group G4" "group G5" "group G6"
    "group G7" "group G8"
  ML_val \<open>
    Check.structures \<^context> "eight variables"
      (["{G1, G2, G3, G4, G5, G6, G7, G8} = {}", "gp k x (ge k) = x"], @{thms G}) [("par k", "")];
  \<close>
end


text \<open>Structures whose concept fact cannot be proved, each with a value that it alone has, so that
  they stand first: they take no place, but 24 searches are the most\<close>

notepad
begin
  fix n :: "nat \<Rightarrow> nat"
  ML_val \<open>
    fun check k =
      Check.structures \<^context> (string_of_int k ^ " without a proof")
        (map (fn i => "cm (n " ^ string_of_int i ^ ") x y = y") (2 upto k + 1) @ ["a + 0 = (a :: int)"],
          []);
    val _ = check 1 ([("zr", ""), ("int.group", "")] @ crowd @ [("c6", "")]);
    val _ = check 23 [("zr", "")];
    val _ = check 24 [];
  \<close>
end


section \<open>Rules at the structures\<close>

subsection \<open>The estimates and the copies\<close>

text \<open>every rule at an instance written in the goal, at all its parts\<close>

ML \<open>
val rules =
  @{thms monoid.r_one monoid.in_carrier monoid.no_more monoid.bounded monoid.at_one
    monoid.in_or_out monoid.pow_one monoid.pow_mult monoid.dbl_eq monoid.dbl_one monoid.loops
    comm_monoid.l_comm group.inv_inv group.m_inv_inv group.finite_sub group.one_sub group.hom_two
    comm_group.swap ring.plus_one};
fun agree t = Check.agree \<^context> (["speaks (" ^ t ^ ")"], []) rules;
val _ =
  ["int.monoid", "int.group", "zr", "qf", "par 3", "par k", "cnd 2", "spread 1 2", "prd", "lam 5",
    "lam e", "looping", "scale", "lst :: 'c list monoid"]
  |> List.app (fn t => Test.check ("there are estimates at " ^ t) (agree t > 0));
\<close>

text \<open>values that equations of rewrites give; UNIV in a premise, and in a conclusion; a value that
  the header computes\<close>

ML \<open>
val _ = targets "m_inv at int.group" inverse @{thm group.m_inv_inv}
  [("ring.add zr", "0-"), ("int.group", "0*")];
val _ =
  estimates "its estimate" inverse @{thm group.m_inv_inv} ["- (- ?x) = (?x :: int)"];
val at_int = (["speaks int.monoid"], []);
val _ = estimates "pow at int.monoid" at_int @{thm monoid.pow_one} ["npow ?n 0 = 0"];
val _ =
  estimates "pow at an instance with a condition" (["speaks (cnd 2)"], []) @{thm monoid.pow_one}
    ["cp 2 ?n 0 = 0"];
val _ = targets "an equation of equal sides" at_int @{thm monoid.dbl_eq} [("int.monoid", "2-")];
val _ = estimates "premises with UNIV" at_int @{thm monoid.in_carrier} ["?x + 0 = (?x :: int)"];
val _ =
  estimates "a premise that is False" at_int @{thm monoid.in_or_out}
    ["(?x + 0 = (?x :: int) \<Longrightarrow> ?P) \<Longrightarrow> ?P"];
val _ = targets "a conclusion with UNIV" at_int @{thm monoid.no_more} [("int.monoid", "0-")];
val _ =
  estimates "a value that the header computes" (["speaks (field.units qf)"], [])
    @{thm monoid.no_more}
    ["finite ?H \<Longrightarrow> ?H \<subseteq> qc", "finite ?H \<Longrightarrow> ?H \<subseteq> qc - {q0}", "finite ?H \<Longrightarrow> ?H \<subseteq> qc"];
\<close>

text \<open>An equation of rewrites without end: the statement with the values alone.  That of the first
  rule has none, so it says nothing new\<close>

lemma (in monoid) loops_one: "loop_at \<S> = 0 \<Longrightarrow> mult x one = x" sorry

ML \<open>
val at_looping = (["speaks looping"], []);
val _ = targets "an equation without end" at_looping @{thm monoid.loops} [("looping", "1-")];
val _ =
  estimates "the values beside it" at_looping @{thm monoid.loops_one}
    ["loop_at looping = 0 \<Longrightarrow> ?x * 1 = (?x :: nat)"];
\<close>


subsection \<open>The concept of a rule, and the missing values\<close>

text \<open>A rule on commutative monoids matches every monoid, but has an estimate only where the
  concept holds: at int.monoid, of which no part says so, by a search; at c1 not, at c2 once it is
  proved\<close>

lemma c2_comm [concept_intro]: "comm_monoid c2" sorry

ML \<open>
val _ =
  Check.targets \<^context> "a rule on commutative monoids"
    (["speaks int.monoid", "speaks c1", "speaks c2"], []) @{thm comm_monoid.l_comm}
    [("c1", "1-"), ("c2", "1"), ("int.monoid", "1")];
\<close>

text \<open>two values are missing, one, none; UNIV is never missing.  The estimate applies where the left
  side of its conclusion may be a subterm of the goal\<close>

ML \<open>
fun at_par goal = targets goal (["speaks (par 3)", goal], []);
val _ = at_par "x = (y :: nat)" @{thm monoid.r_one} [("par 3", "2")];
val _ = at_par "gp 3 x y = z" @{thm monoid.r_one} [("par 3", "1*")];
val _ = at_par "gp 3 0 y = z" @{thm monoid.r_one} [("par 3", "1")];
val _ = at_par "gp 3 (gp 3 x y) (ge 3) = z" @{thm monoid.r_one} [("par 3", "0*")];
val _ = at_par "gp 3 x (ge 3) = z" @{thm monoid.in_carrier} [("par 3", "1*")];
val _ = targets "a carrier UNIV" at_int @{thm monoid.in_carrier} [("int.monoid", "2")];
\<close>

text \<open>A conclusion is taken apart into atoms as the simplifier of HOL takes a theorem apart for
  rewrite rules, at \<longrightarrow>, \<and>, \<forall>, bounded \<forall> and if, a variable that \<forall> opens apart from those
  of the conclusion: the estimate applies where one atom that says something does, and says nothing
  where every atom does.  An atom \<not> P applies where P may be a subterm of the goal: the simplifier
  takes it as P = False\<close>

context monoid
begin
lemma one_ball: "\<forall>x\<in>carrier. mult x one = x" sorry
lemma one_all: "\<forall>x. mult x one = x" sorry
lemma one_imp: "x \<in> carrier \<longrightarrow> mult x one = x" sorry
lemma one_conj: "one \<in> carrier \<and> mult x one = x" sorry
lemma one_if: "if x \<in> carrier then mult x one = x else x = one" sorry
lemma comm_ball: "\<forall>x\<in>carrier. \<forall>y. y \<in> carrier \<longrightarrow> mult x y = mult y x" sorry
lemma one_other: "\<forall>y. mult x one = mult y one" sorry
lemma refl_all: "\<forall>x. mult x one = mult x one" sorry
lemma refl_imp: "x \<in> carrier \<longrightarrow> mult x one = mult x one" sorry
lemma refl_if: "if x \<in> carrier then mult x one = mult x one else True" sorry
lemma refl_conj: "mult x one = mult x one \<and> mult x one = x" sorry
lemma refl_one_in: "mult x one = mult x one \<and> one \<in> carrier" sorry
lemma infinite: "\<not> finite carrier" sorry
end

ML \<open>
val par_one = (["speaks (par 3)", "gp 3 x (ge 3) = z"], []);
val _ = targets "bounded \<forall>" par_one @{thm monoid.one_ball} [("par 3", "1*")];
val _ = targets "\<forall>" par_one @{thm monoid.one_all} [("par 3", "0*")];
val _ = targets "\<longrightarrow>" par_one @{thm monoid.one_imp} [("par 3", "1*")];
val _ = targets "\<and>" par_one @{thm monoid.one_conj} [("par 3", "1*")];
val _ = targets "if" par_one @{thm monoid.one_if} [("par 3", "1*")];
val _ = at_par "gp 3 x y = z" @{thm monoid.comm_ball} [("par 3", "1*")];
val _ = at_par "gp 3 x 0 = z" @{thm monoid.one_ball} [("par 3", "2")];
val _ = targets "\<forall> beside a variable of the conclusion" par_one @{thm monoid.one_other}
  [("par 3", "0*")];
val _ = targets "\<forall> of t = t" par_one @{thm monoid.refl_all} [("par 3", "0-")];
val _ = targets "\<longrightarrow> to t = t" par_one @{thm monoid.refl_imp} [("par 3", "1-")];
val _ = targets "if of t = t and True" par_one @{thm monoid.refl_if} [("par 3", "1-")];
val _ = targets "\<and> of t = t and an equation" par_one @{thm monoid.refl_conj} [("par 3", "0*")];
val _ =
  targets "\<and> of t = t, t in the goal, and an atom that does not apply" par_one
    @{thm monoid.refl_one_in} [("par 3", "1")];
val _ = at_par "finite gc \<longrightarrow> P" @{thm monoid.infinite} [("par 3", "0*")];
val _ = at_par "\<not> finite gc" @{thm monoid.infinite} [("par 3", "0*")];
val _ = at_par "gc = {}" @{thm monoid.infinite} [("par 3", "0")];
\<close>

text \<open>An equation pow scale n x = int n * x of rewrites is there where the goal has its right side
  at some n and x\<close>

ML \<open>
fun at_scale goal = targets goal (["speaks scale", goal], []);
val _ = at_scale "P \<longrightarrow> P" @{thm monoid.pow_mult} [("scale", "1")];
val _ =
  at_scale "int (k + l) * x = int k * y" @{thm monoid.pow_mult}
    [("ring.monoid zr", "0-"), ("group.monoid (ring.add zr)", "0-"), ("scale", "0*")];
\<close>

text \<open>a value that the goal has as a rule of concept_import_simp writes it, or that the rule makes
  UNIV\<close>

lemma ge_3: "ge 3 = 6" and gc_UNIV: "gc = UNIV" sorry

ML \<open>
fun at_par_now ctxt goal = Check.targets ctxt goal (["speaks (par 3)", goal], []);
val _ = at_par_now \<^context> "f x (6 :: nat) = y" @{thm monoid.dbl_one} [("par 3", "1")];
val _ = at_par_now \<^context> "P \<longrightarrow> P" @{thm monoid.no_more} [("par 3", "1")];
\<close>

declare ge_3 [concept_import_simp] gc_UNIV [concept_import_simp]

ML \<open>
val _ = at_par_now \<^context> "f x (6 :: nat) = y" @{thm monoid.dbl_one} [("par 3", "0")];
val _ = at_par_now \<^context> "f x (ge 3) = y" @{thm monoid.dbl_one} [("par 3", "0")];
val _ = at_par_now \<^context> "f x (5 :: nat) = y" @{thm monoid.dbl_one} [("par 3", "1")];
val _ = at_par_now \<^context> "P \<longrightarrow> P" @{thm monoid.no_more} [("par 3", "0-")];
\<close>

declare ge_3 [concept_import_simp del] gc_UNIV [concept_import_simp del]

text \<open>a rule of concept_import_simp on every structure gives no value that could be missing\<close>

lemma dbl_mult: "dbl S x = monoid.mult S x x" sorry

ML \<open>
val has_both = (["gp 3 x (ge 3) = x"], []);
val _ = Check.targets \<^context> "without the rule" has_both @{thm monoid.dbl_one} [("par 3", "0")];
\<close>

declare dbl_mult [concept_import_simp]

ML \<open>
val _ = Check.targets \<^context> "with the rule" has_both @{thm monoid.dbl_one} [("par 3", "0*")];
val _ =
  Check.estimates \<^context> "its estimate" has_both @{thm monoid.dbl_one}
    ["gp 3 (ge 3) (ge 3) = ge 3"];
\<close>

declare dbl_mult [concept_import_simp del]

text \<open>a permutative rule of concept_import_simp is not followed, and the others still are\<close>

consts bin :: "'a monoid \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a"
lemma bin_comm: "bin S x y = bin S y x" sorry
lemma (in monoid) bin_one: "x \<in> carrier \<Longrightarrow> mult (bin \<S> x y) one = bin \<S> y x" sorry

declare bin_comm [concept_import_simp]

ML \<open>
val _ =
  Check.estimates \<^context> "beside a permutative rule" at_int @{thm monoid.bin_one}
    ["bin int.monoid ?x ?y + 0 = bin int.monoid ?y ?x"];
\<close>

declare bin_comm [concept_import_simp del]


subsection \<open>What is not asked for\<close>

text \<open>a search starts where an estimate is asked for whose concept is in no part, and not before;
  nor does a rule of another kind of structure match, or one without a concept premise\<close>

ML \<open>
val _ =
  let
    val ctxt = \<^context>;
    val goal = [Syntax.read_prop ctxt "speaks int.monoid"];
    val args = {goal = goal, structures = Concept_Match.structures ctxt {goal = goal, facts = []}};
    (*searches are counted, and none is made*)
    val searches = Unsynchronized.ref 0;
    val matches = Concept_Match.matches (Concept_Type.with_search_counter searches ctxt) args;
    val [{missing = 1, estimate, ...}] = matches @{thm comm_monoid.l_comm};
    val _ = Test.check "a match starts no search" (! searches = 0);
    val _ = Exn.result Lazy.force estimate;
    val _ = Test.check "an estimate starts one" (! searches = 1);
  in
    Test.check "none on another type" (null (matches @{thm ring.plus_one}));
    Test.check "none without a concept premise" (null (matches @{thm refl}))
  end;
\<close>


subsection \<open>Instances with clauses that are not transparent\<close>

text \<open>A leaf that does not unfold stays as it is written, in an estimate as in the copy that
  of_concept makes: at wm, no clause of which is transparent, every copy says nothing new and no
  estimate is made; at wn, whose clause one alone is, the estimates are the copies.  A value finds
  a structure as the user's simp reads it: vo finds wn alone; vp (monoid.one wm), with the leaf
  of wm below its head, finds wp, whose clauses are transparent\<close>

consts vm :: "int \<Rightarrow> int \<Rightarrow> int"  vo :: int  vp :: "int \<Rightarrow> int"

setup \<open>fn thy =>
  let
    fun def n wh thy =
      Concept_Type.define_instance (Proof_Context.init_global thy)
        {family = NONE, name = Binding.name n, define = true,
         concept = ([\<^typ>\<open>int\<close>], \<^type_name>\<open>monoid\<close>), params = [],
         where_ =
          map (fn (mark, (x, t)) => (mark, ([(x, Position.none)], t))) wh,
         premises = [], conditions = NONE} thy
      |> (fn {define, ...} => define [] thy)
      |> snd;
  in
    thy
    |> def "wm" [(false, ("carrier", "UNIV")), (false, ("mult", "vm")), (false, ("one", "vo"))]
    |> def "wn" [(false, ("carrier", "UNIV")), (false, ("mult", "vm")), (true, ("one", "vo"))]
  end\<close>

lemma wm_monoid: "monoid wm" and wn_monoid: "monoid wn" sorry

text \<open>their facts in the intro table, as the instance command puts those of an instance\<close>

setup \<open>
  fold (fn th => Concept_Reasoner.add_instance_entries Position.none {rule = th, theorem = th})
    @{thms wm_monoid wn_monoid}\<close>

concept_instance wp: "int monoid"
  where carrier = UNIV (transparent)  mult = vm (transparent)  one = "vp (monoid.one wm)" (transparent)
  sorry

ML \<open>
val at_wm = (["speaks wm"], []) and at_wn = (["speaks wn"], []);
val _ = Check.structures \<^context> "an instance whose leaves do not unfold" at_wm [("wm", "")];
val _ =
  Check.structures \<^context> "the value vo, which unfolds at wn alone" (["vo = x"], []) [("wn", "")];
val _ =
  Check.structures \<^context> "the value of one at wp, with a leaf of wm below its head"
    (["vp (monoid.one wm) = x"], []) [("wp", ""), ("wm", "")];
val _ = Test.check "no estimate at wm" (Check.agree \<^context> at_wm rules = 0);
(*the reads of mult and one, which stay, are values that the goal does not have*)
val _ = Check.targets \<^context> "r_one at wm" at_wm @{thm monoid.r_one} [("wm", "2-")];
val _ = Test.check "estimates at wn" (Check.agree \<^context> at_wn rules > 0);
val _ =
  Check.estimates \<^context> "r_one at wn" at_wn @{thm monoid.r_one} ["monoid.mult wn (monoid.mult wn ?x vo) vo = ?x"];
\<close>


subsection \<open>Values that are abstractions\<close>

text \<open>The body of a value that is an abstraction finds no structure: that of pow at scale,
  (*) (int ?n), would find scale at every product int n * y.  Here only zr is found, by its field
  mult\<close>

ML \<open>
val _ =
  Check.structures \<^context> "the body of an abstraction" (["int n * y = z"], []) [("zr", "")];
\<close>


subsection \<open>Values and structures up to beta and eta\<close>

text \<open>The value of a rewrites equation at a parameter given as an abstraction is beta-eta
  normal, as the goal's subterms are: tag at sh (\<lambda>n. n * 3) is \<lambda>k. (k + 1) * 3, which the
  goal has\<close>

consts tag :: "'a monoid \<Rightarrow> nat \<Rightarrow> nat"

concept_instance sh: "nat monoid"
  where carrier = UNIV (transparent)  mult = "(+)" (transparent)  one = 0 (transparent)
  rewrites tg: "tag (sh f) k = f (k + 1)"
  for f :: "nat \<Rightarrow> nat"
  sorry

lemma (in monoid) tg_rule: "tag \<S> 0 = 1" sorry

ML \<open>
val _ =
  Test.check "the value of tag at sh (\<lambda>n. n * 3)"
    (eq_option (op aconv)
      (Concept_Type.value_by_rewrites \<^context> \<^term>\<open>tag (sh (\<lambda>n. n * 3))\<close>,
        SOME \<^term>\<open>\<lambda>k::nat. (k + 1) * 3\<close>));
val _ =
  Check.targets \<^context> "tg_rule at sh (\<lambda>n. n * 3)"
    (["speaks (sh (\<lambda>n. n * 3))", "(j + 1) * 3 = (y :: nat)"], []) @{thm monoid.tg_rule}
    [("looping", "0-"), ("sh (\<lambda>n. n * 3)", "0*")];
\<close>

text \<open>The same where the parameter is applied to a bound variable in the value: cnt at
  bq (\<lambda>x. x < 20) is \<lambda>n. card {x. x < n \<and> x < 20}, which the goal has\<close>

consts cnt :: "'a monoid \<Rightarrow> nat \<Rightarrow> nat"

concept_instance bq: "nat monoid"
  where carrier = "Collect P" (transparent)  mult = "(+)" (transparent)  one = 0 (transparent)
  rewrites cnt: "cnt (bq P) n = card {x. x < n \<and> P x}"
  for P :: "nat \<Rightarrow> bool"
  sorry

lemma (in monoid) cnt_le: "cnt \<S> n \<le> n" sorry

ML \<open>
val _ =
  Check.targets \<^context> "cnt_le at bq (\<lambda>x. x < 20)"
    (["card {x. x < 10 \<and> x < (20::nat)} = k \<and> (b::nat) \<in> {x. x < 20}"], [])
    @{thm monoid.cnt_le} [("bq (\<lambda>x. x < 20)", "0"), ("bq (\<lambda>x. x < 10 \<and> x < 20)", "1")];
\<close>

text \<open>A structure found by a value whose parameter the match binds eta-long is listed once:
  bp ?Q, by the values of carrier and of one\<close>

concept_instance bp: "nat monoid"
  where carrier = "{x. P x \<and> 0 < x}" (transparent)  mult = "(+)" (transparent)
    one = "SOME x. P x" (transparent)
  for P :: "nat \<Rightarrow> bool"
  sorry

ML \<open>
val at_bp = (["(a::nat) \<in> {x. Q x \<and> 0 < x} \<and> b = (SOME x. Q x)"], []);
val _ =
  Check.structures \<^context> "bp by two values" at_bp
    [("bp ?Q", ""), ("bq (\<lambda>x. ?Q x \<and> 0 < x)", "")];
val _ =
  Check.targets \<^context> "one_in at bp" at_bp @{thm monoid.one_in}
    [("bp ?Q", "0*"), ("bq (\<lambda>x. ?Q x \<and> 0 < x)", "0*")];
\<close>



section \<open>Whether a concept fact holds without a condition\<close>

ML \<open>
val _ =
  Test.check "monoid int.monoid holds" (Concept_Match.holds \<^context> \<^prop>\<open>monoid int.monoid\<close>);
val _ =
  Test.check "monoid (cnd ?n) does not, which needs 0 < ?n"
    (not (Concept_Match.holds \<^context> (Test.prop \<^context> "monoid (cnd ?n)")));
\<close>

end
