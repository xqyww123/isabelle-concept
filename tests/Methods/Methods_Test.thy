theory Methods_Test
  imports Concept.Concept
begin

text \<open>Design B 10: proof methods and the concept premises of a rule.  No method discharges
  them: a concept premise that no chained fact fills is left as a subgoal, in front of the
  subgoals the method makes, without a case name.  cases and induct pick a rule by its first own
  premise and skip chained concept facts and \<open>_\<close>.  Each check is an assertion.\<close>

ML \<open>
  (*each check written to methods_test.out next to this theory; a failed one stops the build*)
  val out_path =
    Path.append (Resources.master_directory \<^theory>) (Path.basic "methods_test.out");
  val lines = Unsynchronized.ref ([]: string list);
  fun out s =
    (Unsynchronized.change lines (cons s); File.write out_path (cat_lines (rev (! lines)) ^ "\n"));
  fun check name b =
    if b then out ("ok   " ^ name) else (out ("FAIL " ^ name); error ("Check failed: " ^ name));

  (*the proof state after using facts and the method on the goals, as Isar runs it*)
  fun run ctxt facts method goals =
    let
      val props = map (Syntax.read_prop ctxt) goals;
      (*the variables of the goals declared, so that the method reads them at their types*)
      val ctxt' =
        ctxt
        |> fold (fold Thm.declare_hyps o Thm.chyps_of) facts
        |> fold Variable.declare_term props;
      val (text, _) = Method.read_closure_input ctxt' (Input.string method);
    in
      Proof.theorem NONE (K I) (map (fn t => [(t, [])]) props) ctxt'
      |> Proof.using [[(facts, [])]]
      |> Proof.proof (SOME (text, Position.no_range))
      |> Seq.the_result "run"
    end;

  fun fails ctxt facts method goals = not (can (run ctxt facts method) goals);

  fun subgoals st = Thm.prems_of (#goal (Proof.goal st));

  fun case_names st = map #1 (Proof_Context.dest_cases NONE (Proof.context_of st));

  (*whether the proposition is a concept fact of the concept with this predicate*)
  fun is_concept_goal ctxt c t =
    Concept.is_concept_prop ctxt t andalso
      (case Term.head_of (HOLogic.dest_Trueprop (Logic.strip_assums_concl t)) of
        Const (c', _) => c' = c
      | _ => false);
\<close>


section \<open>Fixtures\<close>

concept 'a mon = car :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + e :: 'a
  + assumes e_in: "e \<in> car" and closed: "x \<in> car \<Longrightarrow> y \<in> car \<Longrightarrow> op x y \<in> car"

context mon
begin

inductive pw :: "'a \<Rightarrow> bool" where
  base: "pw e" | step: "pw x \<Longrightarrow> pw (op x x)"

text \<open>a second predicate whose rules also begin with the concept premise: a rule picked by
  that premise could be either\<close>

inductive qw :: "'a \<Rightarrow> bool" where
  qbase: "qw e"

end

concept_instance zm: "nat mon" where car = "UNIV" (transparent) op = "(+)" (transparent) e = "0" (transparent) by -

lemma memD: "mon S \<Longrightarrow> x \<in> mon.car S \<Longrightarrow> mon.op S x x \<in> mon.car S"
  by (rule mon.closed)

lemma memE: "mon S \<Longrightarrow> x \<in> mon.car S \<Longrightarrow> (mon.op S x x \<in> mon.car S \<Longrightarrow> P) \<Longrightarrow> P"
  by (blast dest: memD)

ML \<open>
  (*a rule as a block stores it: its only premise a concept premise of mon*)
  fun one_mon_premise ctxt th =
    (case Thm.prems_of th of [p] => is_concept_goal ctxt \<^const_name>\<open>mon\<close> p | _ => false);

  (*a theorem as a block hands it to the caller: no premise, the block's assumption as hyp*)
  fun local_form ctxt th =
    Thm.no_prems th andalso
      (case Thm.hyps_of th of [h] => is_concept_goal ctxt \<^const_name>\<open>mon\<close> h | _ => false);

  (*the local forms that inductive_simps gives in lthy*)
  fun simps_results lthy props =
    maps #2 (#1 (Inductive.inductive_simps_cmd {verbose = false}
      [(Binding.empty_atts, props)] lthy));
\<close>


section \<open>The rules and the four functions that Minilang reads (INDEX 5.5)\<close>

ML \<open>
  (*the types written as Minilang's library/concept_hooks.ML writes them*)
  val _ :
    {concept_positions: Proof.context -> thm -> int list,
     consumes: Proof.context -> thm -> int} =
    {concept_positions = Concept.concept_positions, consumes = #consumes oo Rule_Cases.concept_get};
  val _ :
    {cases_candidates: Proof.context -> thm list -> term option list list ->
       {rule_fact: thm option, facts: thm list, candidates: thm list},
     induct_candidates: Proof.context -> Proof.context -> thm list -> term option list list ->
       thm list list} =
    {cases_candidates = Induct.cases_candidates, induct_candidates = Induct.induct_candidates};

  val ctxt = \<^context>;
  val {positions, consumes, own_consumes, ...} = Rule_Cases.concept_get ctxt @{thm mon.pw.induct};
  val _ = check "pw.induct: the concept premise first" (positions = [1]);
  val _ = check "pw.induct: consumes counts the concept premise" (consumes = 2 andalso own_consumes = 1);
  val _ = check "memE: the main premise is the first own premise"
    (Concept.major_prem_position ctxt @{thm memE} = 2);
  val _ = check "memE as an elim rule of Classical: that premise first"
    (let val own = nth (Thm.prems_of @{thm memE}) 1
     in Thm.major_prem_of (Concept.kind_make_elim ctxt Bires.elim_kind @{thm memE}) aconv own end);
  val _ = check "no concept premise in a rule of Main" (Concept.concept_positions ctxt @{thm conjE} = []);
\<close>


section \<open>cases and induct in the block\<close>

context mon
begin

ML \<open>
  val ctxt = \<^context>;
  val pw_x = Thm.assume (Thm.cterm_of ctxt (HOLogic.mk_Trueprop (Syntax.read_term ctxt "pw x")));
  val goal = "x \<in> car";

  (*picked by the own premise pw x, not by the concept fact: the rules of qw are not candidates*)
  val _ = check "induct candidates skip the concept fact"
    (case Induct.induct_candidates ctxt ctxt [@{thm mon_axiom}, pw_x] [] of
      [[r]] => Thm.eq_thm_prop (r, @{thm pw.induct})
    | _ => false);
  val _ = check "induct candidates skip _"
    (case Induct.induct_candidates ctxt ctxt [Drule.asm_rl, pw_x] [] of
      [[r]] => Thm.eq_thm_prop (r, @{thm pw.induct})
    | _ => false);
  val _ = check "cases: _ is never the rule fact"
    (is_none (#rule_fact (Induct.cases_candidates ctxt [Drule.asm_rl, pw_x] [])));

  (*the concept fact fills the concept premise: only the cases are left*)
  val st = run ctxt [@{thm mon_axiom}, pw_x] "induct" [goal];
  val _ = check "induct with the concept fact: two cases, two subgoals"
    (case_names st = ["base", "step"] andalso length (subgoals st) = 2);

  (*_ leaves the concept premise: it is the first subgoal, without a case*)
  val st = run ctxt [Drule.asm_rl, pw_x] "induct" [goal];
  val _ = check "induct with _: the concept premise is the first subgoal"
    (case_names st = ["base", "step"] andalso
      (case subgoals st of
        p :: _ :: _ :: [] => is_concept_goal ctxt \<^const_name>\<open>mon\<close> p
      | _ => false));

  val st = run ctxt [Drule.asm_rl, pw_x] "cases" [goal];
  val _ = check "cases with _: the concept premise is the first subgoal"
    (case_names st = ["base", "step"] andalso
      (case subgoals st of
        p :: _ :: _ :: [] => is_concept_goal ctxt \<^const_name>\<open>mon\<close> p
      | _ => false));

  (*the facts fill the positions from the left: pw x does not fit the concept premise*)
  val _ = check "induct: pw x alone does not fit the concept premise"
    (fails ctxt [pw_x] "induct rule: pw.induct" [goal]);
\<close>

lemma blk_d: assumes "pw x" shows "x \<in> car"
  using mon_axiom assms by induct (auto intro: e_in closed)

lemma blk_underscore: assumes "pw x" shows "x \<in> car"
  using _ assms
proof induct
  show "mon \<S>" by (rule mon_axiom)
next
  case base
  text \<open>rule leaves the concept premise of e_in as a subgoal (design B 10)\<close>
  show ?case by (rule e_in) (rule mon_axiom)
next
  case (step x)
  then show ?case by (auto intro: closed)
qed

end


section \<open>At an instance and at theory level\<close>

context zm
begin

lemma ins_c: assumes "pw x" shows "even x"
  using zm assms by induct auto

end

lemma thy_underscore: assumes "mon.pw zm x" shows "even x"
  using _ assms
proof induct
  show "mon zm" by (rule zm)
qed auto


section \<open>erule, drule, frule: the main premise is the first own premise\<close>

ML \<open>
  val ctxt = \<^context>;
  val a_in = Thm.assume (Thm.cterm_of ctxt (HOLogic.mk_Trueprop
    (Syntax.read_term ctxt "(a::nat) \<in> mon.car zm")));
  (*subgoals after the method: the concept premise mon zm first*)
  fun first_is_mon_zm st =
    (case subgoals st of
      p :: _ => Logic.strip_assums_concl p aconv HOLogic.mk_Trueprop (Syntax.read_term ctxt "mon zm")
    | [] => false);
  val _ = check "erule memE: mon zm first, then the case"
    (let val st = run ctxt [] "erule memE" ["(a::nat) \<in> mon.car zm \<Longrightarrow> Q"]
     in first_is_mon_zm st andalso length (subgoals st) = 2 end);
  val _ = check "drule memD: mon zm first"
    (let val st = run ctxt [] "drule memD" ["(a::nat) \<in> mon.car zm \<Longrightarrow> Q"]
     in first_is_mon_zm st andalso length (subgoals st) = 2 end);
  val _ = check "frule memD: mon zm first"
    (let val st = run ctxt [] "frule memD" ["(a::nat) \<in> mon.car zm \<Longrightarrow> Q"]
     in first_is_mon_zm st andalso length (subgoals st) = 2 end);
\<close>

text \<open>Classical takes the first own premise of a dest rule as its main premise, and proves the
  concept premise as any other (on stock the main premise would be mon ?S, which no fact gives)\<close>

lemma "(a::nat) \<in> mon.car zm \<Longrightarrow> mon.op zm a a \<in> mon.car zm"
  by (blast dest: memD intro: zm)

declare memE [elim?]

ML \<open>
  val ctxt = \<^context>;
  val a_in = Thm.assume (Thm.cterm_of ctxt (HOLogic.mk_Trueprop
    (Syntax.read_term ctxt "(a::nat) \<in> mon.car zm")));
  val _ = check "elim? of Context_Rules: memE with its first own premise first"
    (exists (fn r => Thm.eq_thm_prop (r, Concept.kind_make_elim ctxt Bires.elim_query_kind @{thm memE}))
      (flat (Context_Rules.find_rules ctxt false [a_in] (Syntax.read_prop ctxt "Q"))));
\<close>


section \<open>Which premises are concept premises; what a rule consumes\<close>

text \<open>design B 0: a premise whose own premises conclude a concept fact is not a concept
  premise\<close>

lemma excl: "(mon S \<Longrightarrow> mon T) \<Longrightarrow> mon S \<Longrightarrow> mon T"
  by blast

lemma lc [consumes 1]: "mon S \<Longrightarrow> x \<in> mon.car S \<Longrightarrow> (x = x \<Longrightarrow> Q) \<Longrightarrow> Q"
  by blast

lemma lc2 [consumes 2]: "x \<in> mon.car S \<Longrightarrow> mon S \<Longrightarrow> (x = x \<Longrightarrow> Q) \<Longrightarrow> Q"
  by blast

lemma pc [cases pred: Set.member]: "mon S \<Longrightarrow> x \<in> mon.car S \<Longrightarrow> (x = x \<Longrightarrow> Q) \<Longrightarrow> Q"
  by blast

lemma pc0 [cases pred: Set.member]: "x \<in> X \<Longrightarrow> (x = x \<Longrightarrow> Q) \<Longrightarrow> Q"
  by blast

ML \<open>
  val ctxt = \<^context>;
  val _ = check "B 0: the premise mon S ==> mon T is no concept premise"
    (Concept.concept_positions ctxt @{thm excl} = [2]);
  (*consumes n counts own premises; stored are the positions up to the n-th of them, the concept
    premises in front of the (n+1)-th included*)
  val _ = check "consumes 1 written: stored 2, the concept premise in front included"
    (Rule_Cases.get_consumes @{thm lc} = 2 andalso #own_consumes (Rule_Cases.concept_get ctxt @{thm lc}) = 1);
  val _ = check "consumes 2 written, two own premises: all three positions"
    (Rule_Cases.get_consumes @{thm lc2} = 3 andalso #own_consumes (Rule_Cases.concept_get ctxt @{thm lc2}) = 2);
  val _ = check "cases pred without consumes: up to the first own premise"
    (Rule_Cases.get_consumes @{thm pc} = 2);
  val _ = check "cases pred without consumes and without concept premise: 1, as stock"
    (Rule_Cases.get_consumes @{thm pc0} = 1);
  val _ = check "an untagged rule: the concept premise in front is within consumes"
    (#consumes (Rule_Cases.concept_get ctxt @{thm memE}) = 1);
\<close>


section \<open>case_tac, coinduction, inductive_cases\<close>

context mon
begin

coinductive inf :: "'a \<Rightarrow> bool" where
  more: "inf (op x x) \<Longrightarrow> inf x"

ML \<open>
  val ctxt = \<^context>;
  fun first_is_concept st =
    (case subgoals st of
      p :: _ => is_concept_goal ctxt \<^const_name>\<open>mon\<close> p
    | [] => false);
  val _ = check "case_tac with pw.cases: the concept premise first"
    (let val st = run ctxt [] "case_tac x rule: pw.cases" ["pw x \<Longrightarrow> x \<in> car"]
     in first_is_concept st andalso length (subgoals st) = 4 end);
  val _ = check "coinduction: the concept premise first"
    (first_is_concept (run ctxt [] "coinduction arbitrary: x" ["inf x"]));
\<close>

lemma "inf x"
proof (coinduction arbitrary: x)
  show "mon \<S>" by (rule mon_axiom)
qed auto

end

inductive_cases pw_zmE: "mon.pw zm (Suc 0)"


section \<open>using h alone; induction, which passes the rule to its hook of the cases\<close>

context mon
begin

fun pf :: "nat \<Rightarrow> 'a" where
  "pf 0 = e" | "pf (Suc n) = op (pf n) (pf n)"

ML \<open>
  val ctxt = \<^context>;
  val pw_x = Thm.assume (Thm.cterm_of ctxt (HOLogic.mk_Trueprop (Syntax.read_term ctxt "pw x")));
  val goal = "x \<in> car";
  fun first_is_concept st =
    (case subgoals st of
      p :: _ => is_concept_goal ctxt \<^const_name>\<open>mon\<close> p
    | [] => false);
  (*whether the case has a group of assumptions named IH*)
  fun has_IH st name =
    (case AList.lookup (op =) (Proof_Context.dest_cases NONE (Proof.context_of st)) name of
      SOME (Rule_Cases.Case {assumes, ...}) => AList.defined (op =) assumes "IH"
    | NONE => false);

  (*the facts fill the positions: pw x falls on the concept premise, and pw.induct is dropped;
    induct goes on to the rules of the types, as stock does where a fact does not fit*)
  val _ = check "using pw x alone: induct does not take pw.induct"
    (case_names (run ctxt [pw_x] "induct" [goal]) <> ["base", "step"]);
  val _ = check "using pw x alone: cases falls back to case_split"
    (case_names (run ctxt [pw_x] "cases" [goal]) = ["True", "False"]);

  (*a rule with case names and no consumes written: the concept premise in front is stored as consumed*)
  val _ = check "pf.induct: the concept premise first, stored as consumed"
    (Concept.concept_positions ctxt @{thm pf.induct} = [1] andalso
      Rule_Cases.get_consumes @{thm pf.induct} = 1 andalso
      #consumes (Rule_Cases.concept_get ctxt @{thm pf.induct}) = 1);
  val st = run ctxt [] "induction n rule: pf.induct" ["pf n \<in> car"];
  val _ = check "induction with pf.induct: the step has IH, the concept premise first"
    (has_IH st "2" andalso first_is_concept st);

  (*the rule of the predicate: the concept premise within consumes*)
  val st = run ctxt [Drule.asm_rl, pw_x] "induction rule: pw.induct" [goal];
  val _ = check "induction with pw.induct and _: the step has IH, the concept premise first"
    (has_IH st "step" andalso first_is_concept st);
\<close>

end


section \<open>Mutual rules, the terms of cases, params, case_product, the widths of filled facts\<close>

context mon
begin

inductive evn and od where
  "evn e" | "od x \<Longrightarrow> evn (op x x)" | "evn x \<Longrightarrow> od (op x x)"

ML \<open>
  val ctxt = \<^context>;
  fun first_is_concept st =
    (case subgoals st of
      p :: _ => is_concept_goal ctxt \<^const_name>\<open>mon\<close> p
    | [] => false);
  (*the own premises that the rules consume go into the conclusions; the concept premise stays
    shared, in front*)
  val _ = check "mutual_rule of evn_od.inducts: the concept premise shared, consumed"
    (case Rule_Cases.mutual_rule ctxt @{thms evn_od.inducts} of
      SOME (ns, r) =>
        ns = [1, 1] andalso Concept.concept_positions ctxt r = [1] andalso
          Rule_Cases.get_consumes r = 1
    | NONE => false);
  val st = run ctxt [] "induct x and y rule: evn_od.inducts" ["evn x \<Longrightarrow> x \<in> car", "od y \<Longrightarrow> y \<in> car"];
  val _ = check "mutual induct: the concept premise first, three cases"
    (first_is_concept st andalso length (case_names st) = 3);
  (*a _ beyond consumes is dropped*)
  val pw_x = Thm.assume (Thm.cterm_of ctxt (HOLogic.mk_Trueprop (Syntax.read_term ctxt "pw x")));
  val _ = check "a surplus _ is dropped"
    (eq_list (op aconv)
      (subgoals (run ctxt [Drule.asm_rl, pw_x, Drule.asm_rl] "induct" ["x \<in> car"]),
       subgoals (run ctxt [Drule.asm_rl, pw_x] "induct" ["x \<in> car"])));
  val _ = check "coinduct x rule: inf.coinduct: the concept premise first"
    (first_is_concept (run ctxt [] "coinduct x rule: inf.coinduct" ["inf x"]));
\<close>

text \<open>inductive_cases in the block: its rule takes the main premise after the concept premise
  (mk_cases resolves at Concept.major_prem_position)\<close>

inductive_cases pw_opE: "pw (op x x)"

ML \<open>
  val ctxt = \<^context>;
  val _ = check "inductive_cases in the block: the concept premise, then the main premise"
    (case Thm.prems_of @{thm pw_opE} of
      p :: q :: _ =>
        is_concept_goal ctxt \<^const_name>\<open>mon\<close> p andalso
          not (Concept.is_concept_prop ctxt q)
    | _ => false);
\<close>

text \<open>inductive_simps in a later block of the predicate pw: stored with the concept premise once;
  the caller gets the equation without it, the block's assumption as hyp, as inductive_cases\<close>

inductive_simps pw_op: "pw (op x x)"

ML \<open>
  val ctxt = \<^context>;
  val _ = check "inductive_simps in a later block: stored with the concept premise once"
    (one_mon_premise ctxt @{thm pw_op});
\<close>

local_setup \<open>fn lthy =>
  (check "inductive_simps in a later block: the local form"
    (case simps_results lthy ["pw (op x x)"] of [th] => local_form lthy th | _ => false);
   lthy)\<close>

lemma "pw (op a a) \<longleftrightarrow> op a a = e \<or> (\<exists>y. op a a = op y y \<and> pw y)"
  by (simp only: pw_op)

end

typedecl tk

lemma tkC [cases type: tk]: "mon S \<Longrightarrow> (y = y \<Longrightarrow> W) \<Longrightarrow> W"
  by simp

lemma indR: "P 0 \<Longrightarrow> mon S \<Longrightarrow> (\<And>n. P n \<Longrightarrow> P (Suc n)) \<Longrightarrow> P n"
  by (induct n) auto

lemma prm: "mon S \<Longrightarrow> (\<And>a b. a = b \<Longrightarrow> True) \<Longrightarrow> True"
  by simp

lemma exb [case_names T1 F1]: "mon S \<Longrightarrow> (y \<Longrightarrow> P) \<Longrightarrow> (\<not> y \<Longrightarrow> P) \<Longrightarrow> P"
  by blast

lemma exb2 [case_names T2 F2]: "mon S \<Longrightarrow> (z \<Longrightarrow> P) \<Longrightarrow> (\<not> z \<Longrightarrow> P) \<Longrightarrow> P"
  by blast

lemma exu: "mon S \<Longrightarrow> (y \<Longrightarrow> P) \<Longrightarrow> (\<not> y \<Longrightarrow> P) \<Longrightarrow> P"
  by blast

lemma lcw [consumes 2]: "x \<in> mon.car S \<Longrightarrow> mon S \<Longrightarrow> (x = x \<Longrightarrow> Q) \<Longrightarrow> Q"
  by blast

ML \<open>
  val ctxt0 = \<^context>;
  fun fixed xs ctxt = #2 (Proof_Context.add_fixes (map (fn (x, T) => (Binding.name x, SOME T, NoSyn)) xs) ctxt);
  fun assumed ctxt s = Thm.assume (Thm.cterm_of ctxt (HOLogic.mk_Trueprop (Syntax.read_term ctxt s)));
  fun first_is_concept ctxt st =
    (case subgoals st of
      p :: _ => is_concept_goal ctxt \<^const_name>\<open>mon\<close> p
    | [] => false);

  (*the term of cases goes to the own premise, past the concept variable ?S*)
  val ctxt = fixed [("x", \<^typ>\<open>nat\<close>)] ctxt0;
  val h = assumed ctxt "mon.pw zm x";
  val st = run ctxt [Drule.asm_rl, h] "cases x rule: mon.pw.cases" ["even x"];
  val _ = check "cases x rule: mon.pw.cases: x for the own premise, the concept premise first"
    (case_names st = ["base", "step"] andalso first_is_concept ctxt st);

  (*a rule of cases type is indexed by its first own premise*)
  val ctxt = fixed [("t", \<^typ>\<open>tk\<close>)] ctxt0;
  val st = run ctxt [] "cases t" ["t = t"];
  val _ = check "cases t: the rule of type tk, the concept premise first"
    (case_names st = ["1"] andalso first_is_concept ctxt st);

  val ctxt = fixed [("x", \<^typ>\<open>nat\<close>)] ctxt0;
  val st = run ctxt [] "case_tac x rule: mon.pw.cases" ["mon.pw zm x \<Longrightarrow> even x"];
  val _ = check "case_tac x rule: mon.pw.cases: x for the own premise, the concept premise first"
    (first_is_concept ctxt st andalso length (subgoals st) = 4);

  val ctxt = fixed [("n", \<^typ>\<open>nat\<close>)] ctxt0;
  val st = run ctxt [] "induct_tac n rule: indR" ["n = n"];
  val _ = check "induct_tac n rule: indR: the concept premise moves first"
    (first_is_concept ctxt st andalso length (subgoals st) = 3);

  (*a concept premise between the cases, outside consumes: the hook of the cases of induction
    gets the rule with it last, so the second case still has its IH*)
  val st = run ctxt [] "induction n rule: indR" ["n = n"];
  val _ = check "induction n rule: indR, the concept premise between the cases: IH in case 2"
    (case AList.lookup (op =) (Proof_Context.dest_cases NONE (Proof.context_of st)) "2" of
      SOME (Rule_Cases.Case {assumes, ...}) => AList.defined (op =) assumes "IH"
    | NONE => false);

  (*the i-th list of params renames the i-th own premise*)
  val binders = map (map #1 o Logic.strip_params) o Thm.prems_of;
  val _ = check "params renames the first own premise"
    (binders (#1 (Thm.apply_attribute (Rule_Cases.params [["u", "v"]]) @{thm prm}
      (Context.Proof ctxt0))) = [[], ["u", "v"]]);

  (*case_product numbers the cases by the own premises*)
  val ctxt = fixed [("a", HOLogic.boolT), ("b", HOLogic.boolT)] ctxt0;
  val st = run ctxt [] "cases a b rule: exb[case_product exb2]" ["a \<or> b \<or> True"];
  val _ = check "case_product of two rules with mon ?S in front"
    (case_names st = ["T1_T2", "T1_F2", "F1_T2", "F1_F2"] andalso first_is_concept ctxt st);
  (*unnamed cases are numbered by the own premises, not counting mon ?S*)
  val st = run ctxt [] "cases a b rule: exu[case_product exb2]" ["a \<or> b \<or> True"];
  val _ = check "case_product numbers the unnamed cases of exu by its own premises"
    (case_names st = ["1_T2", "1_F2", "2_T2", "2_F2"]);

  (*a fact with a premise of its own fills an own premise in front of the concept premise: the
    concept premise is found past the premise that the fact leaves*)
  val ctxt = fixed [("a", \<^typ>\<open>nat\<close>), ("B", HOLogic.boolT)] ctxt0;
  val h = Thm.assume (Thm.cterm_of ctxt (Syntax.read_prop ctxt "B \<Longrightarrow> a \<in> mon.car zm"));
  val st = run ctxt [h] "cases rule: lcw" ["False"];
  val _ = check "the widths of filled facts: mon zm first, then B"
    (case subgoals st of
      p :: q :: _ =>
        first_is_concept ctxt st andalso
          Logic.strip_assums_concl q aconv HOLogic.mk_Trueprop (Syntax.read_term ctxt "B")
    | _ => false);
\<close>


section \<open>inductive_simps and inductive_set: blocks, instances, theory level, a stock locale\<close>

context mon
begin

text \<open>inductive_simps in the block that defines the predicate\<close>

inductive rw :: "'a \<Rightarrow> bool" where
  "rw e" | "rw x \<Longrightarrow> rw (op x x)"

inductive_simps rw_op: "rw (op x x)"

ML \<open>
  val ctxt = \<^context>;
  val _ = check "inductive_simps in the defining block: stored with the concept premise once"
    (one_mon_premise ctxt @{thm rw_op});
\<close>

local_setup \<open>fn lthy =>
  (check "inductive_simps in the defining block: the local form"
    (case simps_results lthy ["rw (op x x)"] of [th] => local_form lthy th | _ => false);
   lthy)\<close>

lemma "rw (op a a) \<longleftrightarrow> op a a = e \<or> (\<exists>y. op a a = op y y \<and> rw y)"
  by (simp only: rw_op)

text \<open>a right side that the rules of the block rewrite, their concept premise proved by the
  block's assumption: the concept premise still once\<close>

inductive cw :: "'a \<Rightarrow> bool" where
  "x \<in> car \<Longrightarrow> e \<in> car \<Longrightarrow> cw x"

inductive_simps cw_x: "cw x"

ML \<open>
  val ctxt = \<^context>;
  val _ = check "inductive_simps with a right side rewritten in the block: the concept premise once"
    (one_mon_premise ctxt @{thm cw_x} andalso
      not (exists_Const (fn (c, _) => c = \<^const_name>\<open>mon.e\<close>) (Thm.concl_of @{thm cw_x})));
\<close>

text \<open>a predicate that does not use the structure: the concept premise of its equation, which
  the pattern leaves schematic, is stored once and stays in the local form\<close>

inductive ev :: "nat \<Rightarrow> bool" where
  "ev 0" | "ev n \<Longrightarrow> ev (Suc (Suc n))"

inductive_simps ev_SS: "ev (Suc (Suc n))"

ML \<open>
  val ctxt = \<^context>;
  val _ = check "inductive_simps of a predicate without the structure: the concept premise once"
    (one_mon_premise ctxt @{thm ev_SS});
\<close>

local_setup \<open>fn lthy =>
  (check "inductive_simps of a predicate without the structure: the local form, that premise, no hyp"
    (case simps_results lthy ["ev (Suc (Suc n))"] of
      [th] => one_mon_premise lthy th andalso null (Thm.hyps_of th)
    | _ => false);
   lthy)\<close>

text \<open>inductive_set in a block: the rules, induct, cases and simps in set form\<close>

inductive_set gn :: "'a set \<Rightarrow> 'a set" for S where
  one: "e \<in> gn S" | incl: "x \<in> S \<Longrightarrow> x \<in> gn S" | dbl: "x \<in> gn S \<Longrightarrow> op x x \<in> gn S"

ML \<open>
  (*whether t concludes a membership of a set headed by c, or an equation of one*)
  fun member_of c t =
    (case HOLogic.dest_Trueprop (Logic.strip_assums_concl t) of
      \<^Const_>\<open>Set.member _ for _ A\<close> =>
        (case Term.head_of A of Const (c', _) => c' = c | _ => false)
    | \<^Const_>\<open>HOL.eq _ for l _\<close> => member_of c (HOLogic.mk_Trueprop l)
    | _ => false);

  val ctxt = \<^context>;
  val gn = \<^const_name>\<open>mon.gn\<close>;
  val _ = check "inductive_set in the block: the rules in set form, the concept premise first"
    (forall (fn th => Concept.concept_positions ctxt th = [1] andalso member_of gn (Thm.concl_of th))
      @{thms gn.intros});
  val _ = check "inductive_set in the block: induct and cases in set form, the concept premise first"
    (forall (fn th => Concept.concept_positions ctxt th = [1] andalso
        member_of gn (nth (Thm.prems_of th) 1)) @{thms gn.induct gn.cases});
  val _ = check "inductive_set in the block: simps in set form"
    (one_mon_premise ctxt @{thm gn.simps} andalso member_of gn (Thm.concl_of @{thm gn.simps}));
\<close>

lemma "e \<in> gn S" by (rule gn.one[of_concept])

lemma gn_car: assumes "x \<in> gn S" and "S \<subseteq> car" shows "x \<in> car"
  using mon_axiom assms(1) by induct (use assms(2) in \<open>auto intro: e_in closed\<close>)

lemma assumes "x \<in> gn S" shows "x = e \<or> x \<in> S \<or> (\<exists>y. x = op y y \<and> y \<in> gn S)"
  using mon_axiom assms by cases auto

inductive_simps gn_e: "e \<in> gn S"

ML \<open>
  val ctxt = \<^context>;
  val _ = check "inductive_simps on a set of the block: stored with the concept premise once"
    (one_mon_premise ctxt @{thm gn_e} andalso member_of gn (Thm.concl_of @{thm gn_e}));
\<close>

text \<open>a coinductive set, mutual sets, a set of pairs, a coinductive predicate\<close>

coinductive_set cgn :: "'a set" where
  cstep: "op x x \<in> cgn \<Longrightarrow> x \<in> cgn"

inductive_set ev2 and od2 :: "'a set" where
  "e \<in> ev2" | "x \<in> ev2 \<Longrightarrow> op x x \<in> od2" | "x \<in> od2 \<Longrightarrow> op x x \<in> ev2"

inductive_simps od2_op: "op x x \<in> od2"

inductive_set rl :: "('a \<times> 'a) set" where
  "(e, e) \<in> rl" | "(x, y) \<in> rl \<Longrightarrow> (op x x, y) \<in> rl"

inductive_simps rl_e: "(e, y) \<in> rl"

coinductive cp :: "'a \<Rightarrow> bool" where
  "cp (op x x) \<Longrightarrow> cp x"

inductive_simps cp_x: "cp x"

ML \<open>
  val ctxt = \<^context>;
  fun set_rules c = forall (fn th =>
    Concept.concept_positions ctxt th = [1] andalso member_of c (Thm.concl_of th));
  val _ = check "coinductive_set in the block: the rules and cases in set form"
    (set_rules \<^const_name>\<open>mon.cgn\<close> @{thms cgn.intros} andalso
      member_of \<^const_name>\<open>mon.cgn\<close> (nth (Thm.prems_of @{thm cgn.cases}) 1));
  val _ = check "mutual inductive_set in the block: the rules in set form; inductive_simps once"
    (set_rules \<^const_name>\<open>mon.ev2\<close> [nth @{thms ev2_od2.intros} 0] andalso
      set_rules \<^const_name>\<open>mon.od2\<close> [nth @{thms ev2_od2.intros} 1] andalso
      one_mon_premise ctxt @{thm od2_op} andalso
      member_of \<^const_name>\<open>mon.od2\<close> (Thm.concl_of @{thm od2_op}));
  val _ = check "a set of pairs in the block: the rules in set form; inductive_simps once"
    (set_rules \<^const_name>\<open>mon.rl\<close> @{thms rl.intros} andalso
      one_mon_premise ctxt @{thm rl_e} andalso
      member_of \<^const_name>\<open>mon.rl\<close> (Thm.concl_of @{thm rl_e}));
  val _ = check "inductive_simps of a coinductive predicate in the block: the concept premise once"
    (one_mon_premise ctxt @{thm cp_x});
\<close>

lemma "e \<in> cgn \<Longrightarrow> op e e \<in> cgn"
  by (erule cgn.cases[of_concept]) simp

lemma "(op e e, e) \<in> rl" by (intro rl.intros[of_concept])

end

context mon
begin

inductive_simps gn_e2: "e \<in> gn S"

ML \<open>
  val ctxt = \<^context>;
  val _ = check "inductive_simps on the set in a later block: stored with the concept premise once"
    (one_mon_premise ctxt @{thm gn_e2});
\<close>

text \<open>a user's registration of the stored conversion rule, which has the concept premise, does
  not pass silently; only the defining command is quiet about it\<close>

ML \<open>
  (*the warnings that f x gives, from any thread meanwhile*)
  fun warnings_of f x =
    let
      val ws = Synchronized.var "warnings" ([]: string list);
      val pass = ! Private_Output.warning_fn;
      val _ =
        Private_Output.warning_fn :=
          (fn ss => (Synchronized.change ws (cons (implode ss)); pass ss));
      val res = Exn.result f x;
      val _ = Private_Output.warning_fn := pass;
    in (ignore (Exn.release res); map Protocol_Message.clean_output (Synchronized.value ws)) end;
  val malformed = exists (String.isPrefix "Ignoring malformed set / predicate conversion rule");

  val ctxt = \<^context>;
  val _ = check "a user's pred_set_conv on the stored conversion rule of a block's set warns"
    (malformed (warnings_of (fn () =>
      Thm.attribute_declaration Inductive_Set.pred_set_conv_att @{thm gnp_gn_eq}
        (Context.Proof ctxt)) ()));
  val _ = check "a user's to_set with that rule warns"
    (malformed (warnings_of (fn () =>
      Thm.apply_attribute (Inductive_Set.to_set_att [@{thm gnp_gn_eq}]) @{thm gnp.one}
        (Context.Proof ctxt)) ()));
\<close>

lemma "e \<in> gn S" by (rule gn.one[of_concept])

end

text \<open>at theory level the concept premise stays; at an instance simp proves it\<close>

inductive_simps rw_thy: "mon.rw S (mon.op S x x)"
inductive_simps rw_zm: "mon.rw zm (mon.op zm x x)"
inductive_simps gn_zm: "mon.e zm \<in> mon.gn zm T"

ML \<open>
  val ctxt = \<^context>;
  val _ = check "inductive_simps at theory level: the concept premise once"
    (one_mon_premise ctxt @{thm rw_thy});
  val _ = check "inductive_simps at an instance: no premise"
    (Thm.no_prems @{thm rw_zm} andalso Thm.no_prems @{thm gn_zm});
\<close>

lemma "mon S \<Longrightarrow> mon.e S \<in> mon.gn S T" by (rule mon.gn.one)

context zm
begin

inductive_simps rw_in_zm: "rw (Suc 0)"

ML \<open>
  val _ = check "inductive_simps in the context of an instance: no premise"
    (Thm.no_prems @{thm rw_in_zm});
\<close>

text \<open>inductive_set in the context of an instance\<close>

inductive_set zs :: "nat set" where
  "0 \<in> zs" | "x \<in> zs \<Longrightarrow> x + x \<in> zs"

inductive_simps zs_0: "0 \<in> zs"

ML \<open>
  val ctxt = \<^context>;
  val zs = #1 (dest_Const (Term.head_of (Syntax.read_term ctxt "zs")));
  val _ = check "inductive_set in the context of an instance: the rules in set form, no premise"
    (forall (fn th => null (Concept.concept_positions ctxt th) andalso
        member_of zs (Thm.concl_of th)) @{thms zs.intros} andalso
      Thm.no_prems @{thm zs_0} andalso member_of zs (Thm.concl_of @{thm zs_0}));
\<close>

end

text \<open>inductive_simps with an attribute, and with two patterns\<close>

context mon
begin

inductive_simps rw_op_simp [simp]: "rw (op x x)"
inductive_simps rw_two: "rw e" "rw (op x x)"

ML \<open>
  val ctxt = \<^context>;
  val _ = check "inductive_simps with [simp], and with two patterns: the concept premise once each"
    (one_mon_premise ctxt @{thm rw_op_simp} andalso
      length @{thms rw_two} = 2 andalso forall (one_mon_premise ctxt) @{thms rw_two});
\<close>

lemma "rw (op a a) \<longleftrightarrow> op a a = e \<or> (\<exists>y. op a a = op y y \<and> rw y)"
  by simp

end

text \<open>the predicate of a parent in the block of a child concept: the child's concept premise once\<close>

concept 'a gp = "'a mon" + iv :: "'a \<Rightarrow> 'a"

context gp
begin
inductive_simps pw_child: "pw (op x x)"
end

ML \<open>
  val ctxt = \<^context>;
  val _ = check "inductive_simps of a parent's predicate in a child's block: its premise once"
    (case Thm.prems_of @{thm gp.pw_child} of
      [p] => is_concept_goal ctxt \<^const_name>\<open>gp\<close> p
    | _ => false);
\<close>

text \<open>inductive_set and inductive_simps at theory level, as stock\<close>

inductive_set tgn :: "nat set \<Rightarrow> nat set" for S where
  one: "0 \<in> tgn S" | incl: "x \<in> S \<Longrightarrow> x \<in> tgn S" | dbl: "x \<in> tgn S \<Longrightarrow> x + x \<in> tgn S"

inductive_simps tgn_0: "0 \<in> tgn S"

ML \<open>
  val ctxt = \<^context>;
  val tgn = \<^const_name>\<open>tgn\<close>;
  val _ = check "inductive_set at theory level: the rules in set form, no concept premise"
    (forall (fn th => null (Concept.concept_positions ctxt th) andalso member_of tgn (Thm.concl_of th))
      @{thms tgn.intros} andalso Thm.no_prems @{thm tgn.one});
  val _ = check "inductive_set at theory level: induct and cases in set form"
    (forall (fn th => member_of tgn (hd (Thm.prems_of th))) @{thms tgn.induct tgn.cases});
  val _ = check "inductive_simps at theory level: no premise, in set form"
    (Thm.no_prems @{thm tgn_0} andalso member_of tgn (Thm.concl_of @{thm tgn_0}));
\<close>

lemma "0 \<in> tgn S" by (rule tgn.one)

text \<open>a stock locale, as stock: local forms in its block; at theory level the locale premise,
  and inductive_simps fails\<close>

locale stl = fixes car :: "'a set" and z :: 'a assumes z_in: "z \<in> car"
begin

inductive_set ln :: "'a set \<Rightarrow> 'a set" for S where
  one: "z \<in> ln S" | incl: "x \<in> S \<Longrightarrow> x \<in> ln S"

inductive_simps ln_z: "z \<in> ln S"

ML \<open>
  val ln = \<^const_name>\<open>stl.ln\<close>;
  val _ = check "inductive_set in a stock locale: the local rule in set form, no premise"
    (Thm.no_prems @{thm ln.one} andalso member_of ln (Thm.concl_of @{thm ln.one}));
  val _ = check "inductive_simps in a stock locale: no premise, in set form"
    (Thm.no_prems @{thm ln_z} andalso member_of ln (Thm.concl_of @{thm ln_z}));
\<close>

end

ML \<open>
  val ctxt = \<^context>;
  val _ = check "a stock locale at theory level: the locale premise"
    (Thm.nprems_of @{thm stl.ln.one} = 1 andalso null (Concept.concept_positions ctxt @{thm stl.ln.one}));
\<close>

local_setup \<open>fn lthy =>
  (check "a stock locale at theory level: inductive_simps fails, as stock"
    (not (can (simps_results lthy) ["z \<in> stl.ln car z S"]));
   lthy)\<close>

end
