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
  (mk_cases resolves at Concept.major_prem_position); inductive_simps still fails there, a known
  limit (design B 10)\<close>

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

local_setup \<open>fn lthy =>
  (check "inductive_simps in the block fails"
    (not (can (Inductive.inductive_simps_cmd {verbose = false}
      [(Binding.empty_atts, ["pw (op x x)"])]) lthy));
   lthy)\<close>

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

end
