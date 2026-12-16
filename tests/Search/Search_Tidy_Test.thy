(*what the search makes of the conditions that a derivation leaves, for the user: the first part
  of the old Search_Test, which does not depend on how concepts are stored*)
theory Search_Tidy_Test
  imports Concept.Concept
begin

ML \<open>
structure S =
struct
  structure I = Concept_Reasoner;

  (*terms as text, in Isabelle's own printing without the uncheck phases of packages; the
    indexes of schematic variables differ from run to run*)
  fun show ctxt =
    Protocol_Message.clean_output o Pretty.string_of o Syntax.unparse_term ctxt o
    singleton (Proof_Context.standard_term_uncheck ctxt) o
    Term.map_aterms (fn Var ((x, _), T) => Var ((x, 0), T) | a => a);


  (*the conditions for the user.  The theorem of tidy is checked: it is those conditions ==>
    the conditions that the derivation leaves, without hypotheses unless a condition that joins
    solutions has been closed.  converse: also the other way round, where none has been*)
  fun tidied_found' converse ctxt (found as {derivation = d, closed}: Concept_Search.found) =
    let
      val {conditions, proof} = Concept_Search.tidy ctxt found;
      val th = Lazy.force proof;
      val expected = Logic.list_implies (conditions, HOLogic.mk_Trueprop (I.conditions_of d));
      val converse = converse andalso null closed;
      val _ =
        if Thm.prop_of th aconv expected andalso (null (Thm.hyps_of th) orelse not (null closed))
        then ()
        else
          error ("tidy proves " ^ show ctxt (Thm.prop_of th) ^ " instead of " ^
            show ctxt expected);
      (*the other way round, where there are no schematic variables: blast proves each
        condition from what the derivation leaves, so the conditions ask no more than that*)
      val left = HOLogic.mk_Trueprop (I.conditions_of d);
      val _ =
        if not converse orelse exists (fn t => Term.maxidx_of_term t >= 0) (left :: conditions)
        then ()
        else
          conditions |> List.app (fn condition =>
            ignore (Goal.prove ctxt [] [left] condition (fn {context, prems} =>
              Method.insert_tac context prems 1 THEN blast_tac context 1)));
    in map (show ctxt) conditions end;
  fun tidied' converse ctxt d = tidied_found' converse ctxt {derivation = d, closed = []};
  val tidied = tidied' true;

  (*the cases whose result is not the expected one, each with what it gave*)
  fun expect cases =
    (case filter (fn (_, expected, actual) => actual <> expected) cases of
      [] => ()
    | bad => error (cat_lines (maps (fn (name, _, actual) => [name ^ ":", "  " ^ actual]) bad)));
end
\<close>

section \<open>The conditions for the user\<close>

text \<open>Derivations made by hand: what tidy makes of the conditions that they leave.  In every
  case the theorem of tidy is checked against conditions_of.\<close>

ML \<open>
  val ctxt = \<^context>;
  val prop = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt);
  fun by premises =
    S.I.Solution
     {entry = NONE, rule = Lazy.value @{thm TrueI}, discharged = [], premises = premises};
  fun goal solutions = S.I.Goal {goal = \<^prop>\<open>True\<close>, solutions = solutions};
  fun c s = S.I.Remaining {cond = prop s, simp = NONE, closed = NONE};
  fun sub solutions = S.I.Concept {params = [], hyps = [], derivation = goal solutions};
  fun under params hyps solutions =
    S.I.Concept
     {params = map (fn v as (x, _) => (x, v)) params,
      hyps = map (fn h => {hyp = prop h, simp = NONE}) hyps, derivation = goal solutions};
  val nat = \<^typ>\<open>nat\<close>;
  fun tidied d = commas (S.tidied ctxt d);
  val implied1 = sub [by [c "E"], by [sub [by [c "D"], by [c "F"]]]];
  val implied3 = sub [by [c "F"], by [c "D", c "B"]];
  val order_x = sub [by [c "A", c "E"], by [c "B", c "E", sub [by [c "A", c "D"], by [c "C"]]]];
  val order_y = sub [by [c "A"], by [c "E", sub [by [c "A", c "D", c "E"], by [c "C"]]]];
  fun as_set d = commas (sort_strings (S.tidied ctxt d));
  val _ = S.expect
   [("nothing left", "", tidied (goal [by []])),
    ("conditions in their order, each once", "A, B", tidied (goal [by [c "A", c "B", c "A"]])),
    ("a condition that holds as it stands", "A", tidied (goal [by [c "True", c "A"]])),
    (*x = x holds only as it is given to the user, with the equation of a simplifier*)
    ("a condition that holds as it is given to the user", "A",
      tidied (goal
       [by [S.I.Remaining {cond = prop "(x::nat) = x",
          simp = SOME (Lazy.value (Simplifier.rewrite ctxt \<^cprop>\<open>(x::nat) = x\<close>)),
          closed = NONE}, c "A"]])),
    ("alternatives", "A \<or> B", tidied (goal [by [c "A"], by [c "B"]])),
    ("an alternative that needs nothing", "", tidied (goal [by [c "A"], by []])),
    ("A or (A and B) is A", "A", tidied (goal [by [c "A"], by [c "A", c "B"]])),
    (*a premise without parameters and hypotheses has no wrapper: what it leaves is as what
      the rule leaves itself*)
    ("A or (A and B) is A, A left by a premise", "A",
      tidied (goal [by [sub [by [c "A"]]], by [c "A", c "B"]])),
    ("what all alternatives have is taken out", "A, B \<or> C",
      tidied (goal [by [c "A", c "B"], by [c "A", c "C"]])),
    ("alternatives of two premises are not multiplied", "A \<or> B, C \<or> D",
      tidied (goal [by [sub [by [c "A"], by [c "B"]], sub [by [c "C"], by [c "D"]]]])),
    ("alternatives below alternatives become alternatives", "A \<or> B \<or> C",
      tidied (goal [by [c "A"], by [sub [by [c "B"], by [c "C"]]]])),
    ("a condition that holds outside is dropped from the alternatives", "A, B \<or> C",
      tidied (goal [by [c "A", sub [by [c "A", c "B"], by [c "C"]]]])),
    ("a condition with !! and ==>, for itself and among alternatives", "\<And>x. P x \<Longrightarrow> Q x, (\<forall>y. Q y \<longrightarrow> R y) \<or> B",
      tidied (goal
       [by [c "\<And>x::nat. P x \<Longrightarrow> Q x", sub [by [c "\<And>y::nat. Q y \<Longrightarrow> R y"], by [c "B"]]]])),
    ("under a wrapper: each condition under it for itself", "\<And>i. P i \<Longrightarrow> Q i, \<And>i. P i \<Longrightarrow> R i",
      tidied (goal [by [under [("i", nat)] ["P (i::nat)"] [by [c "Q (i::nat)", c "R (i::nat)"]]]])),
    ("under a wrapper: alternatives stay together", "\<And>i. P i \<Longrightarrow> Q i \<or> B",
      tidied (goal [by [under [("i", nat)] ["P (i::nat)"] [by [c "Q (i::nat)"], by [c "B"]]]])),
    ("under a wrapper: nothing left", "",
      tidied (goal [by [under [("i", nat)] ["P (i::nat)"] [by []]]])),
    ("a wrapper under a wrapper", "\<And>i. P i \<Longrightarrow> Q i, \<And>i. P i \<Longrightarrow> (\<And>j. R i j)",
      tidied (goal
       [by [under [("i", nat)] ["P (i::nat)"]
         [by [c "Q (i::nat)", under [("j", nat)] [] [by [c "R (i::nat) (j::nat)"]]]]]])),
    ("a wrapper with two parameters and two hypotheses among alternatives",
      "A \<or> (\<forall>i j. P i \<longrightarrow> Q j \<longrightarrow> R i j)",
      tidied (goal
       [by [c "A"],
        by [under [("i", nat), ("j", nat)] ["P (i::nat)", "Q (j::nat)"]
          [by [c "R (i::nat) (j::nat)"]]]])),
    ("hypotheses and no parameters", "\<lbrakk>P; Q\<rbrakk> \<Longrightarrow> A, \<lbrakk>P; Q\<rbrakk> \<Longrightarrow> B",
      tidied (goal [by [under [] ["P", "Q"] [by [c "A", c "B"]]]])),
    ("what two premises leave under one wrapper, each condition once", "Q \<Longrightarrow> A, Q \<Longrightarrow> B",
      tidied (goal [by [under [] ["Q"] [by [c "A"]], under [] ["Q"] [by [c "A", c "B"]]]])),
    (*two premises written alike in sibling places: their parameters have other names inside,
      and the name of the rule comes back, so what they leave is one proposition, given once*)
    ("the same condition under two premises written alike is given once", "\<And>i. P i \<Longrightarrow> Q i",
      tidied (goal
       [by [S.I.Concept
             {params = [("i", ("i", nat))], hyps = [{hyp = prop "P (i::nat)", simp = NONE}],
              derivation = goal [by [c "Q (i::nat)"]]},
            S.I.Concept
             {params = [("i", ("ia", nat))], hyps = [{hyp = prop "P (ia::nat)", simp = NONE}],
              derivation = goal [by [c "Q (ia::nat)"]]}]])),
    (*the name of the rule is shown, not the name inside*)
    (*Wrappers that say the same with other free variables for their parameters, and other
      names of their binders, are one wrapper: two rules, and the two ways to a goal that is
      written otherwise than its form, give such*)
    ("two alternatives under wrappers that differ in the names of the parameter are one",
      "\<And>i. P i \<Longrightarrow> Q i",
      tidied (goal
       [by [under [("i", nat)] ["P (i::nat)"] [by [c "Q (i::nat)"]]],
        by [under [("ia", nat)] ["P (ia::nat)"] [by [c "Q (ia::nat)"]]]])),
    ("what holds under a wrapper holds under one that says the same",
      "\<And>i. P i \<Longrightarrow> A i",
      tidied (goal
       [by [under [("i", nat)] ["P (i::nat)"] [by [c "A (i::nat)"]],
            under [("ia", nat)] ["P (ia::nat)"]
              [by [c "A (ia::nat)"], by [c "B (ia::nat)"]]]])),
    ("nested wrappers that say the same", "\<And>i. P i \<Longrightarrow> (\<And>j. R i j \<Longrightarrow> Q j)",
      tidied (goal
       [by [under [("i", nat)] ["P (i::nat)"]
             [by [under [("j", nat)] ["R (i::nat) (j::nat)"] [by [c "Q (j::nat)"]]]]],
        by [under [("ia", nat)] ["P (ia::nat)"]
             [by [under [("ja", nat)] ["R (ia::nat) (ja::nat)"] [by [c "Q (ja::nat)"]]]]]])),
    (*the inner wrapper has the shape of the outer one, but what stands under it speaks of
      the parameter of the outer one: it is no second writing of the first condition*)
    ("a wrapper of the same shape under a wrapper", "\<And>i. P i \<Longrightarrow> R i i, \<And>i. P i \<Longrightarrow> (\<And>j. P j \<Longrightarrow> R i j)",
      tidied (goal
       [by [under [("i", nat)] ["P (i::nat)"]
             [by [c "R (i::nat) i",
                  under [("j", nat)] ["P (j::nat)"] [by [c "R (i::nat) (j::nat)"]]]]]])),
    ("not where the hypotheses differ", "(\<forall>i. P i \<longrightarrow> Q i) \<or> (\<forall>ia. P' ia \<longrightarrow> Q ia)",
      tidied (goal
       [by [under [("i", nat)] ["P (i::nat)"] [by [c "Q (i::nat)"]]],
        by [under [("ia", nat)] ["P' (ia::nat)"] [by [c "Q (ia::nat)"]]]])),
    ("not where the types of the parameters differ", "(\<forall>j. A) \<or> (\<forall>b. A)",
      tidied (goal
       [by [under [("j", nat)] [] [by [c "A"]]],
        by [under [("b", \<^typ>\<open>bool\<close>)] [] [by [c "A"]]]])),
    (*a hypothesis carries the equation to what it is shown as, like a condition*)
    ("a hypothesis that is shown otherwise than it is written", "\<And>i. i = k \<Longrightarrow> Q i",
      tidied (goal
       [by [S.I.Concept
             {params = [("i", ("i", nat))],
              hyps =
               [{hyp = prop "i + 0 = (k::nat)",
                 simp = SOME (Lazy.value (Simplifier.rewrite ctxt \<^cprop>\<open>i + 0 = (k::nat)\<close>))}],
              derivation = goal [by [c "Q (i::nat)"]]}],
        by [under [("ia", nat)] ["ia = (k::nat)"] [by [c "Q (ia::nat)"]]]])),
    ("a parameter is shown by the name of its binder", "\<And>i. P i \<Longrightarrow> Q i",
      tidied (goal
       [by [S.I.Concept
             {params = [("i", ("zz", nat))], hyps = [{hyp = prop "P (zz::nat)", simp = NONE}],
              derivation = goal [by [c "Q (zz::nat)"]]}]])),
    ("the conditions under one wrapper stay where the derivation has them", "Q \<Longrightarrow> A, B, Q \<Longrightarrow> C",
      tidied (goal [by [under [] ["Q"] [by [c "A"]], c "B", under [] ["Q"] [by [c "C"]]]])),
    ("alternatives under a wrapper of which one holds under the same wrapper", "Q \<Longrightarrow> A",
      tidied (goal [by [under [] ["Q"] [by [c "A"]], under [] ["Q"] [by [c "A"], by [c "C"]]]])),
    ("the same, with the alternatives inside a branch of other alternatives",
      "Q \<Longrightarrow> A, D \<or> E",
      tidied (goal
       [by [under [] ["Q"] [by [c "A"]],
          sub [by [under [] ["Q"] [by [c "A"], by [c "C"]], c "D"], by [c "E"]]]])),
    ("the same, with the alternatives under one more wrapper", "Q \<Longrightarrow> A",
      tidied (goal
       [by [under [] ["Q"] [by [c "A"]],
          under [("i", nat)] [] [by [under [] ["Q"] [by [c "A"], by [c "C"]]]]]])),
    ("A or (A and B) is A, under one wrapper", "Q \<Longrightarrow> A",
      tidied (goal
       [by [under [] ["Q"] [by [c "A"]]],
        by [under [] ["Q"] [by [c "A"]], under [] ["Q"] [by [c "B"]]]])),
    ("what all alternatives have under one wrapper is taken out",
      "Q \<Longrightarrow> A, (Q \<longrightarrow> B) \<or> (Q \<longrightarrow> C)",
      tidied (goal
       [by [under [] ["Q"] [by [c "A"]], under [] ["Q"] [by [c "B"]]],
        by [under [] ["Q"] [by [c "A"]], under [] ["Q"] [by [c "C"]]]])),
    ("what holds around the alternatives under one wrapper is dropped from them",
      "Q \<Longrightarrow> A, (Q \<longrightarrow> B) \<or> D",
      tidied (goal
       [by [under [] ["Q"] [by [c "A"]],
          sub [by [under [] ["Q"] [by [c "A"]], under [] ["Q"] [by [c "B"]]], by [c "D"]]]])),
    ("under a wrapper in a branch, a condition that holds outside the alternatives is dropped",
      "A, (\<forall>i. Q i) \<or> C",
      tidied (goal
       [by [c "A", sub [by [under [("i", nat)] [] [by [c "A", c "Q (i::nat)"]]], by [c "C"]]]])),
    (*this context is no proof body: a schematic variable would be fixed under its own name,
      which is that of the parameter here*)
    ("a schematic variable of the name of a parameter, in a condition", "\<And>x. P x ?x",
      tidied (goal [by [under [("x", nat)] [] [by [c "P (x::nat) (?x::nat)"]]]])),
    ("a schematic variable of the name of a parameter, in a hypothesis", "",
      tidied (goal [by [under [("x", nat)] ["H (x::nat) (?x::nat)"] [by []]]])),
    ("a schematic variable of the name of a parameter of a wrapper that leaves nothing",
      "?x \<in> A",
      tidied (goal [by [c "(?x::nat) \<in> A", under [("x", nat)] [] [by [c "(?x::nat) \<in> A"]]]])),
    ("two wrappers that differ in a hypothesis", "P \<Longrightarrow> A, Q \<Longrightarrow> A",
      tidied (goal [by [under [] ["P"] [by [c "A"]], under [] ["Q"] [by [c "A"]]]])),
    ("twenty-five conditions under a wrapper",
      commas (map (fn k => "\<And>i. P" ^ string_of_int k ^ " i") (1 upto 25)),
      tidied (goal
       [by [under [("i", nat)] []
         [by (map (fn k => c ("P" ^ string_of_int k ^ " (i::nat)")) (1 upto 25))]]])),
    ("a wrapper among alternatives", "A \<or> (\<forall>i. P i \<longrightarrow> Q i)",
      tidied (goal [by [c "A"], by [under [("i", nat)] ["P (i::nat)"] [by [c "Q (i::nat)"]]]])),
    ("under a wrapper, a condition that holds outside it is dropped", "A, \<And>i. Q i",
      tidied (goal [by [c "A", under [("i", nat)] [] [by [c "A", c "Q (i::nat)"]]]])),
    ("schematic variables, of terms and of types",
      "?x \<in> ?A \<or> (\<forall>i. i \<in> ?A) \<and> (\<forall>i. B)",
      tidied (goal
       [by [c "?x \<in> (?A :: ?'a set)"],
        by [under [("i", TVar (("'a", 0), \<^sort>\<open>type\<close>))] []
          [by [c "(i :: ?'a) \<in> ?A", c "B"]]]])),
    ("ten alternatives, two levels", "A, P1 \<or> Q1 \<or> P2 \<or> Q2 \<or> P3 \<or> Q3 \<or> P4 \<or> Q4 \<or> P5 \<or> Q5",
      tidied (goal (map (fn i =>
        by [c "A", sub [by [c ("P" ^ string_of_int i)], by [c ("Q" ^ string_of_int i)]]])
        (1 upto 5)))),
    (*E or (D or F) follows from F or (D and B) with B beside it: it is dropped whichever
      premise comes first; without that step it stayed where it came first*)
    ("a disjunction that one beside it implies, before it", "B, F \<or> D",
      tidied (goal [by [c "B", implied1, implied3]])),
    ("a disjunction that one beside it implies, after it", "B, F \<or> D",
      tidied (goal [by [c "B", implied3, implied1]])),
    (*the order of two premises changes only the order in which the conditions are given.  A
      disjunction is dropped only where each branch of another has a branch of it as a part:
      were what holds around counted in, the second premise as it stands halfway through the
      cleaning would be dropped in one order and not in the other*)
    ("the order of the premises", as_set (goal [by [order_x, order_y]]),
      as_set (goal [by [order_y, order_x]]))];
\<close>

text \<open>A literal is read under a wrapper that says the same only where the two propositions
  under their wrappers are one up to the names of bound variables: what stands under the second
  and speaks of a parameter of the first, or binds one, is no reading of it.  Each case is
  computed on its own, so that one that raises does not hide the others.\<close>

ML \<open>
  fun attempt f = \<^try>\<open>f () catch exn => "EXCEPTION " ^ Runtime.exn_message exn\<close>;
  val d2 =
    goal
     [by [under [("y", nat)] []
       [by [under [("v", nat)] ["P (y::nat) (v::nat)"]
         [by [under [("x", nat)] []
           [by [c "S (y::nat)",
                under [("w", nat)] ["P (x::nat) (w::nat)"]
                  [by [under [("z", nat)] [] [by [c "S (z::nat)"]]]]]]]]]]]];
  val _ = S.expect
   [("three wrappers of one shape, one in the other", "\<And>i j k. R i",
      attempt (fn () =>
        tidied (goal [by [under [("i", nat)] []
          [by [under [("j", nat)] [] [by [under [("k", nat)] [] [by [c "R (i::nat)"]]]]]]]]))),
    ("two wrappers of one shape and an alternative under the outer one",
      "\<And>i. (\<forall>j. R i) \<or> B",
      attempt (fn () =>
        tidied (goal [by [under [("i", nat)] []
          [by [under [("j", nat)] [] [by [c "R (i::nat)"]]], by [c "B"]]]]))),
    (*the cleaning keeps both: the second does not follow from the first*)
    ("a wrapper of the shape of one two levels above: the number of conditions", "2",
      attempt (fn () =>
        string_of_int
          (length (#conditions (Concept_Search.tidy ctxt {derivation = d2, closed = []}))))),
    ("a wrapper of the shape of one two levels above",
      "\<And>y v. P y v \<Longrightarrow> (\<And>x. S y), \<And>y v. P y v \<Longrightarrow> (\<And>x w. P x w \<Longrightarrow> (\<And>z. S z))",
      attempt (fn () => tidied d2)),
    ("alternatives under a wrapper of the same shape under a wrapper",
      "\<And>i. P i \<Longrightarrow> R i i \<or> S i i, \<And>i. P i \<Longrightarrow> (\<And>j. P j \<Longrightarrow> R i j \<or> S i j)",
      attempt (fn () =>
        tidied (goal [by [under [("i", nat)] ["P (i::nat)"]
          [by [sub [by [c "R (i::nat) i"], by [c "S (i::nat) i"]],
               under [("j", nat)] ["P (j::nat)"]
                 [by [c "R (i::nat) (j::nat)"], by [c "S (i::nat) (j::nat)"]]]]]]))),
    ("a wrapper below whose hypothesis speaks of the parameter of the outer one",
      "\<And>i. P i \<Longrightarrow> (\<And>k. T i i \<Longrightarrow> U k), " ^
        "\<And>i. P i \<Longrightarrow> (\<And>j. P j \<Longrightarrow> (\<And>m. T i j \<Longrightarrow> U m))",
      attempt (fn () =>
        tidied (goal [by [under [("i", nat)] ["P (i::nat)"]
          [by [under [("k", nat)] ["T (i::nat) i"] [by [c "U (k::nat)"]],
               under [("j", nat)] ["P (j::nat)"]
                 [by [under [("m", nat)] ["T (i::nat) (j::nat)"] [by [c "U (m::nat)"]]]]]]]]))),
    (*an alternative that leaves nothing, read under a wrapper that says the same*)
    ("alternatives one of which leaves nothing, beside a wrapper that says the same",
      "\<And>ia. A ia",
      attempt (fn () =>
        tidied (goal [by [under [("ia", nat)] [] [by [c "A (ia::nat)"]],
          under [("i", nat)] [] [by [c "A (i::nat)"], by []]]]))),
    (*the disjunction under the first wrapper is dropped: the one under the third implies it,
      each of its branches having A or B; the one under the third then loses E, which holds
      there by the second, and says what the first said; the walk takes it apart under the
      first wrapper at another opening*)
    ("alternatives under a wrapper that those under another imply",
      "\<And>k. E k, \<And>ia. A ia \<or> B ia",
      attempt (fn () =>
        tidied (goal [by [under [("i", nat)] [] [by [c "A (i::nat)"], by [c "B (i::nat)"]],
          under [("k", nat)] [] [by [c "E (k::nat)"]],
          under [("ia", nat)] []
            [by [c "A (ia::nat)", c "E (ia::nat)"], by [c "B (ia::nat)", c "E (ia::nat)"]]]]))),
    (*the alternatives under the first wrapper are needed under the third together with what
      holds there by the second: the second walk takes them apart with the rest in hand.  The
      third disjunction is dropped: the first, read at its opening, with E, which the second
      gives there, implies it*)
    ("alternatives read under another opening, needed beside what else holds there",
      "\<And>i. A i \<or> B i, \<And>k. E k",
      attempt (fn () =>
        tidied (goal [by [under [("i", nat)] [] [by [c "A (i::nat)"], by [c "B (i::nat)"]],
          under [("k", nat)] [] [by [c "E (k::nat)"]],
          under [("ia", nat)] []
            [by [c "A (ia::nat)", c "E (ia::nat)"], by [c "B (ia::nat)", c "E (ia::nat)"],
             by [c "C (ia::nat)"]]]]))),
    (*the theorem needs the alternatives under the first wrapper taken apart under the second*)
    ("the same alternatives under two wrappers that say the same", "\<And>i. A i \<or> B i",
      attempt (fn () =>
        tidied (goal [by [under [("i", nat)] [] [by [c "A (i::nat)"], by [c "B (i::nat)"]],
          under [("ia", nat)] [] [by [c "A (ia::nat)"], by [c "B (ia::nat)"]]]])))];
\<close>

text \<open>The walk that makes the theorem of tidy, within ten seconds each: wrappers of one shape
  side by side, each with two alternatives, and wrappers of that shape one in the other.  What
  holds already is not taken in again, alternatives read at another opening are taken apart
  only where a goal needs them, and a branch that fails ends the walk under its
  disjunction.  The number of conditions is given.\<close>

ML \<open>
  fun walk d =
    attempt (fn () =>
      let
        val {conditions, proof} = Concept_Search.tidy ctxt {derivation = d, closed = []};
        val _ = Timeout.apply (Time.fromSeconds 10) Lazy.force proof;
      in string_of_int (length conditions) end);
  fun num n = string_of_int n;
  fun side n =
    let val i = "i" ^ num n in
      under [(i, nat)] []
       [by [c ("A" ^ num n ^ " (" ^ i ^ "::nat)")], by [c ("B" ^ num n ^ " (" ^ i ^ "::nat)")]]
    end;
  fun deep d m =
    let val j = "j" ^ num m in
      under [(j, nat)] [] [by [if m = d then c ("C (" ^ j ^ "::nat)") else deep d (m + 1)]]
    end;
  (*the same shapes with a hypothesis and no parameter: every opening of such a wrapper has
    the same variables, none*)
  fun side0 n = under [] ["Q"] [by [c ("A" ^ num n)], by [c ("B" ^ num n)]];
  fun deep0 d m = under [] ["Q"] [by [if m = d then c "C" else deep0 d (m + 1)]];
  val _ = S.expect
   [("three side by side, eight one in the other", "4",
      walk (goal [by (map side (1 upto 3) @ [deep 8 1])])),
    ("an alternative that fails below three one in the other, eight side by side", "9",
      walk (goal [by (map side (1 upto 8) @ [sub [by [deep 3 1], by [c "D"]]])])),
    ("three side by side, eight one in the other, without parameters", "4",
      walk (goal [by (map side0 (1 upto 3) @ [deep0 8 1])])),
    ("twenty-four of one shape, one in the other", "1", walk (goal [by [deep 24 1]]))];
\<close>

text \<open>Derivations made at random, three levels deep: one to three solutions of a goal, up to
  three premises of a solution, conditions from a small stock, premises under wrappers from a
  small stock.  A condition with a parameter stands only under a wrapper of the parameter;
  each opening of a wrapper has free variables of its own, and a wrapper may stand under one
  of its own shape.  For each the theorem of tidy is checked, that no condition is given twice, and
  that no condition has an alternative twice; for the first thirty also that the conditions
  ask no more than the derivation leaves.\<close>

ML \<open>
  val state = Unsynchronized.ref 20261125;
  fun random n =
    (state := (! state * 1103515245 + 12345) mod 2147483648; (! state div 65536) mod n);
  fun pick xs = nth xs (random (length xs));
  val wrappers =
   [([("i", nat)], ["H1 (i::nat)"], ["X (i::nat)", "Y (i::nat)"]),
    ([("j", nat)], [], ["X (j::nat)", "Z (j::nat)"]),
    ([], ["Q"], []),
    ([("k", nat), ("l", nat)], ["H2 (k::nat)", "H3 (k::nat) (l::nat)"],
      ["W (k::nat) (l::nat)", "X (l::nat)"])];
  (*each opening of a wrapper has free variables of its own for the parameters, as in a search;
    stock: the conditions that may stand at a place, with the variables of the openings around
    it.  So a wrapper may stand under one of its own shape, and a condition under the inner
    one may speak of the parameter of the outer one*)
  val openings = Unsynchronized.ref 0;
  fun derivation depth stock =
    goal (map (fn _ => solution depth stock) (1 upto 1 + random 3))
  and solution depth stock =
    by (map (fn _ =>
      if depth = 0 orelse random 2 = 0 then
        S.I.Remaining {cond = pick stock, simp = NONE, closed = NONE}
      else if random 3 = 0 then
        S.I.Concept {params = [], hyps = [], derivation = derivation (depth - 1) stock}
      else
        let
          val (params, hyps, more) = pick wrappers;
          val suffix = "_" ^ string_of_int (Unsynchronized.inc openings);
          val rename =
            Term.subst_free (map (fn (x, T) => (Free (x, T), Free (x ^ suffix, T))) params);
        in
          S.I.Concept
           {params = map (fn (x, T) => (x, (x ^ suffix, T))) params,
            hyps = map (fn h => {hyp = rename (prop h), simp = NONE}) hyps,
            derivation = derivation (depth - 1) (map (rename o prop) more @ stock)}
        end) (1 upto random 4));
  (*a disjunction, at any depth, two of whose alternatives are one formula up to the names of
    bound variables*)
  fun alternatives \<^Const_>\<open>HOL.disj for A B\<close> = alternatives A @ alternatives B
    | alternatives t = [t];
  fun says_twice (t as \<^Const_>\<open>HOL.disj for _ _\<close>) =
        has_duplicates (op aconv) (alternatives t) orelse exists says_twice (alternatives t)
    | says_twice (t $ u) = says_twice t orelse says_twice u
    | says_twice (Abs (_, _, t)) = says_twice t
    | says_twice _ = false;
  val _ =
    (1 upto 500) |> List.app (fn n =>
      \<^try>\<open>
        let
          val d = derivation 3 (map prop ["A", "B", "C", "D", "True"]);
          (*blast for the first thirty only: it takes most of the time*)
          val conditions = S.tidied' (n <= 30) ctxt d;
          val terms = #conditions (Concept_Search.tidy ctxt {derivation = d, closed = []});
        in
          (*no condition twice, and no alternative twice in one*)
          if has_duplicates (op =) conditions then error (commas conditions)
          else if exists says_twice terms then error ("twice in one: " ^ commas conditions)
          else ()
        end
        catch exn => error ("derivation " ^ string_of_int n ^ ": " ^ Runtime.exn_message exn)\<close>);
\<close>


end
