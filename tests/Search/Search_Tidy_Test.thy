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


  (*A derivation written by hand as a tree: a goal is its solutions, a solution its premises,
    and a premise is a condition or a goal under parameters and hypotheses.  Every goal has an
    identity of its own; the same goal at two places is one that both need*)
  datatype goal = Goal of serial * premise list list
  and premise =
      Premise of
       {params: (string * (string * typ)) list, hyps: {hyp: term, simp: I.equation option} list,
        goal: goal}
    | Condition of {cond: term, simp: I.equation option, closed: thm option};

  (*The derivation of such a tree.  Each goal has a proposition of its own, in the variables of
    its premises that are no functions, and each solution a rule with its premises as they are
    written, so that the theorem of one goal does not pass for that of another.  anew: each
    goal has a number at each of its places, else one for all*)
  fun numbered {anew} thy tree : I.derivation =
    let
      val numbers = Unsynchronized.ref Inttab.empty;
      val goals = Unsynchronized.ref Inttab.empty;
      fun goal_of n = #goal (the (Inttab.lookup (! goals) n));
      fun is_argument a =
        (is_Free a orelse is_Var a) andalso not (can dest_funT (fastype_of a));
      fun number (Goal (id, solutions)) =
        (case if anew then NONE else Inttab.lookup (! numbers) id of
          SOME n => n
        | NONE =>
            let
              val made = map (map premise) solutions;
              val vars =
                fold (fold (fold_aterms (fn a => is_argument a ? insert (op =) a) o #2)) made [];
              val n = Inttab.size (! goals) + 1;
              val T = map fastype_of vars ---> \<^typ>\<open>bool\<close>;
              val prop =
                HOLogic.mk_Trueprop (list_comb (Free ("goal" ^ string_of_int n, T), vars));
              fun solution premises =
                I.Solution
                 {entry = NONE, discharged = [], premises = map #1 premises,
                  rule =
                    Lazy.value
                      (Skip_Proof.make_thm thy (Logic.list_implies (map #2 premises, prop)))};
              val _ = Unsynchronized.change numbers (Inttab.update (id, n));
              val _ =
                Unsynchronized.change goals
                  (Inttab.update (n, {goal = prop, solutions = map solution made}));
            in n end)
      and premise (Premise {params, hyps, goal}) =
            let val n = number goal in
              (I.Concept {params = params, hyps = hyps, goal = n},
               I.under {params = params, hyps = map #hyp hyps} (goal_of n))
            end
        | premise (Condition (c as {cond, ...})) = (I.Remaining c, cond);
      val top = number tree;
    in {top = top, goals = ! goals} end;

  (*the conditions that a derivation leaves, as one formula: the solutions of a goal are
    alternatives, the premises of a solution hold together; a condition is in the shape given
    to the user, True where it is closed*)
  fun conditions_of ({top, goals}: I.derivation) =
    let
      fun of_goal n =
        foldr1 HOLogic.mk_disj
          (map (fn I.Solution {premises, ...} =>
            if null premises then \<^Const>\<open>True\<close>
            else foldr1 HOLogic.mk_conj (map of_premise premises))
          (#solutions (the (Inttab.lookup goals n))))
      and of_premise (I.Concept {params, hyps, goal}) =
            of_goal goal
            |> fold_rev (fn hyp => fn A =>
                HOLogic.mk_imp (I.formula_of (I.shown_hypothesis hyp), A)) hyps
            |> fold_rev (fn (_, (x, T)) => fn A => HOLogic.mk_all (x, T, A)) params
        | of_premise (I.Remaining (c as {closed, ...})) =
            if is_some closed then \<^Const>\<open>True\<close>
            else I.formula_of (I.shown_condition c);
    in of_goal top end;

  (*the theorem of what a search found; its hypotheses must be among the assumptions of the
    context and the premises that the simplifier holds*)
  fun proved ctxt found =
    let val th = Concept_Search.prove ctxt found in
      if subset (op aconv) (Thm.hyps_of th,
          map Thm.term_of (Assumption.all_assms_of ctxt) @
          map Thm.prop_of (Simplifier.prems_of ctxt))
      then th
      else error ("hypotheses: " ^ commas (map (show ctxt) (Thm.hyps_of th)))
    end;

  (*the conditions for the user.  The theorem of tidy is checked: it is those conditions ==>
    the goal of the derivation, up to eta (proved).  converse: also that the conditions ask no
    more than the derivation leaves, where no condition that joins solutions has been closed*)
  fun tidied_found' converse ctxt (found as {derivation, closed}: Concept_Search.found) =
    let
      val {conditions, ...} = Concept_Search.tidy ctxt found;
      val th = proved ctxt found;
      val {goal, ...} = the (Inttab.lookup (#goals derivation) (#top derivation));
      val expected = Logic.list_implies (conditions, goal);
      val _ =
        if Envir.aeconv (Thm.prop_of th, expected) then ()
        else
          error ("tidy proves " ^ show ctxt (Thm.prop_of th) ^ " instead of " ^
            show ctxt expected);
      (*the other way round, where there are no schematic variables: blast proves each
        condition from what the derivation leaves*)
      fun check_converse left =
        if exists (fn t => Term.maxidx_of_term t >= 0) (left :: conditions) then ()
        else
          conditions |> List.app (fn condition =>
            ignore (Goal.prove ctxt [] [left] condition (fn {context, prems} =>
              Method.insert_tac context prems 1 THEN blast_tac context 1)));
      val _ =
        if converse andalso null closed
        then check_converse (HOLogic.mk_Trueprop (conditions_of derivation)) else ();
    in map (show ctxt) conditions end;
  (*the same of a tree*)
  fun tidied' converse ctxt tree =
    tidied_found' converse ctxt
      {derivation = numbered {anew = false} (Proof_Context.theory_of ctxt) tree, closed = []};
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
  case the theorem of tidy is checked.\<close>

ML \<open>
  val ctxt = \<^context>;
  val prop = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt);
  fun by (premises: S.premise list) = premises;
  fun goal solutions = S.Goal (serial (), solutions);
  fun c s = S.Condition {cond = prop s, simp = NONE, closed = NONE};
  fun needs params hyps g =
    S.Premise
     {params = map (fn v as (x, _) => (x, v)) params,
      hyps = map (fn h => {hyp = prop h, simp = NONE}) hyps, goal = g};
  fun under params hyps solutions = needs params hyps (goal solutions);
  fun sub solutions = under [] [] solutions;
  val nat = \<^typ>\<open>nat\<close>;
  fun found d : Concept_Search.found =
    {derivation = S.numbered {anew = false} \<^theory> d, closed = []};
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
       [by [S.Condition {cond = prop "(x::nat) = x",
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
       [by [S.Premise
             {params = [("i", ("i", nat))], hyps = [{hyp = prop "P (i::nat)", simp = NONE}],
              goal = goal [by [c "Q (i::nat)"]]},
            S.Premise
             {params = [("i", ("ia", nat))], hyps = [{hyp = prop "P (ia::nat)", simp = NONE}],
              goal = goal [by [c "Q (ia::nat)"]]}]])),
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
       [by [S.Premise
             {params = [("i", ("i", nat))],
              hyps =
               [{hyp = prop "i + 0 = (k::nat)",
                 simp = SOME (Lazy.value (Simplifier.rewrite ctxt \<^cprop>\<open>i + 0 = (k::nat)\<close>))}],
              goal = goal [by [c "Q (i::nat)"]]}],
        by [under [("ia", nat)] ["ia = (k::nat)"] [by [c "Q (ia::nat)"]]]])),
    ("a parameter is shown by the name of its binder", "\<And>i. P i \<Longrightarrow> Q i",
      tidied (goal
       [by [S.Premise
             {params = [("i", ("zz", nat))], hyps = [{hyp = prop "P (zz::nat)", simp = NONE}],
              goal = goal [by [c "Q (zz::nat)"]]}]])),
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
          (length (#conditions (Concept_Search.tidy ctxt (found d2)))))),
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
        val {conditions, proof} = Concept_Search.tidy ctxt (found d);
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
        S.Condition {cond = pick stock, simp = NONE, closed = NONE}
      else if random 3 = 0 then
        S.Premise {params = [], hyps = [], goal = derivation (depth - 1) stock}
      else
        let
          val (params, hyps, more) = pick wrappers;
          val suffix = "_" ^ string_of_int (Unsynchronized.inc openings);
          val rename =
            Term.subst_free (map (fn (x, T) => (Free (x, T), Free (x ^ suffix, T))) params);
        in
          S.Premise
           {params = map (fn (x, T) => (x, (x ^ suffix, T))) params,
            hyps = map (fn h => {hyp = rename (prop h), simp = NONE}) hyps,
            goal = derivation (depth - 1) (map (rename o prop) more @ stock)}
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
          val terms = #conditions (Concept_Search.tidy ctxt (found d));
        in
          (*no condition twice, and no alternative twice in one*)
          if has_duplicates (op =) conditions then error (commas conditions)
          else if exists says_twice terms then error ("twice in one: " ^ commas conditions)
          else ()
        end
        catch exn => error ("derivation " ^ string_of_int n ^ ": " ^ Runtime.exn_message exn)\<close>);
\<close>

text \<open>The same goal at two places, once in a solution that does not hold and once where a
  disjunction read at another opening makes it hold.  n, by A or by B, is needed below g, by its
  first solution, whose other premise needs X like the second, and below h under !!j.  The order
  of the premises decides where n is walked first.\<close>

ML \<open>
  local
    val n = goal [by [c "A"], by [c "B"]];
    val g = sub [by [under [("b", \<^typ>\<open>bool\<close>)] [] [by [needs [] [] n]], c "X"], by [c "X"]];
    val m = under [("j", nat)] [] [by [c "A"], by [c "B"]];
    val h = under [("ja", nat)] [] [by [needs [] [] n]];
  in
    val _ = S.expect
     [("a goal needed at two places, first where it does not hold", "X, \<And>j. A \<or> B",
        attempt (fn () => tidied (goal [by [g, m, h]]))),
      ("a goal needed at two places, first where it holds", "\<And>ja. A \<or> B, X",
        attempt (fn () => tidied (goal [by [h, m, g]])))];
  end;
\<close>

text \<open>Derivations made at random as above, in which a premise may need a goal made before: one
  made where the same hypotheses were in force, and which speaks of no parameter but those of
  the openings around.  An opening may repeat a hypothesis in force at a parameter that the
  goal below does not speak of: what is in force is then as before.  Some conditions are closed
  where they stand, by the hypotheses in force and P0, an assumption of the context; and some
  of those that are left, by P0.  Each is compared with the derivation that has every goal anew
  at each of its places: the same conditions, and each has the theorem of its goal.\<close>

ML \<open>
  val thy = Proof_Context.theory_of ctxt;
  val (_, ctxt0) = Assumption.add_assumes [Thm.cterm_of ctxt (prop "P0")] ctxt;
  fun from_P0 hyps A = Skip_Proof.make_thm thy (Logic.list_implies (prop "P0" :: hyps, A));

  (*the goals made so far, each with the parameters that it speaks of and the hypotheses in
    force where it was made*)
  type made = {goal: S.goal, speaks_of: term list, hyps: term list};
  fun shared (made: made list Unsynchronized.ref) depth params stock hyps =
    let
      val earlier =
        filter (fn {speaks_of, hyps = hyps', ...} =>
          subset (op =) (speaks_of, params) andalso eq_set (op aconv) (hyps', hyps)) (! made);
    in
      if not (null earlier) andalso random 2 = 0 then pick earlier
      else
        let
          val (solutions, speaks_of) =
            split_list (map (fn _ => shared_solution made depth params stock hyps)
              (1 upto 1 + random 2));
          val new =
            {goal = goal solutions, speaks_of = distinct (op =) (flat speaks_of), hyps = hyps};
        in Unsynchronized.change made (cons new); new end
    end
  and shared_solution made depth params stock hyps =
    split_list (map (fn _ => shared_premise made depth params stock hyps) (1 upto 1 + random 3))
    |> apsnd flat
  and shared_premise made depth params stock hyps =
    let
      fun parameters_in A = filter (fn x => Logic.occs (x, A)) params;
    in
      if depth = 0 orelse random 4 = 0 then
        let
          val A = pick stock;
          val closed = if random 8 = 0 then SOME (from_P0 hyps A) else NONE;
        in (S.Condition {cond = A, simp = NONE, closed = closed}, parameters_in A) end
      else
        let
          val (vs, hs, more) = pick (([], [], []) :: hd wrappers :: wrappers);
          val suffix = "_" ^ string_of_int (Unsynchronized.inc openings);
          val new = map (fn (x, T) => Free (x ^ suffix, T)) vs;
          val rename = Term.subst_free (map Free vs ~~ new);
          val hs' = map (rename o prop) hs;
          val heads = map (Term.head_of o HOLogic.dest_Trueprop);
          val repeats =
            not (null hs') andalso subset (op aconv) (heads hs', heads hyps) andalso random 4 > 0;
          val {goal, speaks_of, ...} =
            if repeats then shared made (depth - 1) params stock hyps
            else
              shared made (depth - 1) (new @ params) (map (rename o prop) more @ stock)
                (union (op aconv) hs' hyps);
        in
          (S.Premise
            {params = map2 (fn (x, _) => fn v => (x, dest_Free v)) vs new,
             hyps = map (fn h => {hyp = h, simp = NONE}) hs', goal = goal},
           subtract (op =) new speaks_of @ maps parameters_in hs')
        end
    end;

  (*the solutions that conditions show, whose number an option of a search bounds: the walk of
    a derivation doubles with each*)
  fun solutions_of conditions =
    fold (fold_aterms (fn \<^Const_>\<open>HOL.disj\<close> => Integer.add 1 | _ => I)) conditions 1;

  (*the derivations with a goal at several places*)
  val with_shared = Unsynchronized.ref 0;
  val _ =
    (1 upto 500) |> List.app (fn n =>
      \<^try>\<open>
        let
          val {goal = d, ...} =
            shared (Unsynchronized.ref []) (2 + random 3) [] (map prop ["A", "B", "C", "D"]) [];
          val once = S.numbered {anew = false} thy d and anew = S.numbered {anew = true} thy d;
          val left = #conditions (Concept_Search.tidy ctxt0 {derivation = once, closed = []});
          val closed = map (from_P0 []) (filter (fn _ => random 4 = 0) left);
          fun tidied derivation =
            S.tidied_found' false ctxt0 {derivation = derivation, closed = closed};
        in
          if solutions_of left > 10 then ()
          else if tidied once = tidied anew then
            if Inttab.size (#goals once) < Inttab.size (#goals anew)
            then ignore (Unsynchronized.inc with_shared) else ()
          else error (commas (tidied once) ^ " instead of " ^ commas (tidied anew))
        end
        catch exn => error ("derivation " ^ string_of_int n ^ ": " ^ Runtime.exn_message exn)\<close>);
  val _ = @{assert} (! with_shared > 100);
\<close>

end
