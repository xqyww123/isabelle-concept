theory Closing_Test
  imports Search_Test
begin

text \<open>Closing the conditions of rules (CONCEPT_FACT_CONDITION_PLAN.md): at a step, up to the
  first condition that stays open, and again on the condition as it is given to the user; by
  the premises in force, by the facts of the context, by one simplification in the contextual
  simpset.  The closings are the ready-made values of Concept_Search: no_closing, lookup_only
  and rewriting_and_lookup, the former scheme, and in one case the simplifier.  Each runs on the
  subgoal of a condition, which has the premises in force at the entrance of the search as its
  premises (C.assuming puts them with with_premises; C.under_assumed starts a search under a
  premise that the simplifier has assumed);
  rewriting_and_lookup rewrites the condition as a whole, with those premises known to the
  simplifier as premises, not as rewrite rules.  Every derivation found is also proved.\<close>

text \<open>A procedure of the selector Simpset on concept facts, as that of the base concept in
  concept_fact.ML: a concept fact that a search proves without conditions is true.  (Search_Nested_Test has one that counts its calls: its counter must not
  be shared, since the proofs of two theories run at the same time.)\<close>


text \<open>The tests of the search use procedures of their own in the place of the solver
  concept_fact, which that file puts into the simpset of the theory; it is switched off here.\<close>

declare [[concept_fact_solver_in_simp = false]]

ML \<open>
  fun closing_condition_proc ctxt ct =
    Concept_Fact.unconditional_fact
      (Concept_Search.simplifier (SOME (Config.get ctxt Concept_Type.condition_solver_step_limit)))
      ctxt (HOLogic.mk_Trueprop (Thm.term_of ct))
    |> Option.map (fn th => th RS @{thm Eq_TrueI});
\<close>

simproc_setup passive closing_condition ("grp G" | "cgrp G") = \<open>K closing_condition_proc\<close>

axiomatization tack :: "'a grp \<Rightarrow> bool"
    and tock :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and tock2 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and tock3 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and sch :: "'a grp \<Rightarrow> 'a grp"
    and tx :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and rp_outer :: "'a grp \<Rightarrow> bool"
    and rp_inner :: "'a grp \<Rightarrow> bool"
    and ty :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and tb :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and trucond :: "'a grp \<Rightarrow> bool"
    and tru :: "'a grp \<Rightarrow> 'a grp"
    and lg :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and tz :: "'a grp \<Rightarrow> 'a grp"
    and dp :: "nat \<Rightarrow> bool"
    and dq :: "nat \<Rightarrow> bool"
    and dqg :: "'a grp \<Rightarrow> 'a grp"
    and dz :: bool
    and lit :: "'a grp \<Rightarrow> 'a grp"
    and loopy :: "'a grp \<Rightarrow> 'a grp"
    and lf :: "nat \<Rightarrow> nat"
    and okcore :: "'a grp \<Rightarrow> 'a set"
    and ncore :: "'a grp \<Rightarrow> 'a set"
    and nc :: "'a grp \<Rightarrow> 'a grp"
    and nlcore :: "'a grp \<Rightarrow> 'a set"
    and nl :: "'a grp \<Rightarrow> 'a grp"
    and nrcore :: "'a grp \<Rightarrow> 'a set"
    and nr :: "'a grp \<Rightarrow> 'a grp"
    and macore :: "'a grp \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a set"
    and ma :: "'a grp \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a grp"
    and mo :: "'a grp \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and pacore :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a set"
    and pa :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and mp2 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and zq :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and zp :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and ph :: "'a grp \<Rightarrow> bool"
    and phg :: "'a grp \<Rightarrow> 'a grp"
    and sx :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and ix :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp"
  where tock_grp: "cyclic H \<Longrightarrow> tack G \<Longrightarrow> grp (tock G H)"
    and tock_free: "grp G \<Longrightarrow> grp (tock G H)"
    and tock2_grp: "cyclic H \<Longrightarrow> tack G \<Longrightarrow> grp (tock2 G H)"
    and tock3_grp: "cyclic H \<Longrightarrow> tack G \<Longrightarrow> grp (tock3 G H)"
    and tock3_free: "cgrp (center G) \<Longrightarrow> grp (tock3 G H)"
    and sch_grp: "(j::nat) \<le> j \<Longrightarrow> grp (sch G)"
    and tx_one: "cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> grp G \<Longrightarrow> cgrp (tx G H a)"
    and tx_two: "a \<in> H \<Longrightarrow> grp G \<Longrightarrow> cgrp (tx G H a)"
    and ty_a: "finite H \<Longrightarrow> grp G \<Longrightarrow> cgrp (ty G H a)"
    and ty_b: "cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> grp G \<Longrightarrow> cgrp (ty G H a)"
    and ty_c: "a \<in> H \<Longrightarrow> grp G \<Longrightarrow> cgrp (ty G H a)"
    and tb_grp: "cyclic H \<Longrightarrow> lf 0 = 1 \<Longrightarrow> grp (tb G H)"
    and tru_eq: "trucond G"
    and tru_grp: "trucond G \<Longrightarrow> grp (tru G)"
    and lg_loop: "lg G k = lg G (Suc k)"
    and tz_grp: "trucond (lg G 0) \<Longrightarrow> grp (tz G)"
    and dp_0: "dp 0"
    and dq_dp: "dp j \<Longrightarrow> dq j"
    and dqg_grp: "dq 0 \<Longrightarrow> grp (dqg G)"
    and lit_grp: "distinct [1::nat, 2, 3, 4, 5, 6, 7, 8] \<Longrightarrow> grp (lit G)"
    and loopy_grp: "lf 0 = 1 \<Longrightarrow> grp (loopy G)"
    and lf_loop: "lf k = lf (Suc k)"
    and okcore_eq: "cgrp (center G) \<Longrightarrow> okcore G = mon.carrier (grp.mon G)"
    and ncore_eq: "cgrp (nc G) \<Longrightarrow> ncore G = mon.carrier (grp.mon G)"
    and nc_comm: "distinct [1::nat, 2, 3, 4, 5, 6, 7, 8] \<Longrightarrow> cgrp (nc G)"
    and nlcore_eq: "cgrp (nl G) \<Longrightarrow> nlcore G = mon.carrier (grp.mon G)"
    and nl_comm: "lf 0 = 1 \<Longrightarrow> cgrp (nl G)"
    and nrcore_eq: "cgrp (nr G) \<Longrightarrow> nrcore G = mon.carrier (grp.mon G)"
    and nr_comm: "{} \<subseteq> mon.carrier (grp.mon G) \<Longrightarrow> cgrp (nr G)"
    and macore_eq: "cgrp (ma G n i) \<Longrightarrow> macore G n i = mon.carrier (grp.mon G)"
    and ma_comm: "i \<le> n \<Longrightarrow> cgrp (ma G n i)"
    and mo_grp: "(i < n \<longrightarrow> x \<in> macore G n i) \<Longrightarrow> i \<le> n \<Longrightarrow> grp (mo G n i x)"
    and pacore_eq: "cgrp (pa G H) \<Longrightarrow> pacore G H = mon.carrier (grp.mon G)"
    and pa_comm: "cyclic H \<Longrightarrow> cgrp (pa G H)"
    and mp2_grp:
      "(cyclic H \<longrightarrow> x \<in> pacore G H) \<Longrightarrow> (cyclic H \<and> central G H \<longrightarrow> x \<in> pacore G H) \<Longrightarrow>
        grp (mp2 G H x)"
    and zq_grp: "(k = 0 \<Longrightarrow> dp k) \<Longrightarrow> grp (zq G k)"
    and zp_grp: "dp k \<Longrightarrow> grp (zp G k)"
    and phg_grp: "ph G \<Longrightarrow> grp (phg G)"
    and sx_grp: "(\<And>y. y \<in> H \<Longrightarrow> y \<in> mon.carrier (grp.mon G)) \<Longrightarrow> grp (sx G H)"
    and ix_grp: "(a \<in> H \<Longrightarrow> a \<in> mon.carrier (grp.mon G)) \<Longrightarrow> grp (ix G H a)"

declare tock_grp [concept_intro] and tock_free [concept_intro] and lit_grp [concept_intro]
declare tock2_grp [concept_intro] and sch_grp [concept_intro]
declare tock3_grp [concept_intro] and tock3_free [concept_intro]
declare tx_one [concept_intro] and tx_two [concept_intro]
declare ty_a [concept_intro] and ty_b [concept_intro] and ty_c [concept_intro]
declare tb_grp [concept_intro] and tru_grp [concept_intro] and dqg_grp [concept_intro]
declare tz_grp [concept_intro]
declare loopy_grp [concept_intro] and nc_comm [concept_intro] and nl_comm [concept_intro]
declare nr_comm [concept_intro] and ma_comm [concept_intro] and mo_grp [concept_intro]
declare pa_comm [concept_intro] and mp2_grp [concept_intro]
declare zq_grp [concept_intro] and zp_grp [concept_intro]
declare phg_grp [concept_intro] and sx_grp [concept_intro] and ix_grp [concept_intro]

text \<open>sy_grp: a condition with a parameter that occurs in its premise only.  sz_grp: a
  condition with a premise that has a premise of its own.\<close>

axiomatization sy :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and sz :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and dr :: "nat \<Rightarrow> bool"
  where sy_grp: "(\<And>y. y \<in> H \<Longrightarrow> dr 0) \<Longrightarrow> grp (sy G H)"
    and sz_grp: "((a \<in> H \<Longrightarrow> dr 1) \<Longrightarrow> dr 2) \<Longrightarrow> grp (sz G H a)"

declare sy_grp [concept_intro] and sz_grp [concept_intro]

text \<open>A run of the selector Simpset inside a run of it: the procedure on rp_outer starts one,
  and that on rp_inner tells the simpset that the selector Simpset has replaced there, by the
  number of its simprocs.\<close>

ML \<open>
  val replaced_inside = Unsynchronized.ref ([]: int option list);
  fun rp_outer_proc ctxt ct =
    (ignore (Concept_Type.selector_rewrite ctxt
      (Thm.cterm_of ctxt
        (Syntax.read_term ctxt "rp_inner :: 'a grp \<Rightarrow> bool" $ Thm.term_of (Thm.dest_arg ct))));
     NONE: thm option);
  fun rp_inner_proc ctxt (_: cterm) =
    (Unsynchronized.change replaced_inside
      (cons (Option.map (length o #simprocs o Simplifier.dest_ss)
        (Concept_Type.replaced_simpset ctxt)));
     NONE: thm option);
\<close>

simproc_setup passive rp_outer ("rp_outer G") = \<open>K rp_outer_proc\<close>
simproc_setup passive rp_inner ("rp_inner G") = \<open>K rp_inner_proc\<close>

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (fn ctxt =>
  ctxt |> Simplifier.add_proc \<^simproc>\<open>closing_condition\<close>
  |> Simplifier.add_proc \<^simproc>\<open>rp_outer\<close> |> Simplifier.add_proc \<^simproc>\<open>rp_inner\<close>
  |> fold Simplifier.add_simp
    @{thms okcore_eq ncore_eq nlcore_eq nrcore_eq macore_eq pacore_eq tru_eq}))\<close>

ML \<open>
structure C =
struct
  structure I = Concept_Reasoner;
  val none = Concept_Search.no_closing;
  val lookup = Concept_Search.lookup_only;
  val full = Former_Scheme.rewriting_and_lookup NONE (SOME 400);
  val simp = Concept_Search.simplifier (SOME 400);

  (*one run of the solver of a closing on the condition s under the premises in force, inside
    a counter of simplifier steps around it: whether the run closed it, and what that counter
    counted*)
  fun around closing ctxt prems s =
    let
      val read = Syntax.read_prop ctxt;
      val ctxt' =
        Concept_Search.with_premises (map (Thm.assume o Thm.cterm_of ctxt o read) prems) ctxt;
      val (result, n) =
        Simp_Steps.counting 100000 (fn ctxt'' =>
          Concept_Search.closing_run_for_tests closing ctxt'' (read s)) ctxt';
    in
      (case result of
        Exn.Res (_, SOME (SOME _)) => "closed"
      | Exn.Res (_, SOME NONE) => "open"
      | Exn.Res (_, NONE) => "the bound was reached"
      | Exn.Exn exn => "RAISED " ^ General.exnName exn) ^
      "; the counter around counted " ^ (if n = 0 then "nothing" else "steps")
    end;

  (*the theorem of what a search found; its hypotheses must be among the assumptions of the
    context and the premises that the simplifier holds*)
  fun proved ctxt value =
    let val th = Concept_Search.prove ctxt value in
      if subset (op aconv) (Thm.hyps_of th,
          map Thm.term_of (Assumption.all_assms_of ctxt) @
          map Thm.prop_of (Simplifier.prems_of ctxt))
      then th
      else error ("hypotheses: " ^ commas (map (S.show ctxt) (Thm.hyps_of th)))
    end;

  (*the result, its derivation proved (proved)*)
  fun search closing ctxt s =
    let
      val r = Concept_Search.search {max_distance = NONE, closing = closing} ctxt (S.goal ctxt s);
      val _ = (case r of I.Found {value, ...} => ignore (proved ctxt value) | I.Failed _ => ());
    in S.result ctxt r end;

  (*the conditions for the user, and the theorem of the search (proved)*)
  fun left closing ctxt s =
    (case Concept_Search.search {max_distance = NONE, closing = closing} ctxt (S.goal ctxt s) of
      I.Found {value, ...} =>
        "[" ^ commas (map (S.show ctxt) (#conditions (Concept_Search.tidy ctxt value))) ^
          "]; proved: " ^ S.show ctxt (Thm.prop_of (proved ctxt value))
    | I.Failed _ => "nothing found");

  (*the context with these propositions as premises in force at the entrance of a search
    (with_premises), each assumed as it stands, as the method puts the premises of a subgoal;
    they are assumptions of the context too, so that the hypotheses of a theorem of the search
    are among them.  (The theorems of Assumption.add_assumes would not do: norm_hhf makes
    cyclic H of cyclic ((\<lambda>S. S) H) and cyclic ?K of \<And>K. cyclic K)*)
  fun assuming_terms ctxt ts =
    let
      val cts = map (Thm.cterm_of ctxt) ts;
      val (_, ctxt') = Assumption.add_assumes cts ctxt;
    in Concept_Search.with_premises (map Thm.assume cts) ctxt' end;
  fun assuming ctxt props = assuming_terms ctxt (map (Syntax.read_prop ctxt) props);

  (*what f gives in the context of a procedure on dz that the simplifier calls in
    prop \<Longrightarrow> dz, where it has assumed the premise prop: a search that f starts there has prop
    in force, and the simpset of its call has prop as a premise with its rules*)
  fun under_assumed ctxt prop f =
    let
      val inside = Unsynchronized.ref "the procedure was not called";
      val proc =
        Simplifier.make_simproc ctxt
         {name = "assumed", kind = Simplifier.Simproc, lhss = [\<^term>\<open>dz\<close>],
          proc = fn _ => fn ctxt' => fn _ => (inside := f ctxt'; NONE),
          identifier = []};
      val _ =
        Simplifier.asm_full_rewrite (Simplifier.add_proc proc ctxt)
          (Thm.cterm_of ctxt (Logic.mk_implies (Syntax.read_prop ctxt prop, \<^prop>\<open>dz\<close>)));
    in ! inside end;

  (*the premises of the theorems of the closed conditions of a derivation, at every depth: the
    hypotheses in force where each stands*)
  fun closed_premises (I.Goal {solutions, ...}) =
    solutions |> maps (fn I.Solution {premises, ...} =>
      premises |> maps
        (fn I.Concept {derivation, ...} => closed_premises derivation
          | I.Remaining {closed, ...} =>
              map (Logic.strip_imp_prems o Thm.prop_of) (the_list closed)));

  (*A procedure on ph G in the simpset of the context, which a closing of a condition ph G
    calls: it starts a search for goal there and keeps the hypotheses in force of that search,
    as the theorems of the conditions that it closes state them, the latest first.  It rewrites
    nothing*)
  val probed = Unsynchronized.ref ([]: term list list);
  fun probing goal ctxt =
    Simplifier.add_proc
      (Simplifier.make_simproc ctxt
        {name = "probing", kind = Simplifier.Simproc,
         lhss = [Syntax.read_term ctxt "ph (G :: 'a grp)"],
         proc = fn _ => fn ctxt' => fn _ =>
          ((case Concept_Search.search {max_distance = NONE, closing = none} ctxt' goal of
             I.Found {value, ...} =>
               Unsynchronized.change probed (fold cons (closed_premises (#derivation value)))
           | I.Failed _ => ());
           NONE),
         identifier = []})
      ctxt;

  (*the hypotheses in force of the searches that the procedure of probing has started while f
    ran, each list once, the earliest first; and the same text for the propositions props*)
  fun probed_while ctxt f =
    let
      val _ = probed := [];
      val _ = f ();
      fun shown hyps = "[" ^ commas (map (S.show ctxt) hyps) ^ "]";
    in
      rev (! probed) |> distinct (eq_list (op aconv)) |> map shown |> space_implode " "
    end;
  fun shown_hyps ctxt props = "[" ^ commas (map (S.show ctxt o Syntax.read_prop ctxt) props) ^ "]";

  (*a simproc that counts its calls on tack _, in the simpset of the context*)
  val tacks = Unsynchronized.ref 0;
  fun tacking ctxt =
    Simplifier.add_proc
      (Simplifier.make_simproc ctxt
        {name = "tacking", kind = Simplifier.Simproc,
         lhss = [Syntax.read_term ctxt "tack (G :: 'a grp)"],
         proc = fn _ => fn _ => fn _ => (Unsynchronized.inc tacks; NONE), identifier = []})
      ctxt;
  fun tacks_of f = (tacks := 0; ignore (f ()); string_of_int (! tacks));

  (*the subgoals that the proof method leaves on the goal s*)
  fun left_by_method ctxt s =
    (case
      Seq.pull
        (Concept_Fact.concept_fact_tac
          {instantiate = false, conditions = true, max_distance = NONE, warn_goal_limit = false}
          ctxt 1
          (Goal.init (Thm.cterm_of ctxt (S.goal ctxt s))))
     of
      SOME (st, _) => string_of_int (Thm.nprems_of st)
    | NONE => "failed");

  (*what this thread traces while f runs; the hook is one for all threads, so the tracing of the
    others is passed on*)
  val traced = S.traced;

  (*what a search traces of the closing of conditions, with concept_fact_trace or without*)
  fun trace' option closing ctxt s =
    traced (fn () =>
      ignore (Concept_Search.search {max_distance = NONE, closing = closing}
        (Config.put Concept_Type.trace option ctxt) (S.goal ctxt s)))
    |> filter (fn m =>
        String.isPrefix "a condition was closed" m orelse
        String.isPrefix "the simplification of a condition stopped" m)
    |> space_implode " ;; ";
  val trace = trace' true;
end
\<close>

lemma
  fixes G :: "'a grp" and H :: "'a set" and a x :: 'a and i n :: nat
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val cyc = C.assuming ctxt ["cyclic H"];
    val in_carrier = C.assuming ctxt ["a \<in> mon.carrier (grp.mon G)"];
    val basic =
      Former_Scheme.rewriting_and_lookup
        (SOME (Simplifier.simpset_of (put_simpset HOL_basic_ss ctxt))) (SOME 400);
    val looping = Simplifier.add_simp @{thm lf_loop} ctxt;
    val tacked = C.tacking ctxt;
    val _ = S.expect
     [("none: as today",
        "found: cgrp (dir G H) by dir_cyclic [cond cyclic H] | dir_central [" ^
          "cond central G H]; conditions [cyclic H \<or> central G H]",
        C.search C.none cyc "cgrp (dir G H)"),
      (*the rule dir_cyclic leaves no condition then: its solution ends the search*)
      ("lookup only: a premise in force at the entrance", "found: cgrp (dir G H) by dir_cyclic [cond cyclic H = True]; conditions []",
        C.search C.lookup cyc "cgrp (dir G H)"),
      ("full: a premise in force at the entrance", "found: cgrp (dir G H) by dir_cyclic [cond cyclic H = True]; conditions []",
        C.search C.full cyc "cgrp (dir G H)"),
      (*a premise that the simplifier has assumed, around a search that a procedure starts: a
        hypothesis in force there, and a rule of the simpset of the call*)
      ("full: a premise that the simplifier has assumed",
        "found: cgrp (dir G H) by dir_cyclic [cond cyclic H = True]; conditions []",
        C.under_assumed ctxt "cyclic H" (fn ctxt' => C.search C.full ctxt' "cgrp (dir G H)")),
      ("a conjunct of a premise", "found: cgrp (dir G H) by dir_cyclic [cond cyclic H = True]; conditions []",
        C.search C.full (C.assuming ctxt ["central G H \<and> cyclic H"]) "cgrp (dir G H)"),
      (*the lookup compares a premise as it stands: none of these is cyclic H*)
      ("premises of other shapes, lookup only",
        "found: cgrp (dir G H) by dir_cyclic [cond cyclic H] | dir_central [" ^
          "cond central G H]; conditions [cyclic H \<or> central G H]",
        C.search C.lookup
          (C.assuming ctxt ["a \<in> H", "H = H", "cyclic H \<longrightarrow> central G H", "\<And>K. cyclic K"])
          "cgrp (dir G H)"),
      (*a premise with a parameter is taken as a rule*)
      ("a premise with a parameter, lookup only",
        "found: cgrp (dir G H) by dir_cyclic [cond cyclic H = True]; conditions []",
        C.search C.lookup (C.assuming ctxt ["\<And>K::'a set. cyclic K"]) "cgrp (dir G H)"),
      (*the rewriting of the condition alone has the premises as premises, not as rewrite
        rules, and the lookup compares them as they stand: none closes cyclic H*)
      ("premises of other shapes",
        "found: cgrp (dir G H) by dir_cyclic [cond cyclic H] | dir_central [" ^
          "cond central G H]; conditions [cyclic H \<or> central G H]",
        C.search C.full
          (C.assuming ctxt ["a \<in> H", "H = H", "cyclic H \<longrightarrow> central G H", "\<And>K. cyclic K"])
          "cgrp (dir G H)"),
      (*lookup_only closes a condition that is literally a hypothesis in force, whatever its
        shape (the last section has one whose premise's premise has a premise): the premise in
        force is taken as a rule, and each of its own premises is solved by a premise of the
        subgoal (lookup_solver).  Here the condition of
        sx_grp, \<And>y. y \<in> H \<Longrightarrow> y \<in> mon.carrier (grp.mon G), is the premise in force, put by with_premises,
        then assumed by the simplifier: closed*)
      ("lookup only: a condition with a parameter that is a premise in force",
        "found: grp (sx G H) by sx_grp [cond \<And>y. y \<in> H \<Longrightarrow> y \<in> mon.carrier (grp.mon G) = True]; " ^
          "conditions []",
        C.search C.lookup (C.assuming ctxt ["\<And>y. y \<in> H \<Longrightarrow> y \<in> mon.carrier (grp.mon G)"])
          "grp (sx G H)"),
      ("lookup only: a condition with a parameter that the simplifier has assumed",
        "found: grp (sx G H) by sx_grp [cond \<And>y. y \<in> H \<Longrightarrow> y \<in> mon.carrier (grp.mon G) = True]; " ^
          "conditions []",
        C.under_assumed ctxt "\<And>y. y \<in> H \<Longrightarrow> y \<in> mon.carrier (grp.mon G)"
          (fn ctxt' => C.search C.lookup ctxt' "grp (sx G H)")),
      (*the same where the parameter occurs in the premise only, \<And>y. y \<in> H \<Longrightarrow> dr 0: the
        premise taken as a rule leaves y \<in> H at a variable, which the premise of the subgoal
        gives its value: closed*)
      ("lookup only: a premise in force whose parameter is in its premise only",
        "found: grp (sy G H) by sy_grp [cond \<And>y. y \<in> H \<Longrightarrow> dr 0 = True]; conditions []",
        C.search C.lookup (C.assuming ctxt ["\<And>y. y \<in> H \<Longrightarrow> dr 0"]) "grp (sy G H)"),
      ("lookup only: the same, assumed by the simplifier",
        "found: grp (sy G H) by sy_grp [cond \<And>y. y \<in> H \<Longrightarrow> dr 0 = True]; conditions []",
        C.under_assumed ctxt "\<And>y. y \<in> H \<Longrightarrow> dr 0"
          (fn ctxt' => C.search C.lookup ctxt' "grp (sy G H)")),
      (*a premise in force with a premise that has a premise of its own,
        (a \<in> H \<Longrightarrow> dr 1) \<Longrightarrow> dr 2: taken as a rule it leaves a \<in> H \<Longrightarrow> dr 1, which the premise
        of the subgoal of that shape solves, its premise by assumption: closed*)
      ("lookup only: a premise in force with a premise that has a premise",
        "found: grp (sz G H a) by sz_grp [cond (a \<in> H \<Longrightarrow> dr 1) \<Longrightarrow> dr 2 = True]; " ^
          "conditions []",
        C.search C.lookup (C.assuming ctxt ["(a \<in> H \<Longrightarrow> dr 1) \<Longrightarrow> dr 2"])
          "grp (sz G H a)"),
      (*the same without a parameter: the condition a \<in> H \<Longrightarrow> a \<in> mon.carrier (grp.mon G) of ix_grp is
        the premise in force; its subgoal is in HHF normal form, and the focus closes it by that
        premise taken as a rule: closed*)
      ("lookup only: a condition A \<Longrightarrow> B that is a premise in force",
        "found: grp (ix G H a) by ix_grp [cond a \<in> H \<Longrightarrow> a \<in> mon.carrier (grp.mon G) = True]; " ^
          "conditions []",
        C.search C.lookup (C.assuming ctxt ["a \<in> H \<Longrightarrow> a \<in> mon.carrier (grp.mon G)"])
          "grp (ix G H a)"),
      (*a premise of the simplifier that is no hypothesis in force: the axiom dp 0, put by
        Simplifier.add_prems, assumes nothing, so it is not in force and not a premise of the
        subgoal dp 0.  looked_up reads the premises of the simplifier beside those of the
        subgoal: closed.  Without them the condition is left: conditions [dp 0]*)
      ("lookup only: a premise of the simplifier that is no hypothesis in force",
        "found: grp (zp G 0) by zp_grp [cond dp 0 = True]; conditions []",
        C.search C.lookup (Simplifier.add_prems [@{thm dp_0}] ctxt) "grp (zp G 0)"),
      ("simplification",
        "found: grp (sub G {}) by sub_grp [cond {} \<subseteq> mon.carrier (grp.mon G) = True]; " ^
          "conditions []",
        C.search C.full ctxt "grp (sub G {})"),
      ("lookup only does not simplify",
        "found: grp (sub G {}) by sub_grp [cond {} \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [{} \<subseteq> mon.carrier (grp.mon G)]",
        C.search C.lookup ctxt "grp (sub G {})"),
      (*{a} \<subseteq> mon.carrier (grp.mon G) becomes a \<in> mon.carrier (grp.mon G), which is a premise*)
      ("simplification, then a premise",
        "found: grp (sub G {a}) by sub_grp [cond {a} \<subseteq> mon.carrier (grp.mon G) = True]; " ^
          "conditions []",
        C.search C.full in_carrier "grp (sub G {a})"),
      ("a given simpset",
        "found: grp (sub G {}) by sub_grp [cond {} \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [{} \<subseteq> mon.carrier (grp.mon G)]",
        C.search basic ctxt "grp (sub G {})"),
      (*a premise is looked up by its beta-eta normal form: here it is cyclic ((\<lambda>S. S) H)*)
      ("a premise that is not in normal form", "found: cgrp (dir G H) by dir_cyclic [cond cyclic H = True]; conditions []",
        C.search C.lookup
          (C.assuming_terms ctxt
            [HOLogic.mk_Trueprop
              (Syntax.read_term ctxt "cyclic :: 'a set \<Rightarrow> bool" $
                (Abs ("S", \<^typ>\<open>'a set\<close>, Bound 0) $ Free ("H", \<^typ>\<open>'a set\<close>)))])
          "cgrp (dir G H)"),
      (*CHANGED: the subgoal is closed with its schematic variables fixed, where it holds for
        every value of them: j \<le> j is True (before: a schematic condition was only looked up)*)
      ("a schematic condition is simplified with its variable fixed",
        "found: grp (sch G) by sch_grp [cond ?j \<le> ?j = True]; conditions []",
        C.search C.full ctxt "grp (sch G)"),
      (*CHANGED: ?x is a variable that the rule mid_at leaves, and the solver of the call
        gives it the value a by the premise a \<in> mon.carrier (grp.mon G) (before: the premise gave no
        value to ?x, and with ?x fixed nothing closes the subgoal)*)
      ("a variable that the rule leaves gets its value from a premise in force",
        "found: cgrp (mid G) by mid_at [cond a \<in> mon.carrier (grp.mon G) = True]; " ^
          "conditions []",
        C.search C.full in_carrier "cgrp (mid G)"),
      (*the option off: no value, and with ?x fixed nothing closes the subgoal*)
      ("a schematic condition is only looked up",
        "found: cgrp (mid G) by mid_at [cond ?x \<in> mon.carrier (grp.mon G)]; " ^
          "conditions [?x \<in> mon.carrier (grp.mon G)]",
        C.search C.full
          (Config.put Concept_Search.instantiate_rule_variables false in_carrier)
          "cgrp (mid G)"),
      (*208 simplifier steps, more than a run of the selector Simpset has*)
      ("within the bound",
        "found: grp (lit G) by lit_grp [cond distinct [1, 2, 3, 4, 5, 6, 7, 8] = True]; " ^
          "conditions []",
        C.search C.full ctxt "grp (lit G)"),
      ("over the bound",
        "found: grp (loopy G) by loopy_grp [cond lf 0 = 1]; conditions [lf 0 = 1]",
        C.search C.full looping "grp (loopy G)"),
      (*the call sites of the package take the bound on the steps of a closing from the
        option concept_fact_condition_solver_step_limit: the 208 steps fit its default of 400,
        and not 150*)
      ("the method, the option at its default: conditions left", "0",
        C.left_by_method ctxt "grp (lit G)"),
      ("the method, the option lowered: conditions left", "1",
        C.left_by_method (Config.put Concept_Type.condition_solver_step_limit 150 ctxt)
          "grp (lit G)"),
      (*the trying of a step closes its conditions in order, up to the first that stays open.
        tock3_grp has no goal and comes before tock3_free: its trying runs at the Done of the
        top goal.  tock3_free then solves the goal without a condition, and the conditions of
        tock3_grp are not read for the result.  cyclic H stays open: tack G is not tried*)
      ("not tried after an open condition: tacks", "0",
        C.tacks_of (fn () => C.search C.full tacked "grp (tock3 G H)")),
      ("tried after a closed one: tacks", "1",
        C.tacks_of (fn () => C.search C.full (C.assuming tacked ["cyclic H"]) "grp (tock3 G H)")),
      (*tock_free closes the goal at once, before the trying of tock_grp runs*)
      ("not tried where another step closes the goal at once: tacks", "0",
        C.tacks_of (fn () => C.search C.full (C.assuming tacked ["cyclic H"]) "grp (tock G H)")),
      (*tack G is tried at the step, where it stays open.  That run starts no search, so what
        it gave holds wherever tack G comes again in the search: where the condition is read
        for the result, in another situation, it is taken, and tack G is not simplified again*)
      ("simplified at the step only, not again where it is read: tacks", "1",
        C.tacks_of (fn () => C.search C.full (C.assuming tacked ["cyclic H"]) "grp (tock2 G H)")),
      (*the selector simproc of the contextual simpset runs in a closing: at the step the
        condition of tw_one, a \<in> mon.carrier (grp.mon (pam.grp G H)), becomes the premise a \<in> H and is
        closed, so that tw_one leaves no condition and its solution ends the search.  (Before,
        the closing had no simproc of the package: the condition stayed open at the step and
        was closed as it was given to the user, beside tw_two.)
        REVIEW: this case no longer shows a condition that is closed only as it is given to the
        user; a condition that only the selector Simpset rewrites would show it again*)
      ("the condition as it is given to the user is closed",
        "found: cgrp (tw (pam.grp G H) H a) by tw_one " ^
          "[cond a \<in> mon.carrier (grp.mon (pam.grp G H)) = True, " ^
          "(grp (pam.grp G H) by pam_grp)]; conditions []",
        C.search C.full (C.assuming ctxt ["a \<in> H"]) "cgrp (tw (pam.grp G H) H a)"),
      (*the solution of tx_one comes first: the selector simproc of the contextual simpset
        makes its condition cyclic H in the closing at the step, which the premise closes, so
        that nothing is left and tx_two is not collected.  (Before, the condition was closed
        only as it was given to the user; the result was the same)*)
      ("a first solution that leaves no condition ends the search",
        "found: cgrp (tx (pam.grp G H) H a) by tx_one " ^
          "[cond cyclic (mon.carrier (grp.mon (pam.grp G H))) = True, " ^
          "(grp (pam.grp G H) by pam_grp)]; conditions []",
        C.search C.full cyc "cgrp (tx (pam.grp G H) H a)"),
      (*the condition of ty_b becomes cyclic H in the closing at the step, through the
        selector simproc of the contextual simpset, and the premise closes it: ty_b leaves no
        condition, and its solution ends the search before ty_a and ty_c.  (Before, ty_a came
        first, and ty_b, whose condition was closed only as it was given to the user, tied with
        it and ended the collecting.)
        REVIEW: this case no longer shows a tie that ends the collecting; a condition that only
        the selector Simpset rewrites would show it again*)
      ("a tie that leaves no condition ends the collecting",
        "found: cgrp (ty (pam.grp G H) H a) by ty_b " ^
          "[cond cyclic (mon.carrier (grp.mon (pam.grp G H))) = True, " ^
          "(grp (pam.grp G H) by pam_grp)]; conditions []",
        C.search C.full cyc "cgrp (ty (pam.grp G H) H a)"),
      (*the condition of dir_cyclic is closed: its step leaves none, and solves the goal at the
        distance 0 with the one goal told*)
      ("a user rule whose conditions are closed",
        "found: cgrp (dir G H) by dir_cyclic [cond cyclic H = True]; conditions []",
        C.search C.full (Config.put Concept_Search.goal_limit 1 cyc) "cgrp (dir G H)"),
      (*the selector Simpset makes the condition True: nothing is left to close*)
      ("a condition that the selector Simpset makes true",
        "found: grp (tru G) by tru_grp [cond trucond G = True]; conditions []",
        C.search C.full ctxt "grp (tru G)"),
      (*the 208 steps that close distinct [1 .. 8] count on the bound of the closing alone, not
        on a bound around the search*)
      ("a closing does not count on a bounded run around the search",
        "found: grp (lit G) by lit_grp [cond distinct [1, 2, 3, 4, 5, 6, 7, 8] = True]; " ^
          "conditions []",
        (case Simp_Steps.limited 50 (fn ctxt' => C.search C.full ctxt' "grp (lit G)") ctxt of
          SOME found => found
        | NONE => "the bound around was reached")),
      (*a closing without a bound of its own opens no counter and takes none away: its steps
        count where it runs; one with a bound counts on a counter of its own alone*)
      ("a closing without a bound counts where it runs",
        "closed; the counter around counted steps",
        C.around (Concept_Search.simplifier NONE) ctxt []
          "distinct [1::nat, 2, 3, 4, 5, 6, 7, 8]"),
      ("a closing with a bound counts on its own counter alone",
        "closed; the counter around counted nothing",
        C.around C.simp ctxt [] "distinct [1::nat, 2, 3, 4, 5, 6, 7, 8]"),
      (*the parameters of a condition go in front of the premises in force without a step*)
      ("the parameters of a condition take no step",
        "closed; the counter around counted nothing",
        C.around C.lookup ctxt ["(0::nat) < 1", "\<And>i::nat. i < 3 \<Longrightarrow> i < 5"]
          "\<And>i::nat. i < 3 \<Longrightarrow> i < 5"),
      (*the HHF normal form of the subgoal is made inside the run: a premise in force that is
        not in it is rewritten, and that step is the run's*)
      ("the HHF normal form of a subgoal counts inside the run",
        "closed; the counter around counted nothing",
        C.around C.simp ctxt ["(0::nat) < 1 \<Longrightarrow> (\<And>j::nat. 0 \<le> j)"]
          "\<And>i::nat. i < 3 \<Longrightarrow> i < 5"),
      (*at the step the closing of trucond (lg G 0) reaches its bound; the selector Simpset
        then makes the condition true, so that nothing is left*)
      ("a condition made true after its closing reached the bound",
        "found: grp (tz G) by tz_grp [cond trucond (lg G 0) = True]; conditions []",
        C.search C.full (Simplifier.add_simp @{thm lg_loop} ctxt) "grp (tz G)"),
      (*a search started inside a simplification at depth 1, under simp_depth_limit = 1: the
        closing of dq 0 tries the conditional rule dq_dp as one started outside does*)
      ("a closing starts at simp depth 0",
        "found: grp (dqg G) by dqg_grp [cond dq 0 = True]; conditions []",
        let
          val deep =
            ctxt |> Simplifier.add_simps @{thms dp_0 dq_dp}
            |> Config.put Simplifier.simp_depth_limit 1;
          val inside = Unsynchronized.ref "";
          val proc =
            Simplifier.make_simproc deep
             {name = "deep", kind = Simplifier.Simproc, lhss = [\<^term>\<open>dz\<close>],
              proc = fn _ => fn ctxt' => fn _ =>
                (inside := C.search C.full ctxt' "grp (dqg G)"; NONE),
              identifier = []};
          val _ = Simplifier.rewrite (Simplifier.add_proc proc deep) \<^cterm>\<open>dz\<close>;
        in ! inside end),
      (*The selector Simpset rewrites pacore G H when the goal is told, where a search that it
        starts proves cgrp (pa G H) by pa_comm: that search has the premise cyclic H in force at
        the entrance as a hypothesis in force, which closes the condition of pa_comm.  (Before,
        the slot of these premises was empty in the context of a situation of the search: with
        the premise put by with_premises, the search inside left cyclic H open, as below without
        the premise).  The goal as it is written leaves the condition on pacore G H open at the
        step of sub_grp; the goal of its form leaves none, so its solution is the one found*)
      ("a search that the selector Simpset starts has the premises in force at the entrance",
        "found: grp (sub G (pacore G H)) by form [(grp (sub G (mon.carrier (grp.mon G))) by " ^
          "sub_grp [" ^
          "cond mon.carrier (grp.mon G) \<subseteq> mon.carrier (grp.mon G) = True])]; conditions []",
        C.search C.full cyc "grp (sub G (pacore G H))"),
      ("the same without the premise",
        "found: grp (sub G (pacore G H)) by sub_grp [" ^
          "cond pacore G H \<subseteq> mon.carrier (grp.mon G)]; conditions [pacore G H \<subseteq> mon.carrier (grp.mon G)]",
        C.search C.full ctxt "grp (sub G (pacore G H))"),
      (*CHANGED: the former scheme rewrites a condition with a premise of its own as a whole, as
        the former closing did: n = 0 is assumed, a rewrite rule there, and dp n becomes dp 0,
        which the simp rule dp_0 makes True.  (Before, the premise of the condition was taken
        for a hypothesis in force, a premise of the simplifier only, and dp n was rewritten
        alone: left)*)
      ("a condition with a premise of its own is rewritten as a whole",
        "found: grp (zq G n) by zq_grp [cond n = 0 \<Longrightarrow> dp n = True]; conditions []",
        C.search C.full (Simplifier.add_simp @{thm dp_0} ctxt) "grp (zq G n)"),
      (*a hypothesis in force is a premise of the simplifier, not a rewrite rule: n = 0 does not
        rewrite dp n*)
      ("a hypothesis in force rewrites nothing",
        "found: grp (zp G n) by zp_grp [cond dp n]; conditions [dp n]",
        C.search C.full (C.assuming (Simplifier.add_simp @{thm dp_0} ctxt) ["n = 0"])
          "grp (zp G n)"),
      ("unconditional search", "found",
        (case Concept_Search.search_unconditional C.full cyc (S.goal ctxt "cgrp (dir G H)") of
          SOME _ => "found" | NONE => "none")),
      ("unconditional search, none", "none",
        (case Concept_Search.search_unconditional C.none cyc (S.goal ctxt "cgrp (dir G H)") of
          SOME _ => "found" | NONE => "none"))];
  \<close>

  text \<open>The trace.\<close>
  ML_val \<open>
    val ctxt = \<^context>;
    (*CHANGED in every closed case: the sentence names the solver of the closing, here
      rewriting and lookup, and shows the subgoal, the condition under the premises of the
      simplifier; the sentences of a lookup and of a simplification and a lookup are gone.  The
      trace prints the condition as the user sees it, in the notation of concepts*)
    val _ = S.expect
     [("a premise",
        "a condition was closed by rewriting and lookup:\n  condition: cyclic H \<Longrightarrow> cyclic H",
        C.trace C.full (C.assuming ctxt ["cyclic H"]) "cgrp (dir G H)"),
      ("the simplifier",
        "a condition was closed by rewriting and lookup:\n  condition: {} \<subseteq> carrier\<^bsub>G\<^esub>",
        C.trace C.full ctxt "grp (sub G {})"),
      ("the simplifier and a premise",
        "a condition was closed by rewriting and lookup:\n" ^
          "  condition: a \<in> carrier\<^bsub>G\<^esub> \<Longrightarrow> {a} \<subseteq> carrier\<^bsub>G\<^esub>",
        C.trace C.full (C.assuming ctxt ["a \<in> mon.carrier (grp.mon G)"]) "grp (sub G {a})"),
      ("the bound",
        "the simplification of a condition stopped: it reached its bound of 400 simplifier " ^
          "steps\n  simplifying: lf 0 = 1",
        C.trace C.full (Simplifier.add_simp @{thm lf_loop} ctxt) "grp (loopy G)"),
      ("no trace without the option", "",
        C.trace' false C.full (C.assuming ctxt ["cyclic H"]) "cgrp (dir G H)"),
      (*tw_one alone is in the result: its condition is closed at the step, the selector
        simproc of the contextual simpset making it the premise.  (Before, tw_two had the premise
        as its condition, and tw_one as its condition was given to the user: one line for the
        two, that a premise of the simplifier closed a \<in> H.)
        REVIEW: as for the search on this goal above*)
      ("a condition closed as it is given to the user",
        "a condition was closed by rewriting and lookup:\n" ^
          "  condition: a \<in> H \<Longrightarrow> a \<in> carrier\<^bsub>pam.grp G H\<^esub>",
        C.trace C.full (C.assuming ctxt ["a \<in> H"]) "cgrp (tw (pam.grp G H) H a)"),
      (*tock_grp closes cyclic H at its step, but tock_free solves the goal*)
      ("a closing outside the result is not traced", "",
        C.trace C.full (C.assuming ctxt ["cyclic H"]) "grp (tock G H)"),
      (*lf 0 = 1 is not tried at the step, after cyclic H, which stays open; it reaches the
        bound when it is read*)
      ("a bound reached when the condition is read",
        "the simplification of a condition stopped: it reached its bound of 400 simplifier " ^
          "steps\n  simplifying: lf 0 = 1",
        C.trace C.full (Simplifier.add_simp @{thm lf_loop} ctxt) "grp (tb G H)"),
      ("a condition that the selector Simpset makes true is not traced", "",
        C.trace C.full ctxt "grp (tru G)"),
      (*the bound that its closing reached at the step is not told of a condition that holds*)
      ("a condition made true after its closing reached the bound is not traced", "",
        C.trace C.full (Simplifier.add_simp @{thm lg_loop} ctxt) "grp (tz G)"),
      (*the search inside closes distinct [1 .. 8]: that is no condition of the result*)
      ("the conditions of the result only, not those of a search inside",
        "a condition was closed by rewriting and lookup:\n" ^
          "  condition: carrier\<^bsub>G\<^esub> \<subseteq> carrier\<^bsub>G\<^esub>",
        C.trace C.full ctxt "grp (sub G (ncore G))")];
  \<close>

  text \<open>Searches inside a search: the selector Simpset rewrites ncore G and the like where a
    search proves the condition of their equation.\<close>
  ML_val \<open>
    val ctxt = \<^context>;
    val looping = Simplifier.add_simp @{thm lf_loop} ctxt;
    val _ = S.expect
     [(*the search for cgrp (nc G) closes distinct [1 .. 8] in 208 steps: they do not count for
        the run of the selector Simpset around it, which has 150*)
      ("inside: its own bound",
        "found: grp (sub G (ncore G)) by form [(grp (sub G (mon.carrier (grp.mon G))) by " ^
          "sub_grp [" ^
          "cond mon.carrier (grp.mon G) \<subseteq> mon.carrier (grp.mon G) = True])]; conditions []",
        C.search C.full ctxt "grp (sub G (ncore G))"),
      (*the procedure of the selector Simpset asks for lookup and simplification: inside a
        search that closes nothing, nothing is closed*)
      ("inside: follows the outermost search",
        "found: grp (sub G (ncore G)) by sub_grp [cond ncore G \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [ncore G \<subseteq> mon.carrier (grp.mon G)]",
        C.search C.none ctxt "grp (sub G (ncore G))"),
      (*the simplification of lf 0 = 1 reaches its bound: the condition stays open, and the run
        of the selector Simpset around goes on to rewrite okcore G.  The goal as it is written
        and the goal of its form both leave a condition at the distance 0: the first solution
        found is that of the goal as it is written, by fewer steps.  Its condition is given to
        the user as the selector Simpset reads it, which is what the goal of the form leaves.
        The solution by the goal of the form ties with it and asks for the same condition: it
        enters without the result being evaluated again and is left out of what the search
        gives*)
      ("inside: over the bound, the run of the selector Simpset goes on",
        "found: grp (sub G (okcore G \<union> nlcore G)) by sub_grp [" ^
          "cond okcore G \<union> nlcore G \<subseteq> mon.carrier (grp.mon G) = " ^
          "mon.carrier (grp.mon G) \<union> nlcore G \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [mon.carrier (grp.mon G) \<union> nlcore G \<subseteq> mon.carrier (grp.mon G)]",
        C.search C.full looping "grp (sub G (okcore G \<union> nlcore G))"),
      (*under i < n the search for cgrp (ma G n i) closes i \<le> n by simplification with that
        premise; the search outside has no such premise*)
      ("inside: what its premise closes stays open outside",
        "found: grp (mo G n i x) by mo_grp [cond i < n \<longrightarrow> x \<in> macore G n i = " ^
          "i < n \<longrightarrow> x \<in> mon.carrier (grp.mon G), cond i \<le> n]; " ^
          "conditions [i < n \<longrightarrow> x \<in> mon.carrier (grp.mon G), i \<le> n]",
        C.search C.full ctxt "grp (mo G n i x)"),
      (*cgrp (pa G H) is proved under cyclic H, by that premise.  Under cyclic H \<and> central G H
        that theorem is not taken: the simplifier holds the conjunction, not cyclic H*)
      ("inside: a fact proved under a premise, and a conjunction with it",
        "found: grp (mp2 G H x) by mp2_grp [cond cyclic H \<longrightarrow> x \<in> pacore G H = " ^
          "cyclic H \<longrightarrow> x \<in> mon.carrier (grp.mon G), " ^
          "cond cyclic H \<and> central G H \<longrightarrow> x \<in> pacore G H = " ^
          "cyclic H \<and> central G H \<longrightarrow> x \<in> mon.carrier (grp.mon G)]; " ^
          "conditions [cyclic H \<longrightarrow> x \<in> mon.carrier (grp.mon G), " ^
          "cyclic H \<and> central G H \<longrightarrow> x \<in> mon.carrier (grp.mon G)]",
        C.search C.full ctxt "grp (mp2 G H x)"),
      (*a run inside a run keeps what the first one replaced: the simpset of the context*)
      ("the simpset replaced, in a run of the selector Simpset inside a run",
        "[" ^ string_of_int (length (#simprocs (Simplifier.dest_ss (Simplifier.simpset_of ctxt)))) ^
          "]",
        (replaced_inside := [];
         ignore (Concept_Type.selector_rewrite ctxt
          (Thm.cterm_of ctxt (Syntax.read_term ctxt "rp_outer G")));
         "[" ^ commas (map (fn SOME n => string_of_int n | NONE => "none") (! replaced_inside)) ^
           "]")),
      (*no search around: the 208 steps that close distinct [1 .. 8] do not count for the run of
        the selector Simpset that starts the search, which has 150*)
      (*REVIEW: the procedure closes with the ready-made simplifier now; its steps on
        distinct [1 .. 8] are assumed to stay within the bound of 400 as those of the rewriting*)
      ("started by the selector Simpset: its closings do not count for that run",
        "ncore G \<equiv> mon.carrier (grp.mon G)",
        (case
          Concept_Type.selector_rewrite ctxt
            (Thm.cterm_of ctxt (Syntax.read_term ctxt "ncore G"))
         of
          SOME th => S.show ctxt (Thm.prop_of th)
        | NONE => "none")),
      (*no search around: the condition {} \<subseteq> mon.carrier (grp.mon G) of nr_comm is closed in the simpset
        of the context, which the selector Simpset has replaced*)
      ("started by the selector Simpset: the simpset that it replaced",
        "nrcore G \<equiv> mon.carrier (grp.mon G)",
        (case
          Concept_Type.selector_rewrite ctxt
            (Thm.cterm_of ctxt (Syntax.read_term ctxt "nrcore G"))
         of
          SOME th => S.show ctxt (Thm.prop_of th)
        | NONE => "none"))];
  \<close>

  text \<open>The hypotheses in force of a search that a closing starts: those that the simplifier of
    the closing has assumed from the subgoal of the condition, each once (solver_context_of,
    local_prem_thms).  The condition ph G of phg_grp stays open; the procedure of C.probing
    on it starts a search for grp (sub G {}), whose condition {} \<subseteq> mon.carrier (grp.mon G) is closed
    under the hypotheses in force of that search, which its theorem states.\<close>
  ML_val \<open>
    val ctxt = \<^context>;
    val probing = C.probing (S.goal ctxt "grp (sub G {})") ctxt;
    val _ = S.expect
     [(*A hypothesis in force with an outer !!, under the former scheme: rewriting_tac gives the
        simplifier the hypotheses in force each assumed as it stands, so the search inside has
        \<And>j. j < n \<Longrightarrow> a \<in> H in force.  Pins Thm.assume of the asms of the focus in
        rewriting_tac: with the copies of the focus (P |- ?j < n \<Longrightarrow> a \<in> H), which
        assumed_prems drops, nothing is in force there: []*)
      ("inside a closing: a hypothesis in force with an outer !!",
        C.shown_hyps ctxt ["\<And>j. j < n \<Longrightarrow> a \<in> H"],
        C.probed_while ctxt (fn () =>
          C.search C.full (C.assuming probing ["\<And>j. j < n \<Longrightarrow> a \<in> H"]) "grp (phg G)")),
      (*A premise put by with_premises that the simplifier of the closing rewrites as it assumes
        it: asm_full_simp_tac assumes x \<in> H \<and> x \<in> mon.carrier (grp.mon G) (Int_iff), and the search
        inside has that alone in force.  Pins Premises.put [] in solver_context_of: without it
        the premise as it was put is in force too:
        [x \<in> H \<inter> mon.carrier (grp.mon G), x \<in> H \<and> x \<in> mon.carrier (grp.mon G)]*)
      ("inside a closing: a premise put by with_premises, as the simplifier assumed it",
        C.shown_hyps ctxt ["x \<in> H \<and> x \<in> mon.carrier (grp.mon G)"],
        C.probed_while ctxt (fn () =>
          C.search C.simp (C.assuming probing ["x \<in> H \<inter> mon.carrier (grp.mon G)"]) "grp (phg G)")),
      (*The outermost search starts under cyclic H, which the simplifier has assumed: the
        simpset of the call keeps it as a premise, and rewriting_tac adds it again from the
        subgoal, so that the simplifier holds it twice where the search inside starts.  Pins
        distinct in local_prem_thms: without it [cyclic H, cyclic H]*)
      ("inside a closing: a premise that the simplifier has assumed, once",
        C.shown_hyps ctxt ["cyclic H"],
        C.probed_while ctxt (fn () =>
          C.under_assumed probing "cyclic H" (fn ctxt' => C.search C.full ctxt' "grp (phg G)")))];
  \<close>
  show ?thesis ..
qed

lemma
  fixes G :: "'a grp" and H :: "'a set" and a :: 'a
  assumes g [concept_intro]: "grp G" and e [simp]: "H = {}" and c: "cyclic H"
    and m: "a \<in> mon.carrier (grp.mon G)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [(*H \<subseteq> mon.carrier (grp.mon G) is closed by the simp rule e of the proof alone*)
      ("a simp rule of the proof",
        "found: grp (sub G H) by sub_grp [cond H \<subseteq> mon.carrier (grp.mon G) = True]; " ^
          "conditions []",
        C.search C.full ctxt "grp (sub G H)"),
      (*c is no premise of the simplifier: the lookup table of the context has it*)
      ("a fact of the context",
        "found: cgrp (dir G H) by dir_cyclic [cond cyclic H = True]; conditions []",
        C.search C.lookup ctxt "cgrp (dir G H)")];
    (*CHANGED: the sentences name the solver of the closing*)
    val _ = S.expect
     [("the trace: a fact",
        "a condition was closed by concept_fact lookup:\n  condition: cyclic H",
        C.trace C.lookup ctxt "cgrp (dir G H)"),
      ("the trace: the simplifier and a fact",
        "a condition was closed by rewriting and lookup:\n" ^
          "  condition: {a} \<subseteq> carrier\<^bsub>G\<^esub>",
        C.trace C.full ctxt "grp (sub G {a})")];
  \<close>
  show ?thesis ..
qed


section \<open>A condition with a premise of its own, where the goal is written otherwise than its form\<close>

text \<open>The premise of subg_at is no concept premise: the whole of it is one condition, and the
  set B stands in its premise.  The goal has okcore G there, which the selector Simpset rewrites
  once cgrp (center G) is proved.  The goal as it is written and the goal of its form each
  leave the condition; read for the user they are one proposition, since the selector Simpset
  rewrites the premise of a condition too, and the user sees one condition, not two joined by
  "or".\<close>

axiomatization subg :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" and big :: "'a grp \<Rightarrow> 'a set"
  where subg_at: "(\<And>x. x \<in> B \<Longrightarrow> x \<in> big G) \<Longrightarrow> grp G \<Longrightarrow> cgrp (subg G B)"

declare subg_at [concept_intro]

lemma
  fixes G :: "'a grp"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun conditions closing =
      (case
        Concept_Search.search {max_distance = NONE, closing = closing} ctxt
          (S.goal ctxt "cgrp (subg G (okcore G))")
       of
        C.I.Found {value, ...} =>
          commas (map (S.show ctxt) (#conditions (Concept_Search.tidy ctxt value))) ^ "; proved: " ^
            S.show ctxt (Thm.prop_of (Concept_Search.prove ctxt value))
      | C.I.Failed _ => "nothing found");
    val one =
      "\<And>x. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> x \<in> big G; proved: " ^
        "(\<And>x. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> x \<in> big G) \<Longrightarrow> cgrp (subg G (okcore G))";
    val _ = S.expect
     [("no closing", one, conditions C.none),
      ("lookup", one, conditions C.lookup),
      ("rewriting and lookup", one, conditions C.full)];
  \<close>
  show ?thesis ..
qed


text \<open>The other side of reading a condition in the form of the selector Simpset: a premise in
  force is as its author wrote it.  One that states the condition in the words of the rule
  closes it, although the condition as it is shown has another term in its premise.  The first
  condition, dz, stays open, so the second is not tried where the rule is applied, only where
  the conditions are read.\<close>

axiomatization rq :: "'a grp \<Rightarrow> 'a grp"
  where rq_at: "dz \<Longrightarrow> (\<And>x. x \<in> okcore G \<Longrightarrow> x \<in> big G) \<Longrightarrow> grp G \<Longrightarrow> cgrp (rq G)"

declare rq_at [concept_intro]

lemma
  fixes G :: "'a grp"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val as_written = C.assuming ctxt ["\<And>x. x \<in> okcore G \<Longrightarrow> x \<in> big G"];
    val as_shown = C.assuming ctxt ["\<And>x. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> x \<in> big G"];
    fun left ctxt' closing =
      (case
        Concept_Search.search {max_distance = NONE, closing = closing} ctxt'
          (S.goal ctxt' "cgrp (rq G)")
       of
        C.I.Found {value, ...} =>
          commas (map (S.show ctxt') (#conditions (Concept_Search.tidy ctxt' value)))
      | C.I.Failed _ => "nothing found");
    val _ = S.expect
     [("the premise in the words of the rule, lookup", "dz", left as_written C.lookup),
      ("the same, rewriting and lookup", "dz", left as_written C.full),
      ("the premise in the form of the selector Simpset", "dz", left as_shown C.lookup),
      ("no premise: the condition is shown in that form",
        "dz, \<And>x. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> x \<in> big G", left ctxt C.lookup)];
  \<close>
  show ?thesis ..
qed


section \<open>Conditions under the wrapper of a premise\<close>

text \<open>Two solutions of a goal may say the same and differ in what the search cannot see as the
  same without more: the free variables that it gave the parameters of two premises, the
  names of the binders in two rules, and, on a goal written otherwise than its form, the term
  in a hypothesis of the wrapper (wsub G (okcore G): x \<in> okcore G on the way as it is
  written, x \<in> mon.carrier (grp.mon G) through the form).  The user is given one condition:
  a hypothesis of a wrapper above an open condition is shown as the selector Simpset makes
  it, and wrappers are the same up to the names of their parameters (4.11 of the search
  plan).\<close>

axiomatization wsmall :: "'a grp \<Rightarrow> 'a set"
    and wsub :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" and wpt :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wsubk :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" and wptk :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wtw :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" and wpt6 :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wn :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" and wna :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wnb :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a grp" and wR :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and wjw :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" and wje :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wsc :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" and wq :: "'a grp \<Rightarrow> 'a grp"
    and wr :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp" and wfoo :: "'a \<Rightarrow> bool"
    and wsj :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" and wpj :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wP :: "'a \<Rightarrow> bool"
    and wjw2 :: "'a grp \<Rightarrow> 'a grp" and wje2 :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wkw :: "'a grp \<Rightarrow> 'a grp" and wke :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wno :: "'a grp \<Rightarrow> 'a grp" and wnp :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wnq :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wsb :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" and wpb :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wzc :: "'a grp \<Rightarrow> bool" and wyc :: "'a grp \<Rightarrow> bool"
    and wzg :: "'a grp \<Rightarrow> 'a grp" and wyg :: "'a grp \<Rightarrow> 'a grp"
    and wy1 :: "'a grp \<Rightarrow> 'a grp" and wy2 :: "'a grp \<Rightarrow> 'a grp" and wy3 :: "'a grp \<Rightarrow> 'a grp"
    and wy4 :: "'a grp \<Rightarrow> 'a grp" and wy5 :: "'a grp \<Rightarrow> 'a grp"
    and wmark :: "'a \<Rightarrow> bool" and wct :: "'a grp \<Rightarrow> 'a grp" and wcp :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wdt :: "'a grp \<Rightarrow> 'a grp" and wdp :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wft :: "'a grp \<Rightarrow> 'a grp" and wfa :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and wfb :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a grp" and wfc :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a grp"
  where wsub_at: "(\<And>x. x \<in> B \<Longrightarrow> cgrp (wpt G B x)) \<Longrightarrow> grp G \<Longrightarrow> cgrp (wsub G B)"
    and wpt_at: "x \<in> big G \<Longrightarrow> grp G \<Longrightarrow> cgrp (wpt G B x)"
    and wsubk_at: "(\<And>x. x \<in> big G \<Longrightarrow> cgrp (wptk G B x)) \<Longrightarrow> grp G \<Longrightarrow> cgrp (wsubk G B)"
    and wptk_at: "x \<in> wsmall G \<Longrightarrow> grp G \<Longrightarrow> cgrp (wptk G B x)"
    and wtw_x: "(\<And>x. x \<in> H \<Longrightarrow> cgrp (wpt6 G x)) \<Longrightarrow> cgrp (wtw G H)"
    and wtw_y: "(\<And>y. y \<in> H \<Longrightarrow> cgrp (wpt6 G y)) \<Longrightarrow> cgrp (wtw G H)"
    and wpt6_at: "x \<in> big G \<Longrightarrow> cgrp (wpt6 G x)"
    and wn_at: "(\<And>x. x \<in> B \<Longrightarrow> cgrp (wna G B x)) \<Longrightarrow> cgrp (wn G B)"
    and wna_at: "(\<And>y. y \<in> B \<Longrightarrow> cgrp (wnb G x y)) \<Longrightarrow> cgrp (wna G B x)"
    and wnb_at: "wR x y \<Longrightarrow> cgrp (wnb G x y)"
    and wjw_at: "(\<And>i. i \<in> B \<Longrightarrow> cgrp (wje G i)) \<Longrightarrow> cgrp (wjw G B)"
    and wje_p: "i \<in> big G \<Longrightarrow> cgrp (wje G i)"
    and wje_q: "i \<in> wsmall G \<Longrightarrow> cgrp (wje G i)"
    and wsc_at: "(\<And>y. y \<in> B \<Longrightarrow> cgrp (wq G)) \<Longrightarrow> cgrp (wq G) \<Longrightarrow> cgrp (wsc G B)"
    and wq_at: "(\<And>z. z \<in> wsmall G \<Longrightarrow> cgrp (wr G z)) \<Longrightarrow> cgrp (wq G)"
    and wr_at: "wfoo z \<Longrightarrow> cgrp (wr G z)"
    and wsj_at: "(\<And>x. x \<in> B \<Longrightarrow> cgrp (wpj G B x)) \<Longrightarrow> cgrp (wsj G B)"
    and wpj_a: "wP x \<Longrightarrow> cgrp (wpj G B x)"
    and wpj_b: "\<not> wP x \<Longrightarrow> cgrp (wpj G B x)"
    and wjw2_at: "(\<And>i. i \<in> okcore G \<Longrightarrow> cgrp (wje2 G i)) \<Longrightarrow> cgrp (wjw2 G)"
    and wje2_p: "i \<in> big G \<Longrightarrow> cgrp (wje2 G i)"
    and wje2_q: "i \<in> wsmall G \<Longrightarrow> cgrp (wje2 G i)"
    and wkw_at: "(\<And>i. i \<in> okcore G \<Longrightarrow> cgrp (wke G i)) \<Longrightarrow> cgrp (wkw G)"
    and wke_p: "i \<in> big G \<Longrightarrow> cgrp (wke G i)"
    and wno_at: "(\<And>x. x \<in> okcore G \<Longrightarrow> cgrp (wnp G x)) \<Longrightarrow> cgrp (wno G)"
    and wnp_at: "(\<And>y. y \<in> okcore G \<Longrightarrow> cgrp (wnq G x y)) \<Longrightarrow> cgrp (wnp G x)"
    and wnq_a: "wR x y \<Longrightarrow> cgrp (wnq G x y)"
    and wnq_b: "wfoo y \<Longrightarrow> cgrp (wnq G x y)"
    and wsb_at: "(\<And>x. x \<in> B \<Longrightarrow> cgrp (wpb G B x)) \<Longrightarrow> grp G \<Longrightarrow> cgrp (wsb G B)"
    and wpb_at: "x \<in> big G \<Longrightarrow> grp G \<Longrightarrow> cgrp (wpb G B x)"
    and wsb_z: "cgrp (wzg G) \<Longrightarrow> cgrp (wsb G B)"
    and wzg_at: "wzc G \<Longrightarrow> cgrp (wzg G)"
    and wsb_y: "cgrp (wyg G) \<Longrightarrow> cgrp (wsb G B)"
    and wyg_s: "cgrp (wy1 G) \<Longrightarrow> cgrp (wyg G)"
    and wy1_s: "cgrp (wy2 G) \<Longrightarrow> cgrp (wy1 G)"
    and wy2_s: "cgrp (wy3 G) \<Longrightarrow> cgrp (wy2 G)"
    and wy3_s: "cgrp (wy4 G) \<Longrightarrow> cgrp (wy3 G)"
    and wy4_s: "cgrp (wy5 G) \<Longrightarrow> cgrp (wy4 G)"
    and wy5_at: "wyc G \<Longrightarrow> cgrp (wy5 G)"
    and wct_at: "(\<And>x. wmark x \<Longrightarrow> cgrp (wcp G x)) \<Longrightarrow> cgrp (wct G)"
    and wcp_at: "x \<in> big G \<Longrightarrow> cgrp (wcp G x)"
    and wdt_at: "(\<And>x. wmark x \<Longrightarrow> cgrp (wdp G x)) \<Longrightarrow> cgrp (wdt G)"
    and wdp_at: "wmark x \<Longrightarrow> cgrp (wdp G x)"
    and wft_at: "(\<And>y. cgrp (wfa G y)) \<Longrightarrow> cgrp (wft G)"
    and wfa_at: "(\<And>x. cgrp (wfb G y x)) \<Longrightarrow> cgrp (wfa G y)"
    and wfb_at: "(\<And>z. cgrp (wfc G y z)) \<Longrightarrow> cgrp (wfb G y x)"
    and wfc_at: "wP y \<Longrightarrow> cgrp (wfc G y z)"

declare wsub_at [concept_intro] and wpt_at [concept_intro] and wsubk_at [concept_intro]
  and wptk_at [concept_intro] and wtw_x [concept_intro] and wtw_y [concept_intro]
  and wpt6_at [concept_intro] and wn_at [concept_intro] and wna_at [concept_intro]
  and wnb_at [concept_intro] and wjw_at [concept_intro] and wje_p [concept_intro]
  and wje_q [concept_intro] and wsc_at [concept_intro] and wq_at [concept_intro]
  and wr_at [concept_intro] and wsj_at [concept_intro] and wpj_a [concept_intro]
  and wpj_b [concept_intro] and wjw2_at [concept_intro] and wje2_p [concept_intro]
  and wkw_at [concept_intro] and wke_p [concept_intro] and wno_at [concept_intro]
  and wnp_at [concept_intro] and wnq_a [concept_intro] and wnq_b [concept_intro]
  and wje2_q [concept_intro] and wsb_at [concept_intro] and wpb_at [concept_intro]
  and wsb_z [concept_intro] and wsb_y [concept_intro] and wzg_at [concept_intro]
  and wyg_s [concept_intro!] and wy1_s [concept_intro!] and wy2_s [concept_intro!]
  and wy3_s [concept_intro!] and wy4_s [concept_intro!] and wy5_at [concept_intro]
  and wct_at [concept_intro]
  and wcp_at [concept_intro] and wdt_at [concept_intro] and wdp_at [concept_intro]
  and wft_at [concept_intro] and wfa_at [concept_intro] and wfb_at [concept_intro]
  and wfc_at [concept_intro]

text \<open>A procedure of the selector Simpset on wmark _, which changes nothing and counts its
  calls: wmark stands only in the hypothesis of the wrappers of wct and wdt, so the count is
  that of the runs of the selector Simpset on that hypothesis.\<close>

ML \<open>val wmark_runs = Unsynchronized.ref 0\<close>

simproc_setup passive wmark_count ("wmark x") =
  \<open>K (fn _ => fn _ => (Unsynchronized.inc wmark_runs; NONE))\<close>

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_proc \<^simproc>\<open>wmark_count\<close>))\<close>

lemma
  fixes G :: "'a grp" and H :: "'a set" and c :: 'a
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun runs closing s =
      (wmark_runs := 0;
       ignore
        (Concept_Search.search {max_distance = NONE, closing = closing} ctxt (S.goal ctxt s));
       string_of_int (! wmark_runs));
    fun bounded n =
      C.left C.none (Config.put Concept_Search.max_solution_number n ctxt) "cgrp (wsb G (okcore G))";
    (*the solutions of wsb G (okcore G) in the order in which they are found: by the condition
      under the wrapper, on the two ways; by wzc G; by wyc G, after more rules.  The premise
      grp G of wsb_at is discharged at the match, so its step, with one goal like that of
      wsb_z, comes first as the older one*)
    val under = "(\<forall>x. x \<in> mon.carrier (grp.mon G) \<longrightarrow> x \<in> big G)";
    fun result conditions =
      "[" ^ conditions ^ "]; proved: " ^ conditions ^ " \<Longrightarrow> cgrp (wsb G (okcore G))";
    val three = result (under ^ " \<or> wzc G \<or> wyc G");
    val two = result (under ^ " \<or> wzc G");
    val _ = S.expect
     [("the two ways of a goal written otherwise than its form", 
        "[\<And>x. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> x \<in> big G]; " ^
          "proved: (\<And>x. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> x \<in> " ^
          "big G) \<Longrightarrow> cgrp (wsub G (okcore G))",
        C.left C.none ctxt "cgrp (wsub G (okcore G))"),
      ("the same with a closing", 
        "[\<And>x. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> x \<in> big G]; proved: (\<And>x. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> x \<in> big G) \<Longrightarrow> cgrp (wsub G (okcore G))", C.left C.lookup ctxt "cgrp (wsub G (okcore G))"),
      ("the free variables alone differ", 
        "[\<And>x. x \<in> big G \<Longrightarrow> x \<in> wsmall G]; proved: (\<And>x. x \<in> big G \<Longrightarrow> x \<in> wsmall G) \<Longrightarrow> cgrp (wsubk G (okcore G))", C.left C.none ctxt "cgrp (wsubk G (okcore G))"),
      ("two rules that name their binders differently", 
        "[\<And>x. x \<in> H \<Longrightarrow> x \<in> big G]; proved: (\<And>x. x \<in> H \<Longrightarrow> x \<in> big G) \<Longrightarrow> cgrp (wtw G H)", C.left C.none ctxt "cgrp (wtw G H)"),
      ("a wrapper under a wrapper of the same shape", 
        "[\<And>x. x \<in> H \<Longrightarrow> (\<And>y. y \<in> H \<Longrightarrow> wR x y)]; proved: (\<And>x. x \<in> H \<Longrightarrow> (\<And>y. y \<in> H \<Longrightarrow> wR x y)) \<Longrightarrow> cgrp (wn G H)", C.left C.none ctxt "cgrp (wn G H)"),
      ("the same on the two ways", 
        "[\<And>x. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> (\<And>y. y \<in> mon.carrier (grp.mon G) \<Longrightarrow> wR x y)]; proved: (\<And>x. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> (\<And>y. y \<in> mon.carrier (grp.mon G) \<Longrightarrow> wR x y)) \<Longrightarrow> cgrp (wn G (okcore G))", C.left C.none ctxt "cgrp (wn G (okcore G))"),
      (*three wrappers of one shape, one in the other; the condition speaks of the parameter
        of the outermost*)
      ("a condition on the parameter of the outermost of three wrappers of one shape",
        "[\<And>y x z. wP y]; proved: (\<And>y x z. wP y) \<Longrightarrow> cgrp (wft G)",
        C.left C.none ctxt "cgrp (wft G)"),
      ("alternatives under the wrapper", 
        "[\<And>i. i \<in> mon.carrier (grp.mon G) \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G]; proved: (\<And>i. i \<in> mon.carrier (grp.mon G) \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G) \<Longrightarrow> cgrp (wjw G (okcore G))", C.left C.none ctxt "cgrp (wjw G (okcore G))"),
      ("an entry that a premise under a copy of a hypothesis in force shares", 
        "[\<And>z. z \<in> wsmall G \<Longrightarrow> wfoo z]; proved: (\<And>z. z " ^
          "\<in> wsmall G \<Longrightarrow> wfoo z) \<Longrightarrow> cgrp (wsc G H)",
        C.left C.none (C.assuming ctxt ["c \<in> H"]) "cgrp (wsc G H)"),
      ("alternatives that the closing of the call closes together", 
        "[]; proved: cgrp (wsj G (okcore G))",
        C.left C.full ctxt "cgrp (wsj G (okcore G))"),
      (*the count of solutions reads the conditions as the user is given them: the two ways
        are one solution, so three solutions are within a bound of 3*)
      ("the bound on the solutions, 4", three, bounded 4),
      ("the bound on the solutions, 3", three, bounded 3),
      ("the bound on the solutions, 2", two, bounded 2),
      (*A premise in force is as its author wrote it, and the hypothesis of a wrapper has two
        writings where the selector Simpset changes it: i \<in> okcore G in the rule, and
        i \<in> mon.carrier (grp.mon G) as it is shown.  A condition under the wrapper is closed
        by a premise in either writing (the owner, 2026-12-04).  At the end of the search the
        condition as shown is run under the premises in force as written, and where that leaves
        it open, under the premises in their forms; that theorem is brought back under the
        premises as written.  wjw2: two solutions under the wrapper, their conditions joined.
        wkw: one solution: its condition was tried with the hypothesis as the rule writes it
        where it was read*)
      ("two solutions under a wrapper, the premise in the words of the rule",
        "[]; proved: cgrp (wjw2 G)",
        C.left C.lookup (C.assuming ctxt ["\<And>i. i \<in> okcore G \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G"])
          "cgrp (wjw2 G)"),
      ("two solutions under a wrapper, the premise as the hypothesis is shown",
        "[]; proved: cgrp (wjw2 G)",
        C.left C.lookup (C.assuming ctxt
          ["\<And>i. i \<in> mon.carrier (grp.mon G) \<Longrightarrow> i \<in> big G \<or> i \<in> wsmall G"])
          "cgrp (wjw2 G)"),
      ("one solution under a wrapper, the premise in the words of the rule",
        "[]; proved: cgrp (wkw G)",
        C.left C.lookup (C.assuming ctxt ["\<And>i. i \<in> okcore G \<Longrightarrow> i \<in> big G"])
          "cgrp (wkw G)"),
      ("one solution under a wrapper, the premise as the hypothesis is shown",
        "[]; proved: cgrp (wkw G)",
        C.left C.lookup
          (C.assuming ctxt ["\<And>i. i \<in> mon.carrier (grp.mon G) \<Longrightarrow> i \<in> big G"]) "cgrp (wkw G)"),
      (*two wrappers, one in the other, each with a hypothesis that the selector Simpset
        changes, and two solutions below them (the alternatives stand in the order of their
        rules, wnq_b before wnq_a)*)
      ("two solutions under two wrappers, the premise in the words of the rules",
        "[]; proved: cgrp (wno G)",
        C.left C.lookup (C.assuming ctxt
          ["\<And>x y. x \<in> okcore G \<Longrightarrow> y \<in> okcore G \<Longrightarrow> wfoo y \<or> wR x y"])
          "cgrp (wno G)"),
      ("two solutions under two wrappers, the premise as the hypotheses are shown",
        "[]; proved: cgrp (wno G)",
        C.left C.lookup (C.assuming ctxt
          ["\<And>x y. x \<in> mon.carrier (grp.mon G) \<Longrightarrow> y \<in> mon.carrier (grp.mon G) \<Longrightarrow> " ^
            "wfoo y \<or> wR x y"])
          "cgrp (wno G)"),
      (*no premise in force: the condition is shown with the hypothesis as the selector Simpset
        makes it, as before*)
      ("one solution under a wrapper, no premise",
        "[\<And>i. i \<in> mon.carrier (grp.mon G) \<Longrightarrow> i \<in> big G]; proved: " ^
          "(\<And>i. i \<in> mon.carrier (grp.mon G) \<Longrightarrow> i \<in> big G) \<Longrightarrow> cgrp (wkw G)",
        C.left C.lookup ctxt "cgrp (wkw G)"),
      ("an open condition under a wrapper: its hypothesis is read once", 
        "1",
        runs C.none "cgrp (wct G)"),
      ("nothing open under the wrapper: its hypothesis is not read", 
        "0",
        runs C.lookup "cgrp (wdt G)")];
  \<close>
  show ?thesis ..
qed


section \<open>A condition that is literally a hypothesis in force, at any depth of its premises\<close>

text \<open>The solver that looks up facts takes a premise as a rule twice on a path at most.  A
  condition that is a hypothesis in force word for word is closed all the same where the
  premise of a premise of it has a premise of its own, and so is a condition that follows from
  hypotheses in force by their premises as they stand: nothing is instantiated and nothing is
  searched for.  Not where a premise is only similar.\<close>

axiomatization wl3 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a grp" and wl4 :: "'a grp \<Rightarrow> 'a grp"
  where wl3_at: "(((a \<in> H \<Longrightarrow> dr 1) \<Longrightarrow> dr 2) \<Longrightarrow> dr 3) \<Longrightarrow> grp (wl3 G H a)"
    and wl4_at: "dr 4 \<Longrightarrow> grp (wl4 G)"

declare wl3_at [concept_intro] and wl4_at [concept_intro]

lemma
  fixes G :: "'a grp" and H :: "'a set" and a :: 'a
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("a condition that is a premise in force, three premises deep",
        "found: grp (wl3 G H a) by wl3_at [cond ((a \<in> H \<Longrightarrow> dr 1) \<Longrightarrow> dr 2) \<Longrightarrow> dr 3 = True]; " ^
          "conditions []",
        C.search C.lookup (C.assuming ctxt ["((a \<in> H \<Longrightarrow> dr 1) \<Longrightarrow> dr 2) \<Longrightarrow> dr 3"])
          "grp (wl3 G H a)"),
      ("a condition by two premises in force, the premise of the one being the other",
        "found: grp (wl4 G) by wl4_at [cond dr 4 = True]; conditions []",
        C.search C.lookup
          (C.assuming ctxt ["((dr 1 \<Longrightarrow> dr 2) \<Longrightarrow> dr 3) \<Longrightarrow> dr 4", "(dr 1 \<Longrightarrow> dr 2) \<Longrightarrow> dr 3"])
          "grp (wl4 G)"),
      ("not where the premise in force is another one",
        "found: grp (wl4 G) by wl4_at [cond dr 4]; conditions [dr 4]",
        C.search C.lookup
          (C.assuming ctxt ["((dr 1 \<Longrightarrow> dr 2) \<Longrightarrow> dr 3) \<Longrightarrow> dr 4", "(dr 1 \<Longrightarrow> dr 5) \<Longrightarrow> dr 3"])
          "grp (wl4 G)")];
  \<close>
  show ?thesis ..
qed


section \<open>A condition pruned by meta_true_conv\<close>

text \<open>A condition and a hypothesis of a wrapper are given to the user as the selector Simpset
  makes them, pruned by Concept_Type.meta_true_conv: a premise True is dropped, an implication
  whose conclusion is True or with a premise False is True, a \<And> whose variable does not
  occur is dropped; also where the selector Simpset changes nothing (zpf, zpg, zpi).  The carrier of zu
  is UNIV, so x \<in> mon.carrier (grp.mon zu) becomes True through UNIV_I.  A condition that becomes
  True holds: no closing runs on it, it is not in the result, and the theorem has no premise for
  it.  True \<Longrightarrow> P is given as P.  A hypothesis that becomes True stays in its wrapper.\<close>

axiomatization zu :: "'a grp" and zpa :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and zpb :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp" and zpc :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and zpd :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp" and zpe :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp"
    and zpf :: "'a grp \<Rightarrow> 'a grp" and zpg :: "'a grp \<Rightarrow> bool \<Rightarrow> 'a grp"
    and zph :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a grp" and zpi :: "'a grp \<Rightarrow> bool \<Rightarrow> 'a grp"
  where zu_carrier: "mon.carrier (grp.mon zu) = UNIV"
    and zpa_at: "(\<And>x. x \<in> H \<Longrightarrow> x \<in> mon.carrier (grp.mon zu)) \<Longrightarrow> grp (zpa G H)"
    and zpb_at: "(a \<in> mon.carrier (grp.mon zu) \<Longrightarrow> dr 5) \<Longrightarrow> grp (zpb G a)"
    and zpc_at:
      "(\<And>x. (x \<in> H \<Longrightarrow> x \<in> mon.carrier (grp.mon zu)) \<Longrightarrow> cgrp (zpd G x)) \<Longrightarrow> cgrp (zpc G H)"
    and zpd_at: "wP x \<Longrightarrow> cgrp (zpd G x)"
    and zpe_at: "(a \<notin> mon.carrier (grp.mon zu) \<Longrightarrow> dr 7) \<Longrightarrow> grp (zpe G a)"
    and zpf_at: "(\<And>y :: 'a. dr 6) \<Longrightarrow> grp (zpf (G :: 'a grp))"
    and zpg_at: "(b \<Longrightarrow> dr 8) \<Longrightarrow> (dr 9 \<Longrightarrow> b) \<Longrightarrow> grp (zpg G b)"
    and zph_at: "(a \<notin> mon.carrier (grp.mon zu) \<Longrightarrow> dr 8 \<Longrightarrow> dr 7) \<Longrightarrow> grp (zph G a)"
    and zpi_at: "(b \<Longrightarrow> dr 8 \<Longrightarrow> dr 7) \<Longrightarrow> grp (zpi G b)"

declare zpa_at [concept_intro] and zpb_at [concept_intro] and zpc_at [concept_intro]
  and zpd_at [concept_intro] and zpe_at [concept_intro] and zpf_at [concept_intro]
  and zpg_at [concept_intro] and zph_at [concept_intro] and zpi_at [concept_intro]

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simp @{thm zu_carrier}))\<close>

lemma
  fixes G :: "'a grp" and H :: "'a set" and a :: 'a
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    (*\<And>x. x \<in> H \<Longrightarrow> x \<in> mon.carrier (grp.mon zu) becomes \<And>x. x \<in> H \<Longrightarrow> True, which is True*)
    val holds =
      "found: grp (zpa G H) by zpa_at [cond \<And>x. x \<in> H \<Longrightarrow> x \<in> mon.carrier (grp.mon zu) = " ^
        "True]; conditions []";
    val no_premise = "[]; proved: grp (zpa G H)";
    (*a \<in> mon.carrier (grp.mon zu) \<Longrightarrow> dr 5 becomes True \<Longrightarrow> dr 5, which is dr 5*)
    val as_conclusion =
      "found: grp (zpb G a) by zpb_at [cond a \<in> mon.carrier (grp.mon zu) \<Longrightarrow> dr 5 = dr 5]; " ^
        "conditions [dr 5]";
    (*the hypothesis x \<in> H \<Longrightarrow> x \<in> mon.carrier (grp.mon zu) of the wrapper becomes True*)
    val in_wrapper =
      "[\<And>x. True \<Longrightarrow> wP x]; proved: (\<And>x. True \<Longrightarrow> wP x) \<Longrightarrow> cgrp (zpc G H)";
    val _ = S.expect
     [("none: a condition that becomes True holds", holds, C.search C.none ctxt "grp (zpa G H)"),
      ("none: no premise for a condition that becomes True", no_premise,
        C.left C.none ctxt "grp (zpa G H)"),
      (*lookup only closes \<And>x. x \<in> H \<Longrightarrow> True by TrueI as well; what is new is that no closing
        runs*)
      ("lookup only: no closing runs on a condition that becomes True", "",
        C.trace C.lookup ctxt "grp (zpa G H)"),
      (*the same with the simplifier, which closes \<And>x. x \<in> H \<Longrightarrow> True where it is not pruned*)
      ("the simplifier: a condition that becomes True", holds,
        C.search C.simp ctxt "grp (zpa G H)"),
      ("the simplifier: no premise for a condition that becomes True", no_premise,
        C.left C.simp ctxt "grp (zpa G H)"),
      ("none: True \<Longrightarrow> P is given as P", as_conclusion, C.search C.none ctxt "grp (zpb G a)"),
      ("lookup only: True \<Longrightarrow> P is given as P", as_conclusion,
        C.search C.lookup ctxt "grp (zpb G a)"),
      ("none: the premise P for True \<Longrightarrow> P", "[dr 5]; proved: dr 5 \<Longrightarrow> grp (zpb G a)",
        C.left C.none ctxt "grp (zpb G a)"),
      (*a \<notin> mon.carrier (grp.mon zu) becomes False*)
      ("none: a condition with a premise that becomes False holds", "[]; proved: grp (zpe G a)",
        C.left C.none ctxt "grp (zpe G a)"),
      ("none: so where the premise False is not the last", "[]; proved: grp (zph G a)",
        C.left C.none ctxt "grp (zph G a)"),
      (*\<And>y. dr 6, which the selector Simpset leaves as it is, is dr 6*)
      ("none: a \<And> whose variable does not occur is dropped",
        "found: grp (zpf G) by zpf_at [cond \<And>y. dr 6 = dr 6]; conditions [dr 6]",
        C.search C.none ctxt "grp (zpf G)"),
      (*True and False come from the goal, where the selector Simpset changes nothing*)
      ("none: True as a premise and as a conclusion",
        "found: grp (zpg G True) by zpg_at [cond True \<Longrightarrow> dr 8 = dr 8, " ^
          "cond dr 9 \<Longrightarrow> True = True]; conditions [dr 8]",
        C.search C.none ctxt "grp (zpg G True)"),
      ("none: False as a premise and as a conclusion",
        "found: grp (zpg G False) by zpg_at [cond False \<Longrightarrow> dr 8 = True, " ^
          "cond dr 9 \<Longrightarrow> False]; conditions [dr 9 \<Longrightarrow> False]",
        C.search C.none ctxt "grp (zpg G False)"),
      ("none: False as a premise that is not the last",
        "found: grp (zpi G False) by zpi_at [cond \<lbrakk>False; dr 8\<rbrakk> \<Longrightarrow> dr 7 = True]; " ^
          "conditions []",
        C.search C.none ctxt "grp (zpi G False)"),
      ("none: a hypothesis that becomes True stays in its wrapper", in_wrapper,
        C.left C.none ctxt "cgrp (zpc G H)"),
      ("lookup only: a hypothesis that becomes True stays in its wrapper", in_wrapper,
        C.left C.lookup ctxt "cgrp (zpc G H)")];
  \<close>
  show ?thesis ..
qed

end
