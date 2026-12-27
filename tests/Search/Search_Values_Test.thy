theory Search_Values_Test
  imports Closing_Test
begin

text \<open>Values for the variables that a rule leaves (section 10 of CONCEPT_FACT_CACHE_PLAN.md): a
  variable of the premises of a rule that the goal does not have gets its value from the solver
  of the conditions of the call, as the simplifier solves the conditions of a conditional rule.
  The conditions of a set of linked variables are the subgoals of one proof state, solved with
  those variables not fixed; a concept premise at a value is a goal that must be solved without
  conditions.

  The facts in hand of a case are stated in a context of its own, made from that of the proof
  as the assumptions of a statement are, so that they come in through the hook: a concept fact
  among them enters the intro table, every other one the lookup table.  The lookup table gives
  the latest fact first.

  Everything is written to search_values_test.out in this directory, each line at once; an
  error is written instead of failing the theory, and the checks at the end then fail.\<close>

axiomatization isom :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
    and fq :: "'a grp \<Rightarrow> 'a grp"
    and sb :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
    and sq :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
    and pv :: "'a grp \<Rightarrow> bool"
    and lev :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
    and kp :: "'a grp \<Rightarrow> 'a grp"
    and kl :: "'a grp \<Rightarrow> 'a grp"
    and kc :: "'a grp \<Rightarrow> 'a grp"
    and kt :: "'a grp \<Rightarrow> 'a grp"
    and kj :: "'a grp \<Rightarrow> 'a grp"
    and ko :: "'a grp \<Rightarrow> 'a grp"
    and kv :: "'a grp \<Rightarrow> 'a grp"
    and kw :: "'a grp \<Rightarrow> 'a grp"
    and k2 :: "'a grp \<Rightarrow> 'a grp"
    and kb :: "'a grp \<Rightarrow> 'a grp"
    and kg :: "'a grp \<Rightarrow> 'a grp"
    and gcond :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
    and wc :: "'a grp \<Rightarrow> 'a grp"
    and wc2 :: "'a grp \<Rightarrow> 'a grp"
    and kq :: "'a grp \<Rightarrow> 'a grp"
    and kx :: "'a grp \<Rightarrow> 'a grp"
    and kf :: "'a grp \<Rightarrow> 'a grp"
    and ks :: "'a grp \<Rightarrow> 'a grp"
    and ks2 :: "'a grp \<Rightarrow> 'a grp"
    and kb2 :: "'a grp \<Rightarrow> 'a grp"
    and kz :: "'a grp \<Rightarrow> 'a grp"
    and k3 :: "'a grp \<Rightarrow> 'a grp"
    and k4 :: "'a grp \<Rightarrow> 'a grp"
    and kv2 :: "'a grp \<Rightarrow> 'a grp"
    and kc2 :: "'a grp \<Rightarrow> 'a grp"
    and kb3 :: "'a grp \<Rightarrow> 'a grp"
    and kc3 :: "'a grp \<Rightarrow> 'a grp"
    and kd3 :: "'a grp \<Rightarrow> 'a grp"
    and kv3 :: "'a grp \<Rightarrow> 'a grp"
    and fw :: "nat \<Rightarrow> 'a grp"
    and bad :: "nat \<Rightarrow> 'a grp"
    and lq :: "'a grp \<Rightarrow> bool"
    and gpr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
    and ku :: "'a grp \<Rightarrow> 'a grp"
    and sf :: "'a grp \<Rightarrow> (nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp \<Rightarrow> bool"
    and gf :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
    and kfv :: "'a grp \<Rightarrow> 'a grp"
  where iso_cg: "cgrp K \<Longrightarrow> isom K (fq G) \<Longrightarrow> cgrp (fq G)"
    and sb_p: "sb h g \<Longrightarrow> pv g \<Longrightarrow> grp (kp h)"
    and sb_le: "sb h g \<Longrightarrow> lev g g \<Longrightarrow> grp (kl h)"
    and lev_refl: "lev x x"
    and gpr_grp: "(\<And>i. i \<in> I \<Longrightarrow> grp (F i)) \<Longrightarrow> grp (gpr I F)"
    and sb_c: "sb h g \<Longrightarrow> cgrp g \<Longrightarrow> grp (kc h)"
    and fw_cg: "cgrp (fw n)"
    and fin_grp: "finite (UNIV :: 'b set) \<Longrightarrow> grp (kt G)"
    and conj_r: "isom K (fq G) \<and> pv K \<Longrightarrow> grp (kj G)"
    and only_c: "cgrp K \<Longrightarrow> grp (ko G)"
    and kv_r: "pv x \<Longrightarrow> grp (kv x)"
    and sbv: "sb x g \<Longrightarrow> grp (kw x)"
    and two: "sb h g \<Longrightarrow> sq h r \<Longrightarrow> grp (k2 h)"
    and sb_lq: "sb h g \<Longrightarrow> lq g \<Longrightarrow> cgrp g \<Longrightarrow> grp (kb h)"
    and lq_loop: "lq (bad n) = lq (bad (Suc n))"
    and sb_g: "sb h g \<Longrightarrow> gcond h g \<Longrightarrow> grp (kg h)"
    and gcond_r: "grp (kg h) \<Longrightarrow> gcond h g"
    and pc: "pv K \<Longrightarrow> cgrp (wc K)"
    and pc2: "cgrp (wc K) \<Longrightarrow> cgrp (wc2 K)"
    and both_r: "cgrp (wc H) \<Longrightarrow> isom K (fq H) \<Longrightarrow> cgrp K \<Longrightarrow> grp (kz H)"
    and chain_r: "sb h g \<Longrightarrow> sq g r \<Longrightarrow> grp (kq h)"
    and join_r: "sb h g \<Longrightarrow> sq h r \<Longrightarrow> sq r s \<Longrightarrow> lev g r \<Longrightarrow> grp (kx h)"
    and fin_set: "finite (A :: 'b set) \<Longrightarrow> grp (kf G)"
    and self_r: "sb h g \<Longrightarrow> grp g \<Longrightarrow> grp (ks h)"
    and self2: "sq h r \<Longrightarrow> sb h g \<Longrightarrow> grp g \<Longrightarrow> grp (ks2 h)"
    and sb_lq2: "sb h g \<Longrightarrow> lq g \<Longrightarrow> grp (kb2 h)"
    and two_lq: "sb h g \<Longrightarrow> sq h r \<Longrightarrow> lq r \<Longrightarrow> grp (k3 h)"
    and two_c: "sb h g \<Longrightarrow> cgrp g \<Longrightarrow> sq h r \<Longrightarrow> pv h \<Longrightarrow> grp (k4 h)"
    and va2: "sq h r \<Longrightarrow> grp (kb2 r) \<Longrightarrow> grp (kv2 h)"
    and vb2: "grp (kc2 h) \<Longrightarrow> grp (kv2 h)"
    and kc2_r: "grp (kb2 h) \<Longrightarrow> grp (kc2 h)"
    and pv_sb: "pv h \<Longrightarrow> sb h g \<Longrightarrow> grp (kb3 h)"
    and wa3: "pv h \<Longrightarrow> grp (kv3 h)"
    and vb3: "grp (kd3 h) \<Longrightarrow> grp (kv3 h)"
    and kd3_r: "grp (kc3 h) \<Longrightarrow> grp (kd3 h)"
    and kc3_r: "grp (kb3 h) \<Longrightarrow> grp (kc3 h)"
    and ku_eq: "grp (kw x) \<Longrightarrow> ku x = x"
    and sf_c: "sf h F r \<Longrightarrow> cgrp (gf F) \<Longrightarrow> grp (kfv h)"

declare iso_cg [concept_intro] and sb_p [concept_intro] and sb_le [concept_intro]
declare gpr_grp [concept_intro] and sb_c [concept_intro] and fw_cg [concept_intro]
declare fin_grp [concept_intro] and conj_r [concept_intro] and only_c [concept_intro]
declare kv_r [concept_intro] and sbv [concept_intro] and two [concept_intro]
declare sb_lq [concept_intro] and sb_g [concept_intro] and pc [concept_intro]
declare pc2 [concept_intro] and both_r [concept_intro]
declare chain_r [concept_intro] and join_r [concept_intro] and fin_set [concept_intro]
declare self_r [concept_intro] and self2 [concept_intro] and sb_lq2 [concept_intro]
declare two_lq [concept_intro] and two_c [concept_intro]
declare va2 [concept_intro] and vb2 [concept_intro] and kc2_r [concept_intro]
declare pv_sb [concept_intro] and wa3 [concept_intro]
declare vb3 [concept_intro] and kd3_r [concept_intro] and kc3_r [concept_intro]
declare sf_c [concept_intro]
declare ku_eq [simp]

text \<open>Rules with a variable P for a premise: a value may make a concept fact of the condition P,
  which stays a condition, closed by the run that gave the value, or of a hypothesis of a concept
  premise, which is then a condition.\<close>

axiomatization wtn :: "bool \<Rightarrow> bool" and wtk :: "bool \<Rightarrow> 'a grp \<Rightarrow> bool"
    and kn :: "'a grp \<Rightarrow> 'a grp"
    and kno :: "'a grp \<Rightarrow> 'a grp"
    and knm :: "'a grp \<Rightarrow> 'a grp"
    and knh :: "'a grp \<Rightarrow> 'a grp"
  where kn_r: "wtn P \<Longrightarrow> P \<Longrightarrow> grp (kn h)"
    and kno_r: "wtn P \<Longrightarrow> P \<Longrightarrow> pv h \<Longrightarrow> grp (kno h)"
    and kno_b: "lq h \<Longrightarrow> grp (kno h)"
    and knm_r: "wtk P g \<Longrightarrow> P \<Longrightarrow> cgrp g \<Longrightarrow> pv h \<Longrightarrow> grp (knm h)"
    and knh_r: "wtk P g \<Longrightarrow> (P \<Longrightarrow> cgrp g) \<Longrightarrow> pv h \<Longrightarrow> grp (knh h)"

declare kn_r [concept_intro] and kno_r [concept_intro] and kno_b [concept_intro]
declare knm_r [concept_intro] and knh_r [concept_intro]

text \<open>Rules on a function: a goal on hh written with \<open>\<lambda>i. hh i\<close> is the goal on hh; the search is
  that of its beta-eta normal form.\<close>

axiomatization ke :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
    and ky :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> (nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
  where ke_r: "sb (ke F) g \<Longrightarrow> grp g \<Longrightarrow> grp (ke F)"
    and ky_r: "grp (ky E F) \<Longrightarrow> grp (ky F E)"

declare ke_r [concept_intro] and ky_r [concept_intro]

text \<open>A procedure on lq (bad _) that rewrites by lq_loop, without end, and loses what that
  raises: where the steps of a run are bounded, the counter of the run reaches its bound and
  nothing says so.\<close>

ML \<open>
  fun swallowing_proc ctxt ct =
    (ignore (try (Simplifier.rewrite
        (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp @{thm lq_loop})) ct);
     NONE: thm option);
\<close>

simproc_setup passive lq_swallowing ("lq (bad n)") = \<open>K swallowing_proc\<close>

ML \<open>
structure V =
struct

structure I = Concept_Reasoner;


(** the output **)

val out_path =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "search_values_test.out");

val lines = Unsynchronized.ref ([]: string list);

(*the file is written again after every line: a later failure loses nothing*)
fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

val results = Unsynchronized.ref ([]: (string * string) list);

fun record label text =
  (out (label ^ ": " ^ text); Unsynchronized.change results (cons (label, text)));

(*a case that must not stop the theory: its error is written instead*)
fun guarded label f =
  \<^try>\<open>f () catch exn => record label ("ERROR " ^ Runtime.exn_message exn)\<close>;


(** the cases **)

(*ctxt with these facts in hand, stated as the assumptions of a statement are: they come in
  through the hook, and they are assumptions of the context*)
fun stating props ctxt =
  ctxt
  |> Proof_Context.set_stmt true
  |> Proof_Context.add_assms_cmd Assumption.assume_export
      [((Binding.empty, []), map (rpair []) props)]
  |> #2
  |> Proof_Context.restore_stmt ctxt;

val simp = Concept_Search.simplifier (SOME 400);
val lookup = Concept_Search.lookup_only;
val former = Former_Scheme.rewriting_and_lookup NONE (SOME 400);

val off = Config.put Concept_Search.instantiate_rule_variables false;

(*a search with the closing: its result, a derivation found proved, and the goals that the
  call has told*)
fun search closing ctxt s =
  let
    val (r, {goals, ...}) =
      Timeout.apply (Time.fromSeconds 60)
        (Concept_Search.search_with_counts {max_distance = NONE, closing = closing} ctxt)
        (S.goal ctxt s);
    val _ =
      (case r of
        I.Found {value, ...} => ignore (Concept_Search.prove ctxt value)
      | I.Failed _ => ());
  in (S.result ctxt r, goals) end;

fun case_of label closing ctxt s =
  guarded label (fn () => record label (#1 (search closing ctxt s)));

fun counted label closing ctxt s =
  guarded label (fn () =>
    let val (text, goals) = search closing ctxt s
    in record label (text ^ "; goals " ^ string_of_int goals) end);

(*the result with the keys that the search has made*)
fun keyed label closing ctxt s =
  guarded label (fn () =>
    let
      val (r, {keys, ...}) =
        Concept_Search.search_with_counts {max_distance = NONE, closing = closing} ctxt
          (S.goal ctxt s);
    in record label (S.result ctxt r ^ "; keys " ^ string_of_int keys) end);

fun by_method label ctxt s =
  guarded label (fn () =>
    record label ("the method leaves " ^ C.left_by_method ctxt s));

fun traced label closing ctxt s =
  guarded label (fn () => record label (C.trace closing ctxt s));

(*a text without the indexes of its schematic variables, which differ from run to run*)
fun without_indexes text =
  let
    fun name (c :: cs) = if Symbol.is_ascii_letter c then c :: name cs else index (c :: cs)
      | name [] = []
    and index (c :: cs) = if Symbol.is_ascii_digit c then index cs else plain (c :: cs)
      | index [] = []
    and plain ("?" :: cs) = "?" :: name cs
      | plain (c :: cs) = c :: plain cs
      | plain [] = [];
  in implode (plain (Symbol.explode text)) end;

(*the subgoals that the proof method concept_fact leaves on the goal s*)
fun method_leaves label ctxt s =
  guarded label (fn () =>
    record label
      (case
        Seq.pull
          (Concept_Fact.concept_fact_tac
            {instantiate = true, conditions = true, max_distance = NONE, warn_goal_limit = true}
            ctxt 1 (Goal.init (Thm.cterm_of ctxt (S.goal ctxt s))))
       of
        SOME (st, _) =>
          "the method leaves [" ^
            commas (map (without_indexes o S.show ctxt) (Thm.prems_of st)) ^ "]"
      | NONE => "the method fails"));

(*what simp makes of the goal s with the solver concept_fact, which Closing_Test switches off:
  it proves s, leaves a subgoal, or changes nothing, where the method simp fails*)
fun by_simp label ctxt s =
  guarded label (fn () =>
    let
      val st0 = Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt s));
      val ctxt' = Config.put Concept_Fact.solver_in_simp true ctxt;
    in
      record label
        (case Seq.pull (asm_full_simp_tac ctxt' 1 st0) of
          SOME (st, _) =>
            if Thm.no_prems st then "simp proves it"
            else if Thm.eq_thm_prop (st, st0) then "simp changes nothing"
            else "simp leaves " ^ S.show ctxt (Thm.term_of (Thm.cprem_of st 1))
        | NONE => "simp fails")
    end);

(*what a search traces of the runs on conditions that reached a bound*)
fun traced_bounds label closing ctxt s =
  guarded label (fn () =>
    record label
      (C.traced (fn () =>
        ignore (Concept_Search.search {max_distance = NONE, closing = closing}
          (Config.put Concept_Type.trace true ctxt) (S.goal ctxt s)))
      |> filter (String.isPrefix "the simplification of") |> map without_indexes
      |> space_implode " ;; "));

fun run_all ctxt =
  let
    val st = stating;
    val with_lev = Simplifier.add_simp @{thm lev_refl} ctxt;
    val looping = Simplifier.add_simp @{thm lq_loop} ctxt;
    val giving =
      ctxt |> Simplifier.add_simp @{thm gcond_r}
      |> Simplifier.add_proc \<^simproc>\<open>closing_condition\<close>;
    val in_hand = st ["isom H (fq G)", "cgrp H"] ctxt;
    (*K1 comes first, so the lookup table gives it last*)
    val five =
      st ["isom K1 (fq G)", "cgrp K1", "isom K2 (fq G)", "isom K3 (fq G)", "isom K4 (fq G)",
        "isom K5 (fq G)"] ctxt;
    (*K1 comes last, so the lookup table gives it first*)
    val five' =
      st ["isom K2 (fq G)", "isom K3 (fq G)", "isom K4 (fq G)", "isom K5 (fq G)", "isom K1 (fq G)",
        "cgrp K1"] ctxt;
    val low = Config.put Concept_Search.condition_solver_goal_limit 2;
    val swallowing = Simplifier.add_proc \<^simproc>\<open>lq_swallowing\<close> ctxt;
    fun counted_text ctxt' =
      let val (text, goals) = search simp ctxt' "cgrp (fq G)"
      in text ^ "; goals " ^ string_of_int goals end;
  in
    (*the running example: ?K is what iso_cg leaves; the condition isom ?K (fq G) gives it the
      value H, and cgrp H is then a goal that must be solved without conditions*)
    case_of "iso_cg" simp in_hand "cgrp (fq G)";
    case_of "iso_cg, the option off" simp (off in_hand) "cgrp (fq G)";
    case_of "iso_cg, the lookup alone" lookup in_hand "cgrp (fq G)";
    case_of "iso_cg, the former scheme" former in_hand "cgrp (fq G)";
    traced "iso_cg, the trace" simp in_hand "cgrp (fq G)";
    (*the conditions that stay open are read at their own positions, after the one that a value
      has made a concept fact*)
    counted "a condition made a concept fact" simp
      (C.assuming ctxt ["wtn (grp tb)", "grp tb"]) "grp (kn ta)";
    counted "a condition made a concept fact, another left open" simp
      (C.assuming ctxt ["wtn (grp tb)", "grp tb"]) "grp (kno ta)";
    counted "a condition made a concept fact, at the match" simp
      (C.assuming (st ["cgrp tc"] ctxt) ["wtk (grp tb) tc", "grp tb"]) "grp (knm ta)";
    counted "a hypothesis made a concept fact" simp
      (C.assuming ctxt ["wtk (cgrp tc) tc"]) "grp (knh ta)";
    (*the first solution is H1, of which nothing is known; a further solution is H2*)
    case_of "iso_cg: a further solution of the solver" simp
      (st ["isom H2 (fq G)", "cgrp H2", "isom H1 (fq G)"] ctxt) "cgrp (fq G)";
    (*the value is in a premise in force*)
    case_of "iso_cg: the value from a premise in force" simp
      (C.assuming (st ["cgrp H"] ctxt) ["isom H (fq G)"]) "cgrp (fq G)";
    (*the conditions of a set are solved together: sb ta ?g gives tb, pv tb fails, there is no
      other candidate, and the run ends without a value*)
    case_of "sb_p: no value, and the run ends" simp (st ["sb ta tb"] ctxt) "grp (kp ta)";
    (*tb comes first and fails at pv; the solver goes back to tc*)
    case_of "sb_p: back to another candidate" simp
      (st ["sb ta tc", "pv tc", "sb ta tb"] ctxt) "grp (kp ta)";
    case_of "sb_p: back to another candidate, the option off" simp
      (off (st ["sb ta tc", "pv tc", "sb ta tb"] ctxt)) "grp (kp ta)";
    (*the second condition holds at the value by a simp rule*)
    case_of "sb_le: a condition closed by the simplifier at the value" simp
      (st ["sb ta tb"] with_lev) "grp (kl ta)";
    case_of "sb_le: the lookup alone" lookup (st ["sb ta tb"] with_lev) "grp (kl ta)";
    (*the goal of the concept premise of gpr_grp stands at the parameter i; the value of ?g
      is kk i*)
    case_of "under a wrapper: a value at a parameter" simp
      (st ["\<forall>i. sb (hh i) (kk i)", "\<forall>i. pv (kk i)"] ctxt)
      "grp (gpr I (\<lambda>i. kp (hh i)))";
    (*the value is fw ?x, with a variable that the fact brings*)
    case_of "a value with a variable of its own" simp
      (st ["\<forall>x. sb ta (fw x)", "\<forall>y. pv (fw y :: 'a grp)"] ctxt) "grp (kp ta)";
    case_of "a value with a variable of its own, in a concept premise" simp
      (st ["\<forall>x. sb ta (fw x)"] ctxt) "grp (kc ta)";
    (*a type variable that the rule leaves*)
    case_of "a type variable" simp (st ["finite (UNIV :: bool set)"] ctxt) "grp (kt G)";
    case_of "a type variable, under a hypothesis in force" simp
      (C.assuming (st ["finite (UNIV :: bool set)"] ctxt) ["pv G"]) "grp (kt G)";
    (*a condition that is a conjunction: the run takes it apart at its conjunctions, and the
      solver of the closing closes its conjuncts*)
    case_of "a conjunction, the facts in hand" simp (st ["isom H (fq G)", "pv H"] ctxt)
      "grp (kj G)";
    case_of "a conjunction, the facts premises in force" simp
      (C.assuming ctxt ["isom H (fq G)", "pv H"]) "grp (kj G)";
    (*a variable that only a concept premise has gets no value*)
    case_of "a variable in a concept premise only" simp (st ["cgrp H"] ctxt) "grp (ko G)";
    (*a variable of the goal gets no value*)
    case_of "a variable of the goal" simp (st ["pv tc"] ctxt) "grp (kv (?x :: 'a grp))";
    case_of "a variable of the goal, in the run of a set" simp (st ["sb ta tb"] ctxt)
      "grp (kw (?x :: 'a grp))";
    (*two sets: ?g has the value tb, ?r has none*)
    case_of "two sets, one without a value" simp (st ["sb ta tb"] ctxt) "grp (k2 ta)";
    case_of "two sets, both with values" simp (st ["sb ta tb", "sq ta tc"] ctxt) "grp (k2 ta)";
    (*two sets: ?g, with the concept premise cgrp ?g, runs at the match and has the values tb
      and tc, so two steps; ?r, without one, runs in their tryings, once for the rule.  pv ta
      stays open, so the first solution leaves it and the step at the other value reaches its
      Done too; the run is charged one goal.  Catches: a run for each step's trying (goals
      12)*)
    counted "two sets, two steps at the values, one run in the tryings" simp
      (st ["sb ta tb", "sb ta tc", "cgrp tb", "cgrp tc", "sq ta td"] ctxt) "grp (k4 ta)";
    (*tc is taken; the next candidate bad 0 makes the simplifier reach the bound of the run:
      what was taken stays*)
    case_of "a bound after a solution" simp
      (st ["sb ta (bad 0)", "sb ta tc", "lq tc", "cgrp tc"] looping) "grp (kb ta)";
    case_of "a bound before any solution" simp (st ["sb ta (bad 0)"] looping) "grp (kb ta)";
    (*at the candidate tb the simplifier meets gcond_r, whose condition is the goal grp (kg ta)
      itself: the search that the procedure starts for it gives up.  That ends the candidate
      alone: tc follows*)
    case_of "a give-up at one candidate" simp
      (st ["sb ta tc", "gcond ta tc", "sb ta tb"] giving) "grp (kg ta)";
    (*the lookup table has H1; H2 is in the premises of the subgoal*)
    by_method "the premises of the subgoal" (st ["isom H1 (fq G)"] ctxt)
      "isom H2 (fq G) \<Longrightarrow> cgrp H2 \<Longrightarrow> cgrp (fq G)";
    (*the premise of the subgoal gives H1 first; the solver goes on to the lookup table*)
    by_method "the lookup table after the premises of the subgoal"
      (st ["isom H2 (fq G)", "cgrp H2"] ctxt) "isom H1 (fq G) \<Longrightarrow> cgrp (fq G)";
    (*the goals of a call: each solution taken and each step with values counts*)
    counted "five candidates" simp five "cgrp (fq G)";
    counted "five candidates, the option off" simp (off five) "cgrp (fq G)";
    counted "five candidates, the goals of the call just suffice" simp
      (Config.put Concept_Search.goal_limit 17 five) "cgrp (fq G)";
    counted "five candidates, one goal too few" simp
      (Config.put Concept_Search.goal_limit 16 five) "cgrp (fq G)";
    counted "more solutions than a run may take: the one needed comes first" simp (low five')
      "cgrp (fq G)";
    counted "more solutions than a run may take: the one needed comes last" simp (low five)
      "cgrp (fq G)";
    (*cgrp (wc H0) is solved only with the condition pv H0: the value gives nothing*)
    case_of "a concept premise at a value solved only with a condition" simp
      (st ["isom (wc H0) (fq G)"] ctxt) "cgrp (fq G)";
    (*the same one step further down: the goals that come from a goal that must be solved
      without conditions must be so solved too*)
    case_of "a condition below a concept premise at a value" simp
      (st ["isom (wc2 H0) (fq G)"] ctxt) "cgrp (fq G)";
    (*both_r on grp (kz H0): its first premise is the goal cgrp (wc H0), solved with the
      condition pv H0; its third premise at the value wc H0 is the same form and must be
      solved without conditions: another goal to the table, which does not take that solution*)
    keyed "the two kinds of goal of one form" simp (st ["isom (wc H0) (fq H0)"] ctxt)
      "grp (kz H0)";
    (*with pv H0 in hand the first is solved without conditions, and the second takes its key:
      the top goal and cgrp (wc H0)*)
    keyed "the two kinds of goal of one form, solved without conditions" simp
      (st ["isom (wc H0) (fq H0)", "pv H0"] ctxt) "grp (kz H0)";
    (*one value by two facts, a premise in force and a fact of the lookup table: the two give
      one state, which the run takes once.  The top goal, one solution, one step with values,
      cgrp ?K of the step without values (its condition is tried at its Done), cgrp K1*)
    counted "one value by two facts" simp
      (C.assuming (st ["isom K1 (fq G)", "cgrp K1"] ctxt) ["isom K1 (fq G)"]) "cgrp (fq G)";
    (*the two facts write the value eta-long and eta-short: one state*)
    counted "one value by two facts, eta-long and eta-short" simp
      (C.assuming (st ["sf ta kk tb", "cgrp (gf kk)"] ctxt) ["sf ta (\<lambda>n. kk n) tb"])
      "grp (kfv ta)";
    (*two states, which differ in ?r also: no step reads ?r, so the solutions are one*)
    counted "one value by two solutions, eta-long and eta-short" simp
      (C.assuming (st ["sf ta kk tb", "cgrp (gf kk)"] ctxt) ["sf ta (\<lambda>n. kk n) tc"])
      "grp (kfv ta)";
    counted "one value by two solutions" simp
      (C.assuming (st ["sf ta kk tb", "cgrp (gf kk)"] ctxt) ["sf ta kk tc"]) "grp (kfv ta)";
    (*a premise that the simplifier has assumed is a premise of the subgoal of a condition and a
      premise of the simplifier: it gives its value once, as a premise put at the entrance of a
      search does.  The top goal, one solution, one step with values, cgrp ?K of the step
      without values, cgrp H*)
    counted "a premise in force, counted" simp
      (C.assuming (st ["cgrp H"] ctxt) ["isom H (fq G)"]) "cgrp (fq G)";
    guarded "a premise that the simplifier has assumed" (fn () =>
      record "a premise that the simplifier has assumed"
        (C.under_assumed (st ["cgrp H"] ctxt) "isom H (fq G)" counted_text));
    (*the conjuncts of a conjunction that the simplifier has assumed are offered once, as
      those of a premise put at the entrance of a search*)
    guarded "a conjunction that the simplifier has assumed" (fn () =>
      record "a conjunction that the simplifier has assumed"
        (C.under_assumed (st ["cgrp H"] ctxt) "isom H (fq G) \<and> pv H" counted_text));
    (*such a conjunct gives its value to a variable whose type has a type variable that the
      rule leaves too: nothing is focused, so no type variable is fixed*)
    guarded "a conjunct of an assumed premise and a type variable" (fn () =>
      record "a conjunct of an assumed premise and a type variable"
        (C.under_assumed ctxt "finite I \<and> pv G" (fn ctxt' =>
          #1 (search simp ctxt' "grp (kf G)"))));
    (*two variables of one set, linked through sq ?g ?r*)
    case_of "a set of two variables" simp (st ["sb ta tb", "sq tb tc"] ctxt) "grp (kq ta)";
    (*?g is a set, ?r and ?s are another, until lev ?g ?r joins them: one set with four
      conditions, in which ?s stays, which the joining premise does not have*)
    case_of "two sets joined by a later premise" simp
      (st ["sb ta tb", "sq ta tc", "sq tc td", "\<forall>x. lev x tc"] ctxt) "grp (kx ta)";
    (*?A has the type ?'b set: its value is looked up at its type after the type variable has
      its value*)
    case_of "a variable whose type has a type variable that the rule leaves" simp
      (st ["finite (S0 :: bool set)"] ctxt) "grp (kf G)";
    (*bad 0 comes first: the procedure runs into the bound of the steps of the run and loses
      the refusal.  The run ends there, read from the counters: tc, which the lookup would
      give at no step, is not taken, as where the refusal is not lost*)
    case_of "a refusal that a procedure loses" simp
      (st ["sb ta tc", "lq tc", "cgrp tc", "sb ta (bad 0)"] swallowing) "grp (kb ta)";
    (*and nothing more is pulled: the top goal, the one solution pulled at td, cgrp ?g of the
      step without values*)
    counted "a refusal that a procedure loses, counted" simp
      (st ["sb ta tc", "lq tc", "cgrp tc", "sb ta td", "lq td", "cgrp td", "sb ta (bad 0)"]
        swallowing) "grp (kb ta)";
    (*at the value ks ta the concept premise of self_r is the goal itself: that solution gives
      no step.  The top goal, the solution pulled, grp ?g of the step without values*)
    counted "a value at which a premise is the goal itself" simp (st ["sb ta (ks ta)"] ctxt)
      "grp (ks ta)";
    (*the same on a goal written eta-long: the search is that of its beta-eta normal form, with the
      same three*)
    counted "a value at which a premise is the goal itself, written eta-long" simp
      (st ["sb (ke hh) (ke hh)"] ctxt) "grp (ke (\<lambda>i. hh i))";
    (*the premise of ky_r is the goal itself without a value: the rule gives no step.  The one
      goal*)
    counted "a premise that is the goal itself, written eta-long" simp ctxt
      "grp (ky (\<lambda>i. hh i) (\<lambda>i. hh i))";
    (*and it is no rule that can be used on that goal, as concept_instance asks*)
    guarded "a rule that can be used on such a goal" (fn () =>
      record "a rule that can be used on such a goal"
        (Bool.toString (Concept_Search.has_applicable_rule ctxt []
          (S.goal ctxt "grp (ky (\<lambda>i. hh i) (\<lambda>i. hh i))"))));
    (*two sets, ?r first: every solution of the set of ?g is dropped, so the rule has no step
      with values.  The set of ?r has no concept premise: its run is in the trying of the step,
      which never runs, the step without values not reaching its Done.  The top goal, the one
      solution pulled, grp ?g of the step without values*)
    counted "two sets, every solution of one dropped" simp
      (st ["sq ta tc", "sb ta (ks2 ta)"] ctxt) "grp (ks2 ta)";
    (*the run for ?g of sb_lq2 takes its two conditions together and reaches the bound of its
      steps at bad 0 before any solution: the rule is used without a value, and the trace says
      of the two conditions that the run on them stopped*)
    case_of "a run that reached its bound, the result" simp (st ["sb ta (bad 0)"] looping)
      "grp (kb2 ta)";
    traced_bounds "a run that reached its bound, the trace" simp (st ["sb ta (bad 0)"] looping)
      "grp (kb2 ta)";
    (*two sets: ?g has the value tb and reaches no concept premise, so only the step with values
      is made; the run of ?r reaches the bound of its steps at bad 0, and only the step with
      values can say so*)
    traced_bounds "two sets, one that reached its bound, the trace" simp
      (st ["sb ta tb", "sq ta (bad 0)"] looping) "grp (k3 ta)";
    (*grp (kb2 ta) at two entries: by vb2 and kc2_r, a goal that may leave conditions, and by
      va2 at the value ta, one that must be solved without conditions.  The rules are taken in
      the order of their theorems, so vb2's branch comes first and both entries are matched
      before any trying runs.  va2's branch, with one step fewer, reaches a Done first: it
      records the second entry provisional, and the top goal's check runs its sb_lq2 trying,
      which reaches the bound and leaves its conditions open: the entry is taken back and the
      step dropped.  The first entry's sb_lq2 trying runs later, at its Done, and reaches the
      bound too, which the trace shows of sb ta ?g; the step of va2 without values is the
      other solution of the top goal*)
    case_of "the same goal at two entries, the result" simp
      (st ["sb ta (bad 0)", "sq ta ta"] looping) "grp (kv2 ta)";
    traced_bounds "the same goal at two entries, the trace" simp
      (st ["sb ta (bad 0)", "sq ta ta"] looping) "grp (kv2 ta)";
    (*a condition known open before the run of a set: wa3's step of the top goal has no goal,
      so its trying runs at once, at the top goal's Done, and leaves pv ta open in the memo.
      pv_sb is matched later, below vb3, kd3_r and kc3_r: its first condition pv ta is known
      open there, but its trying still runs the set of ?g, which takes the value tb: the
      solution taken and the charge of the run count a goal each.  Catches: a trying with runs
      for values taken as known (known_with_values: no run of the set; goals 4)*)
    counted "a condition known open before the run of a set" simp
      (st ["sb ta tb"] ctxt) "grp (kv3 ta)";
    (*a rule with one premise on a ground goal, used backwards (the fact entry plan, 3.5): ?g,
      which sbv leaves, takes tb from the fact in hand, by the search, by the method, and by
      the solver inside simp, where grp (kw ta) is the condition of ku_eq.  Without the fact
      simp drops the step, and the method leaves the condition to the user*)
    case_of "one premise, a ground goal: the search" simp (st ["sb ta tb"] ctxt) "grp (kw ta)";
    method_leaves "one premise, a ground goal: the method" (st ["sb ta tb"] ctxt) "grp (kw ta)";
    by_simp "one premise, a ground goal: inside simp" (st ["sb ta tb"] ctxt) "ku ta = ta";
    by_simp "one premise, a ground goal: inside simp, no fact in hand" ctxt "ku ta = ta";
    method_leaves "one premise, a ground goal: the method, no fact in hand" ctxt "grp (kw ta)"
  end;

(*the checks: every case gave what is expected of it; a failed one fails the theory*)
fun check () =
  let
    val closed_iso = "found: cgrp (fq G) by iso_cg [(cgrp H by {cgrp H}), cond isom H (fq G) = True]; conditions []";
    val by_k1 =
      "found: cgrp (fq G) by iso_cg [(cgrp K1 by {cgrp K1}), cond isom K1 (fq G) = True]; conditions []";
    fun by_kk r =
      "found: grp (kfv ta) by sf_c [cond sf ta kk " ^ r ^ " = True, " ^
        "(cgrp (gf kk) by {cgrp (gf kk)})]; conditions []";
    val sb_p_open = "found: grp (kp ta) by sb_p [cond sb ta ?g, cond pv ?g]; conditions [sb ta ?g, pv ?g]";
    val sb_p_tc = "found: grp (kp ta) by sb_p [cond sb ta tc = True, cond pv tc = True]; conditions []";
    val expected =
     [("iso_cg", closed_iso),
      ("iso_cg, the option off", "no plan"),
      ("iso_cg, the lookup alone", closed_iso),
      ("iso_cg, the former scheme", closed_iso),
      ("iso_cg, the trace", "a condition was closed by the simplifier:\n  condition: isom H (fq G)"),
      ("iso_cg: a further solution of the solver",
        "found: cgrp (fq G) by iso_cg [(cgrp H2 by {cgrp H2}), cond isom H2 (fq G) = True]; conditions []"),
      ("iso_cg: the value from a premise in force", closed_iso),
      ("sb_p: no value, and the run ends", sb_p_open),
      ("sb_p: back to another candidate", sb_p_tc),
      ("sb_p: back to another candidate, the option off", sb_p_open),
      ("sb_le: a condition closed by the simplifier at the value",
        "found: grp (kl ta) by sb_le [cond sb ta tb = True, cond lev tb tb = True]; conditions []"),
      ("sb_le: the lookup alone",
        "found: grp (kl ta) by sb_le [cond sb ta ?g, cond lev ?g ?g]; " ^
          "conditions [sb ta ?g, lev ?g ?g]"),
      ("under a wrapper: a value at a parameter",
        "found: grp (gpr I (\<lambda>i. kp (hh i))) by gpr_grp [!!i_. i_ \<in> I ==> " ^
          "(grp (kp (hh i_)) by sb_p [cond sb (hh i_) (kk i_) = True, cond pv (kk i_) = True])]; " ^
          "conditions []"),
      ("a value with a variable of its own",
        "found: grp (kp ta) by sb_p [cond sb ta (fw ?x) = True, cond pv (fw ?x) = True]; " ^
          "conditions []"),
      ("a value with a variable of its own, in a concept premise",
        "found: grp (kc ta) by sb_c [cond sb ta (fw ?x) = True, (cgrp (fw ?x) by fw_cg)]; " ^
          "conditions []"),
      ("a type variable", "found: grp (kt G) by fin_grp [cond finite UNIV = True]; conditions []"),
      ("a type variable, under a hypothesis in force",
        "found: grp (kt G) by fin_grp [cond finite UNIV = True]; conditions []"),
      ("a conjunction, the facts in hand",
        "found: grp (kj G) by conj_r [cond isom H (fq G) \<and> pv H = True]; conditions []"),
      ("a conjunction, the facts premises in force",
        "found: grp (kj G) by conj_r [cond isom H (fq G) \<and> pv H = True]; conditions []"),
      ("a variable in a concept premise only", "no plan"),
      ("a variable of the goal", "found: grp (kv ?x) by kv_r [cond pv ?x]; conditions [pv ?x]"),
      ("a variable of the goal, in the run of a set",
        "found: grp (kw ?x) by sbv [cond sb ?x ?g]; conditions [sb ?x ?g]"),
      ("two sets, one without a value",
        "found: grp (k2 ta) by two [cond sb ta tb = True, cond sq ta ?r]; conditions [sq ta ?r]"),
      ("two sets, both with values",
        "found: grp (k2 ta) by two [cond sb ta tb = True, cond sq ta tc = True]; conditions []"),
      ("two sets, two steps at the values, one run in the tryings",
        "found: grp (k4 ta) by two_c [cond sb ta tc = True, (cgrp tc by {cgrp tc}), " ^
          "cond sq ta td = True, cond pv ta]; conditions [pv ta]; goals 10"),
      ("a bound after a solution",
        "found: grp (kb ta) by sb_lq [cond sb ta tc = True, cond lq tc = True, (cgrp tc by {cgrp tc})]; " ^
          "conditions []"),
      ("a bound before any solution", "no plan"),
      ("a give-up at one candidate",
        "found: grp (kg ta) by sb_g [cond sb ta tc = True, cond gcond ta tc = True]; " ^
          "conditions []"),
      ("the premises of the subgoal", "the method leaves 0"),
      ("the lookup table after the premises of the subgoal", "the method leaves 0"),
      (*the top goal; five solutions taken; five steps with values; cgrp ?K of the step
        without values, whose condition is tried at its Done; cgrp K5 to cgrp K1 told*)
      ("five candidates", by_k1 ^ "; goals 17"),
      (*the top goal, and cgrp ?K*)
      ("five candidates, the option off", "no plan; goals 2"),
      ("five candidates, the goals of the call just suffice", by_k1 ^ "; goals 17"),
      ("five candidates, one goal too few", "stopped; goals 17"),
      (*the top goal; two solutions taken and the third refused; two steps with values; cgrp ?K
        of the step without values; cgrp K1 and cgrp K5 told*)
      ("more solutions than a run may take: the one needed comes first", by_k1 ^ "; goals 9"),
      (*as before, with cgrp K5 and cgrp K4, and then cgrp ?K of the step without values*)
      ("more solutions than a run may take: the one needed comes last", "no plan; goals 9"),
      ("a concept premise at a value solved only with a condition", "no plan"),
      ("a condition below a concept premise at a value", "no plan"),
      (*the top goal; cgrp (wc H0) twice, once of each kind; cgrp ?K of the step without
        values*)
      ("the two kinds of goal of one form", "no plan; keys 4"),
      ("the two kinds of goal of one form, solved without conditions",
        "found: grp (kz H0) by both_r [(cgrp (wc H0) by pc [cond pv H0 = True]), " ^
          "cond isom (wc H0) (fq H0) = True, (cgrp (wc H0) by pc [cond pv H0 = True])]; " ^
          "conditions []; keys 2"),
      ("one value by two facts", by_k1 ^ "; goals 5"),
      ("one value by two facts, eta-long and eta-short", by_kk "tb" ^ "; goals 5"),
      ("one value by two solutions, eta-long and eta-short", by_kk "tc" ^ "; goals 6"),
      ("one value by two solutions", by_kk "tc" ^ "; goals 6"),
      ("a premise in force, counted", closed_iso ^ "; goals 5"),
      ("a premise that the simplifier has assumed", closed_iso ^ "; goals 5"),
      ("a condition made a concept fact",
        "found: grp (kn ta) by kn_r [cond wtn (grp tb) = True, cond grp tb = True]; " ^
          "conditions []; goals 3"),
      ("a condition made a concept fact, another left open",
        "found: grp (kno ta) by kno_b [cond lq ta] | kno_r [cond wtn (grp tb) = True, " ^
          "cond grp tb = True, cond pv ta]; conditions [lq ta \<or> pv ta]; goals 3"),
      ("a condition made a concept fact, at the match",
        "found: grp (knm ta) by knm_r [cond wtk (grp tb) tc = True, cond grp tb = True, " ^
          "(cgrp tc by {cgrp tc}), cond pv ta]; conditions [pv ta]; goals 6"),
      ("a hypothesis made a concept fact",
        "found: grp (knh ta) by knh_r [cond wtk (cgrp tc) tc = True, " ^
          "cond cgrp tc \<Longrightarrow> cgrp tc = True, cond pv ta]; conditions [pv ta]; goals 4"),
      ("a set of two variables",
        "found: grp (kq ta) by chain_r [cond sb ta tb = True, cond sq tb tc = True]; " ^
          "conditions []"),
      ("a conjunction that the simplifier has assumed", closed_iso ^ "; goals 5"),
      ("a conjunct of an assumed premise and a type variable",
        "found: grp (kf G) by fin_set [cond finite I = True]; conditions []"),
      ("two sets joined by a later premise",
        "found: grp (kx ta) by join_r [cond sb ta tb = True, cond sq ta tc = True, " ^
          "cond sq tc td = True, cond lev tb tc = True]; conditions []"),
      ("a variable whose type has a type variable that the rule leaves",
        "found: grp (kf G) by fin_set [cond finite S0 = True]; conditions []"),
      ("a refusal that a procedure loses", "no plan"),
      ("a refusal that a procedure loses, counted", "no plan; goals 3"),
      ("a value at which a premise is the goal itself", "no plan; goals 3"),
      ("a value at which a premise is the goal itself, written eta-long", "no plan; goals 3"),
      ("a premise that is the goal itself, written eta-long", "no plan; goals 1"),
      ("a rule that can be used on such a goal", "false"),
      ("two sets, every solution of one dropped", "no plan; goals 3"),
      ("a run that reached its bound, the result",
        "found: grp (kb2 ta) by sb_lq2 [cond sb ta ?g, cond lq ?g]; conditions [sb ta ?g, lq ?g]"),
      ("a run that reached its bound, the trace",
        "the simplification of 2 conditions stopped: it reached its bound of 400 simplifier " ^
          "steps\n  simplifying: sb ta ?g\n  simplifying: lq ?g"),
      ("two sets, one that reached its bound, the trace",
        "the simplification of 2 conditions stopped: it reached its bound of 400 simplifier " ^
          "steps\n  simplifying: sq ta ?r\n  simplifying: lq ?r"),
      ("the same goal at two entries, the result",
        "found: grp (kv2 ta) by vb2 [(grp (kc2 ta) by kc2_r [(grp (kb2 ta) by sb_lq2 " ^
          "[cond sb ta ?g, cond lq ?g])])] | va2 [cond sq ta ?r, (grp (kb2 ?r) by sb_lq2 " ^
          "[cond sb ?r ?g, cond lq ?g])]; conditions [sb ta ?g \<and> lq ?g \<or> " ^
          "sq ta ?r \<and> sb ?r ?g \<and> lq ?g]"),
      ("a condition known open before the run of a set",
        "found: grp (kv3 ta) by wa3 [cond pv ta]; conditions [pv ta]; goals 6"),
      ("the same goal at two entries, the trace",
        "the simplification of 2 conditions stopped: it reached its bound of 400 simplifier " ^
          "steps\n  simplifying: sb ta ?g\n  simplifying: lq ?g"),
      ("one premise, a ground goal: the search",
        "found: grp (kw ta) by sbv [cond sb ta tb = True]; conditions []"),
      ("one premise, a ground goal: the method", "the method leaves []"),
      ("one premise, a ground goal: inside simp", "simp proves it"),
      ("one premise, a ground goal: inside simp, no fact in hand", "simp changes nothing"),
      ("one premise, a ground goal: the method, no fact in hand", "the method leaves [sb ta ?g]")];
    fun shown label =
      (case AList.lookup (op =) (! results) label of
        SOME text => text
      | NONE => "no result");
  in
    (case filter (fn (label, text) => shown label <> text) expected of
      [] => ()
    | bad =>
        error (cat_lines (maps (fn (label, _) => ["Failed check: " ^ label ^ ":", "  " ^ shown label]) bad)))
  end;

end
\<close>

text \<open>One proof; the cases run one after the other, the checks at the end, in one command.  A
  failed check fails the proof.\<close>

lemma
  fixes G H H0 H1 H2 ta tb tc td K1 K2 K3 K4 K5 :: "'a grp" and hh kk :: "nat \<Rightarrow> 'a grp"
    and I :: "nat set" and S0 :: "bool set"
  shows True
proof -
  ML_val \<open>(V.run_all \<^context>; V.check ())\<close>

  text \<open>The cache gives what a record found with its variables under new indexes, as a search
    made anew has them (item 18 of 8.1 of the plan of the cache): a variable that a solution
    brings (\<open>?x\<close> in the value \<open>fw ?x\<close>), and one that a rule leaves and that gets no value
    (\<open>?r\<close>).\<close>
  ML_val \<open>
    let
      val ctxt = \<^context>;
      (*the indexes of the variables in what three searches for s in one table of the cache
        find, each derivation proved; the second and the third are given by the cache*)
      fun thrice ctxt' s =
        let
          val made = Unsynchronized.ref 0;
          fun indexes c =
            (case Concept_Search.search {max_distance = NONE, closing = V.simp} c (S.goal c s) of
              V.I.Found {value, ...} =>
               (ignore (Concept_Search.prove c value);
                distinct (op =)
                  (maps (fn t => map #2 (Term.add_var_names t []))
                    (V.I.derivation_terms (#derivation value))))
            | _ => error ("Not found: " ^ s));
        in
          #1 (Concept.with_concept_cache (fn c => fn () =>
            let
              val first = indexes c;
              val made1 = ! made;
              val rest = [indexes c, indexes c];
              val _ = \<^assert> (made1 > 0 andalso ! made = made1);
            in (first :: rest, c) end) (Concept_Search.count_made_for_tests made ctxt') ())
        end;
      fun apart indexes =
        forall (not o null) indexes andalso not (has_duplicates (op =) (flat indexes));
      val _ =
        \<^assert> (apart (thrice
          (V.stating ["\<forall>x. sb ta (fw x)", "\<forall>y. pv (fw y :: 'a grp)"] ctxt) "grp (kp ta)"));
      val _ = \<^assert> (apart (thrice (V.stating ["sb ta tb"] ctxt) "grp (k2 ta)"));
    in () end
  \<close>
  show ?thesis ..
qed

end
