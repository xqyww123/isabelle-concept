(*  Title:      Goal_Bound_Test.thy

The bound on the goals of one call of the search, concept_fact_goal_limit, the bound on the
goals that the searches inside one closing of a condition tell,
concept_fact_condition_solver_goal_limit, and the limit on the searches around a search,
concept_fact_max_nesting_depth.
*)

theory Goal_Bound_Test
  imports Closing_Level_Test
begin

text \<open>The rules.
  \<^item> gs_h and gs_k: two rules without conditions on every goal m (gs _), each with a new goal:
    the goals double at every step and none is ever closed.
  \<^item> gl_h and gl_base: a rule that loops, and a rule that leaves a condition.
  \<^item> pc_m and pp_m of Closing_Level_Test (P1), with pc_m2 and pq_m of the same shape: the
    closing of each of the two conditions of a goal m (pc Z) starts a search for m (pc (pf Z)),
    which has two such conditions again.  pp_m and pq_m are simp rules of the context of a
    case, and their conditions are proved by the stand-in for the solver concept_fact.
  \<^item> pt_c, whose condition runs away like that, beside pt_u, which proves the goal by pu_m,
    one step down (pv_m, without premises, gives the premise of pu_m at the match): pt_c,
    without a goal, comes first, and its trying runs at the Done of the goal.
  \<^item> gx_eq, an equation of the selector Simpset whose condition m (gkc G) the procedure gb_kc
    proves by a search, which it runs inside try: what that search raises is lost.  gkc_h and
    gkc_k make that search tell goals without end.  go_x leaves a condition that the selector
    Simpset tries to rewrite by gx_eq; gn has no rule.
  \<^item> gy_eq, an equation of the selector Simpset whose condition is the goal m (gt (gy G))
    itself; the procedure gb_t proves such conditions by a search: giving that goal its form
    starts a search for the same goal, and so on, before any goal is expanded.
  \<^item> rc_m with rc_cond, a simp rule of the context of a case: the closing of rccond G proves
    m (nb G) by a search inside and then runs away on pp (pf G).
  \<^item> ca_m and cb_m, which leave the same condition ccond G at two goals, one below the other;
    cc_cond, a simp rule of the context of a case, closes it once m (nb G) is proved.
  \<^item> nq_m with nq_cond, a simp rule of the context of a case: the closing of nqcond G starts a
    search for m (nq (gh G)), whose condition is nqcond (gh G), and so on without end.
  \<^item> nx_m with nx_mem, a simp rule of the context of a case whose condition m (nx G H) has a
    variable that its left side does not bind: simp makes no search for it (8.2 of
    CONCEPT_DESIGN_B_REASONING.md), else the second condition of nx_m would ask for m (nx G H) at
    a new H, and so on without end.
  \<^item> dn_m with dn_cond, a simp rule of the context of a case: the closing of dncond G starts a
    search for m G, so a proof of m (dn (dn S)) needs two searches around its innermost one.\<close>

axiomatization gs :: "'a m \<Rightarrow> 'a m"
    and gh :: "'a m \<Rightarrow> 'a m"
    and gk :: "'a m \<Rightarrow> 'a m"
    and gl :: "'a m \<Rightarrow> 'a m"
    and gcond :: "'a m \<Rightarrow> bool"
    and pq :: "'a m \<Rightarrow> bool"
    and pt :: "'a m \<Rightarrow> 'a m"
    and pu :: "'a m \<Rightarrow> 'a m"
    and pv :: "'a m \<Rightarrow> 'a m"
    and gx :: "'a m \<Rightarrow> 'a m"
    and gkc :: "'a m \<Rightarrow> 'a m"
    and go :: "'a m \<Rightarrow> 'a m"
    and gn :: "'a m \<Rightarrow> 'a m"
    and gt :: "'a m \<Rightarrow> 'a m"
    and gy :: "'a m \<Rightarrow> 'a m"
    and rc :: "'a m \<Rightarrow> 'a m"
    and rccond :: "'a m \<Rightarrow> bool"
    and ca :: "'a m \<Rightarrow> 'a m"
    and cb :: "'a m \<Rightarrow> 'a m"
    and ccond :: "'a m \<Rightarrow> bool"
    and nq :: "'a m \<Rightarrow> 'a m"
    and nqcond :: "'a m \<Rightarrow> bool"
    and nx :: "'a m \<Rightarrow> 'a set \<Rightarrow> 'a m"
    and dn :: "'a m \<Rightarrow> 'a m"
    and dncond :: "'a m \<Rightarrow> bool"
  where gs_h: "m (gs (gh X)) \<Longrightarrow> m (gs X)"
    and gs_k: "m (gs (gk X)) \<Longrightarrow> m (gs X)"
    and gl_h: "m (gl (gh X)) \<Longrightarrow> m (gl X)"
    and gl_base: "gcond X \<Longrightarrow> m (gl X)"
    and pc_m2: "pq (pf X) \<Longrightarrow> m (pc X)"
    and pq_m: "m (pc Y) \<Longrightarrow> pq Y"
    and pt_c: "pp (pf X) \<Longrightarrow> m (pt X)"
    and pt_u: "m (pu X) \<Longrightarrow> m (pt X)"
    and pu_m: "m (pv X) \<Longrightarrow> m (pu X)"
    and pv_m: "m (pv X)"
    and gx_eq: "m (gkc G) \<Longrightarrow> gx G = G"
    and gkc_h: "m (gkc (gh X)) \<Longrightarrow> m (gkc X)"
    and gkc_k: "m (gkc (gk X)) \<Longrightarrow> m (gkc X)"
    and go_x: "gcond (gx X) \<Longrightarrow> m (go X)"
    and gy_eq: "m (gt (gy G)) \<Longrightarrow> gy G = G"
    and rc_m: "rccond G \<Longrightarrow> m (nb G) \<Longrightarrow> m (rc G)"
    and rc_cond: "m (nb G) \<Longrightarrow> pp (pf G) \<Longrightarrow> rccond G"
    and ca_m: "ccond G \<Longrightarrow> m (cb G) \<Longrightarrow> m (ca G)"
    and cb_m: "ccond G \<Longrightarrow> m (cb G)"
    and cc_cond: "m (nb G) \<Longrightarrow> ccond G"
    and nq_m: "nqcond G \<Longrightarrow> m (nq G)"
    and nq_cond: "m (nq (gh G)) \<Longrightarrow> nqcond G"
    and nx_m: "m G \<Longrightarrow> (\<And>x. x \<in> H \<Longrightarrow> x \<in> m.carrier G) \<Longrightarrow> m (nx G H)"
    and nx_mem: "m (nx G H) \<Longrightarrow> x \<in> H \<Longrightarrow> x \<in> m.carrier G"
    and dn_m: "dncond G \<Longrightarrow> m (dn G)"
    and dn_cond: "m G \<Longrightarrow> dncond G"

axiomatization gv :: "nat \<Rightarrow> nat m" and gval :: "nat \<Rightarrow> nat"
  where gv_2 [concept_intro]: "m (gv (gval 2))"
    and gval_eq: "m (gn (gv 0)) \<Longrightarrow> gval n = 0"

declare gs_h [concept_intro!] and gs_k [concept_intro!]
declare gl_h [concept_intro] and gl_base [concept_intro]
declare pc_m2 [concept_intro]
declare pt_c [concept_intro] and pt_u [concept_intro] and pu_m [concept_intro]
  and pv_m [concept_intro]
declare gkc_h [concept_intro!] and gkc_k [concept_intro!]
declare go_x [concept_intro] and rc_m [concept_intro]
declare ca_m [concept_intro] and cb_m [concept_intro]
declare nq_m [concept_intro] and nx_m [concept_intro] and dn_m [concept_intro]

ML \<open>
structure GBT =
struct

structure I = Concept_Reasoner;

(** the output **)

val out_path =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "goal_bound_test.out");

val lines = Unsynchronized.ref ([]: string list);

(*the file is written again after every line: a later failure loses nothing*)
fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));


(** the procedures **)

(*the stand-in for the solver concept_fact: its calls, and how deep they nest at most;
  inner: what it does to its context before it searches.  Each thread has its own, so that
  theories that import this one and run at the same time count apart: a search runs in the
  thread that starts it*)
type standin =
 {calls: int Unsynchronized.ref, depth: int Unsynchronized.ref, deepest: int Unsynchronized.ref,
  inner: (Proof.context -> Proof.context) Unsynchronized.ref};

val standin_var: standin Thread_Data.var = Thread_Data.var ();

fun reset () =
  Thread_Data.put standin_var
    (SOME
      {calls = Unsynchronized.ref 0, depth = Unsynchronized.ref 0,
       deepest = Unsynchronized.ref 0, inner = Unsynchronized.ref I});

fun standin () =
  (case Thread_Data.get standin_var of
    SOME s => s
  | NONE => (reset (); the (Thread_Data.get standin_var)));

fun calls () = ! (#calls (standin ()));
fun deepest () = ! (#deepest (standin ()));
fun inner () = ! (#inner (standin ()));
fun set_inner f = #inner (standin ()) := f;

fun counted f =
  let
    val {calls, depth, deepest, ...} = standin ();
    val d = ! depth + 1;
    val _ = (calls := ! calls + 1; depth := d; if d > ! deepest then deepest := d else ());
  in
    \<^try>\<open>let val result = f () in depth := d - 1; result end
      catch exn => (depth := d - 1; Exn.reraise exn)\<close>
  end;

fun fact_proc ctxt ct =
  counted (fn () =>
    Concept_Fact.unconditional_fact (Concept_Search.simplifier NONE) (inner () ctxt)
      (HOLogic.mk_Trueprop (Thm.term_of ct))
    |> Option.map (fn th => th RS @{thm Eq_TrueI}));

(*a procedure that searches with conditions, for the work only: it gives nothing.  early: the
  searches of it that gave a value although a counter of goals around them had run out*)
val early = Unsynchronized.ref 0;
fun cond_proc ctxt ct =
  let
    val _ =
      Concept_Search.search {max_distance = NONE, closing = Concept_Search.simplifier NONE} ctxt
        (HOLogic.mk_Trueprop (Thm.term_of ct));
    val _ =
      (case Goal_Count.room ctxt of
        SOME n => if n < 0 then early := ! early + 1 else ()
      | NONE => ());
  in NONE end;

(*the procedure of the selector Simpset on m (gt _): how deep its calls nest at most; beyond
  the nesting 200 it does nothing*)
val t_depth = Unsynchronized.ref 0;
val t_deepest = Unsynchronized.ref 0;
fun t_proc ctxt ct =
  let val d = ! t_depth + 1 in
    if d > 200 then NONE
    else
     (t_depth := d;
      if d > ! t_deepest then t_deepest := d else ();
      \<^try>\<open>
        let
          val found =
            Concept_Search.search_unconditional Concept_Search.no_closing ctxt
              (HOLogic.mk_Trueprop (Thm.term_of ct));
        in t_depth := d - 1; Option.map (fn d => Concept_Search.prove ctxt d RS @{thm Eq_TrueI}) found end
      catch exn => (t_depth := d - 1; Exn.reraise exn)\<close>)
  end;

(*the stand-in, losing what its search raises*)
fun lossy_fact_proc ctxt ct = Option.join (try (fact_proc ctxt) ct);

(*the procedure of the selector Simpset on m (gkc _): what its search raises is lost*)
fun kc_proc ctxt ct =
  (case
    try (Concept_Search.search_unconditional Concept_Search.no_closing ctxt)
      (HOLogic.mk_Trueprop (Thm.term_of ct))
   of
    SOME (SOME d) => SOME (Concept_Search.prove ctxt d RS @{thm Eq_TrueI})
  | _ => NONE);

end
\<close>

simproc_setup passive gb_fact ("m G") = \<open>K GBT.fact_proc\<close>
simproc_setup passive gb_kc ("m (gkc G)") = \<open>K GBT.kc_proc\<close>
simproc_setup passive gb_t ("m (gt G)") = \<open>K GBT.t_proc\<close>
simproc_setup passive gb_cond ("m G") = \<open>K GBT.cond_proc\<close>
simproc_setup passive gb_lossy ("m G") = \<open>K GBT.lossy_fact_proc\<close>

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (fn ctxt =>
  ctxt |> Simplifier.add_proc \<^simproc>\<open>gb_kc\<close> |> Simplifier.add_simp @{thm gx_eq}
  |> Simplifier.add_proc \<^simproc>\<open>gb_t\<close> |> Simplifier.add_simp @{thm gy_eq}))\<close>

ML \<open>
structure GBT_Cases =
struct

structure I = Concept_Reasoner;

val full = Concept_Search.simplifier (SOME 400);

(*the bounds of a case: the goals of the call, the goals below one closing, the depth*)
fun bounded {goals, closing_goals, depth} =
  Config.put Concept_Search.goal_limit goals
  #> Config.put Concept_Search.condition_solver_goal_limit closing_goals
  #> Config.put Concept_Search.max_search_distance depth;

fun shown ctxt (I.Found {value, cut_short}) =
      "found" ^ (if cut_short then ", cut short" else "") ^ ", conditions [" ^
      commas (map (S.show ctxt) (#conditions (Concept_Search.tidy ctxt value))) ^ "]"
  | shown _ (I.Failed I.Stopped) = "stopped"
  | shown _ (I.Failed I.No_Plan) = "no plan"
  | shown _ (I.Failed I.Not_Concept_Goal) = "not a concept goal";

(*a search for the goal s within the bounds: what it gives, the goals that the call told, and
  where count is set the calls of the stand-in with their greatest nesting; a derivation found
  is proved*)
fun case_of label {count} bounds closing ctxt0 s =
  \<^try>\<open>let
    val ctxt = bounded bounds ctxt0;
    val inner = GBT.inner ();
    val _ = (GBT.reset (); GBT.set_inner inner);
    val (r, {goals, ...}) =
      Timeout.apply (Time.fromSeconds 20)
        (Concept_Search.search_with_counts {max_distance = NONE, closing = closing} ctxt)
        (S.goal ctxt s);
    val _ =
      (case r of
        I.Found {value, ...} => ignore (Concept_Search.prove ctxt value)
      | I.Failed _ => ());
  in
    GBT.out (label ^ ": " ^ shown ctxt r ^ "; goals " ^ string_of_int goals ^
      (if count then
        "; the stand-in: calls " ^ string_of_int (GBT.calls ()) ^ ", greatest nesting " ^
        string_of_int (GBT.deepest ())
       else ""))
  end
  catch exn => GBT.out (label ^ ": RAISED " ^ General.exnName exn)\<close>;

val counting = {count = true};
val plain = {count = false};

fun run_all ctxt0 =
  let
    val standin = Simplifier.add_proc \<^simproc>\<open>gb_fact\<close>;
    val p1 = ctxt0 |> Simplifier.add_simp @{thm pp_m} |> Simplifier.add_simp @{thm pq_m} |> standin;
    val huge = 1000000000;
  in
    (*the count ends a search that the depth bound does not end in any time: the 101st goal is
      refused*)
    case_of "two rules without conditions, 100 goals" plain
      {goals = 100, closing_goals = 100, depth = 100} Concept_Search.no_closing ctxt0 "m (gs S)";
    GBT.out ("two rules without conditions, a search without conditions: " ^
      (case
        Timeout.apply (Time.fromSeconds 20)
          (Concept_Search.search_unconditional Concept_Search.no_closing
            (bounded {goals = 100, closing_goals = 100, depth = 100} ctxt0))
          (S.goal ctxt0 "m (gs S)")
       of SOME _ => "found" | NONE => "none"));
    (*the depth bound ends the loop, and the rule with the condition gives the result; with
      the depth bound out of reach the loop takes every goal*)
    case_of "a loop and a rule with a condition, the depth bound 100" plain
      {goals = 1000, closing_goals = 100, depth = 100} Concept_Search.no_closing ctxt0 "m (gl S)";
    case_of "a loop and a rule with a condition, the depth bound out of reach" plain
      {goals = 1000, closing_goals = 100, depth = 100000000} Concept_Search.no_closing ctxt0
      "m (gl S)";
    (*one counter for the call: with the bound of a closing out of reach, the searches inside
      the closings use up the goals of the call, before any solution.  Here and in the cases of
      P1 that follow, the greatest nesting of the stand-in is one more than the depth bound, or
      than the nesting limit, 32, where that is less: the search of its deepest call starts
      beyond the one or the other and is refused at its entrance*)
    case_of "P1 doubled, the bound of the call alone, the depth bound 11" counting
      {goals = 200, closing_goals = huge, depth = 11} full p1 "m (pc a)";
    (*the bound of a closing: each of the two closings of the top goal is ended after its 100
      goals, its condition stays open, and the search goes on: the result of the patient run,
      at the depth bound 11 and at the depth bound 99.  Five runs of 101 goals: the two
      conditions where the goal is expanded, the two again where they are read, and the
      condition that joins them*)
    case_of "P1 doubled, the depth bound 11" counting
      {goals = 1000, closing_goals = 100, depth = 11} full p1 "m (pc a)";
    case_of "P1 doubled, the depth bound 99" counting
      {goals = 1000, closing_goals = 100, depth = 99} full p1 "m (pc a)";
    (*the same where the closing has no bound on its steps: the bound on goals does not rest
      on that*)
    case_of "P1 doubled, a closing without a bound on steps, the depth bound 99" counting
      {goals = 1000, closing_goals = 100, depth = 99} (Concept_Search.simplifier NONE) p1
      "m (pc a)";
    (*the bounds are those of the outermost search: the stand-in starts its searches in a
      context where both are 1*)
    GBT.set_inner (bounded {goals = 1, closing_goals = 1, depth = 99});
    case_of "P1 doubled, the searches inside started under other bounds" counting
      {goals = 1000, closing_goals = 100, depth = 99} full p1 "m (pc a)";
    GBT.set_inner I;
    (*a closing that runs away does not take the call: the trying of pt_c runs first, and
      pt_u proves the goal, with m (pu a) one goal more*)
    case_of "a rule whose closing runs away beside one that proves the goal" counting
      {goals = 1000, closing_goals = 100, depth = 99} full p1 "m (pt a)";
    (*whatever the bound of the call, the call gives a value: also where the bound is reached
      while the condition that joins the two solutions is closed, after the kernel has ended*)
    GBT.out ("P1 doubled at the depth bound 4, under every bound of the call from 0 to 150: " ^
      (case
        (0 upto 150) |> map_filter (fn n =>
          (case
            Exn.result (fn () =>
              Timeout.apply (Time.fromSeconds 20)
                (Concept_Search.search_with_counts {max_distance = NONE, closing = full}
                  (bounded {goals = n, closing_goals = huge, depth = 4} p1))
                (S.goal p1 "m (pc a)")) ()
           of
            Exn.Res (I.Found {cut_short, ...}, {goals, ...}) =>
              if cut_short = (goals > n) then NONE
              else SOME (string_of_int n ^ ": cut short " ^ Bool.toString cut_short ^ ", goals " ^ string_of_int goals)
          | Exn.Res (I.Failed I.Stopped, {goals, ...}) =>
              if goals = n + 1 then NONE else SOME (string_of_int n ^ ": stopped, goals " ^ string_of_int goals)
          | Exn.Res _ => SOME (string_of_int n ^ ": another failure")
          | Exn.Exn exn =>
              if Exn.is_interrupt exn then Exn.reraise exn
              else SOME (string_of_int n ^ ": raised " ^ General.exnName exn)))
       of
        [] => "a value each time, stopped or cut short exactly where the goals pass the bound"
      | bad => commas bad));
    (*the stop is read from the counter.  The procedure of the selector Simpset loses the STOP
      of its search.  In the first case that happens while the condition of the first
      solution, at the distance 1, is read; the run of that condition at its step started no
      search and is taken there, so nothing raises STOP again: the call is cut short all the
      same, read from the counter.  In the next two cases the procedure runs while making
      the form of the top goal.  Even pv_m, which would close it at once, must not be tried.*)
    case_of "a STOP that a procedure swallows while a condition is read" plain
      {goals = 10, closing_goals = 100, depth = 100} Concept_Search.no_closing ctxt0
      "m (go S)";
    case_of "a STOP that a procedure swallows, then no rule" plain
      {goals = 10, closing_goals = 100, depth = 100} Concept_Search.no_closing ctxt0
      "m (gn (gx S))";
    case_of "a swallowed STOP in the form before a literal match" plain
      {goals = 10, closing_goals = 100, depth = 100} Concept_Search.no_closing ctxt0
      "m (pv (gx S))";
    (*The goal through values is the second goal.  Simplifying gval asks a third, which
      has no proof.  Only a failed search, not a refused goal, lets numeral comparison win.*)
    let
      val goal = "m (gv (gval (Suc (Suc 0))))";
      val ctxt = put_simpset HOL_basic_ss ctxt0;
      val conditional = Simplifier.add_simp @{thm gval_eq} ctxt;
      val solver = conditional |> Config.put Concept_Fact.solver_in_simp true
        |> Simplifier.add_unsafe_solver (Concept_Fact.concept_fact_solver {instantiate = true});
      fun value label n c =
        case_of label plain {goals = n, closing_goals = 100, depth = 100} full c goal;
    in
      value "numeral comparison alone" 2 ctxt;
      value "a refused goal in a value argument" 2 solver;
      value "a failed search in a value argument" 3 solver;
      value "a swallowed STOP in a value argument" 2
        (Simplifier.add_proc \<^simproc>\<open>gb_lossy\<close> conditional)
    end;
    (*the goal is counted before it is given its form: the chain of searches that the form of
      m (gt (gy S)) starts, each for the same goal, ends at the bound of the call, whatever the
      depth bound*)
    GBT.t_deepest := 0;
    case_of "a goal whose form needs the goal itself" plain
      {goals = 20, closing_goals = 100, depth = 1000} Concept_Search.no_closing ctxt0
      "m (gt (gy S))";
    GBT.out ("  the procedure on m (gt _): greatest nesting " ^ string_of_int (! GBT.t_deepest));
    (*a closing that reaches its bound on goals leaves nothing in the table of the call: the
      search inside it had proved m (nb S), and the premise m (nb S) of rc_m is solved by a
      derivation of its own*)
    (let
      val ctxt =
        bounded {goals = 1000, closing_goals = 100, depth = 100}
          (p1 |> Simplifier.add_simp @{thm rc_cond});
      val _ = GBT.reset ();
      val r =
        Timeout.apply (Time.fromSeconds 20)
          (Concept_Search.search {max_distance = NONE, closing = full} ctxt)
          (S.goal ctxt "m (rc S)");
    in GBT.out ("a closing that reached its bound on goals after a search inside: " ^ S.result ctxt r) end);
    (*under concept_fact_trace a condition whose closing reached its bound on goals is named*)
    (let
      val ctxt =
        bounded {goals = 1000, closing_goals = 100, depth = 12} p1
        |> Config.put Concept_Type.trace true;
      val messages =
        S.traced (fn () =>
          ignore (Concept_Search.search {max_distance = NONE, closing = full} ctxt
            (S.goal ctxt "m (pc a)")));
    in
      GBT.out ("the trace of P1 doubled: " ^
        space_implode " ;; "
          (map (translate_string (fn "\n" => " " | c => c))
            (filter (String.isPrefix "the simplification of a condition stopped") messages)))
    end);
    (*a theorem of a closing is taken wherever its subgoal comes again: ccond S is closed at
      the step of ca_m, by one search of the stand-in, and not closed again at the step of
      cb_m, one goal below*)
    case_of "a condition closed at one goal and met again at the next" counting
      {goals = 1000, closing_goals = 100, depth = 100} full
      (ctxt0 |> Simplifier.add_simp @{thm cc_cond} |> standin) "m (ca S)";
    (*a search inside another one gives no value once a counter of goals around it has run
      out, wherever that happens: also while it closes the condition that joins its own
      solutions.  P1 doubled at the depth bound 4, the conditions of the simp rules searched
      with conditions; under every bound of a closing and under every bound of the call*)
    (let
      val p1' =
        ctxt0 |> Simplifier.add_simp @{thm pp_m} |> Simplifier.add_simp @{thm pq_m}
        |> Simplifier.add_proc \<^simproc>\<open>gb_cond\<close>;
      val _ = GBT.early := 0;
      fun run bounds =
        ignore
          (Timeout.apply (Time.fromSeconds 20)
            (Concept_Search.search {max_distance = NONE, closing = full} (bounded bounds p1'))
            (S.goal p1' "m (pc a)"));
      val _ = List.app (fn n => run {goals = huge, closing_goals = n, depth = 4}) (1 upto 60);
      val _ = List.app (fn n => run {goals = n, closing_goals = huge, depth = 4}) (1 upto 60);
    in
      GBT.out ("searches inside that gave a value after a counter around them had run out: " ^
        string_of_int (! GBT.early))
    end);
    (*closing_rewrite takes its bound from the option on the steps of a closing: the 208 steps
      of distinct [1 .. 8] fit 400, and not 150*)
    (let
      val closing = Concept_Type.closing_simpset ctxt0 (Simplifier.simpset_of ctxt0);
      fun rewritten n =
        is_some
          (Concept_Type.closing_rewrite
            (Config.put Concept_Type.condition_solver_step_limit n ctxt0) closing
            \<^cprop>\<open>distinct [1::nat, 2, 3, 4, 5, 6, 7, 8]\<close>);
    in
      GBT.out ("closing_rewrite on distinct [1 .. 8], the option at 400 and at 150: " ^
        Bool.toString (rewritten 400) ^ ", " ^ Bool.toString (rewritten 150))
    end);
    (*a closing decides from its counter where the STOP was lost below it: the stand-in that
      loses what its search raises gives the solver nothing, the solver ends by itself, and
      the run still reached its bound on goals*)
    (let
      val ctxt =
        bounded {goals = 1000, closing_goals = 100, depth = 12}
          (ctxt0 |> Simplifier.add_simp @{thm pp_m} |> Simplifier.add_simp @{thm pq_m}
            |> Simplifier.add_proc \<^simproc>\<open>gb_lossy\<close>)
        |> Config.put Concept_Type.trace true;
      val _ = GBT.reset ();
      val messages =
        S.traced (fn () =>
          ignore (Concept_Search.search {max_distance = NONE, closing = full} ctxt
            (S.goal ctxt "m (pc a)")));
    in
      GBT.out ("the trace of P1 doubled where the stand-in loses the STOP: " ^
        space_implode " ;; "
          (map (translate_string (fn "\n" => " " | c => c))
            (filter (String.isPrefix "the simplification of a condition stopped") messages)))
    end);
    (*a closing that a give-up ended has reached no bound: dd_m of Closing_Level_Test, whose
      condition dcond S needs the goal m (dd S) itself by dd_cond; the condition is left, and
      the trace names no bound for it*)
    (let
      val ctxt =
        bounded {goals = 1000, closing_goals = 100, depth = 100}
          (ctxt0 |> Simplifier.add_simp @{thm dd_cond} |> standin)
        |> Config.put Concept_Type.trace true;
      val _ = GBT.reset ();
      val (r, messages) =
        S.captured (fn () =>
          Concept_Search.search {max_distance = NONE, closing = full} ctxt
            (S.goal ctxt "m (dd S)"));
      val stopped =
        filter (String.isPrefix "the simplification of a condition stopped") messages;
    in
      GBT.out ("a closing that a give-up ended: " ^ shown ctxt r ^ "; lines of the trace on a bound: " ^
        string_of_int (length stopped))
    end);
    (*the same call again gives the same, and tells the same goals*)
    case_of "two rules without conditions, 100 goals, again" plain
      {goals = 100, closing_goals = 100, depth = 100} Concept_Search.no_closing ctxt0 "m (gs S)";
    GBT.out ("four calls side by side: " ^
      commas (Par_List.map (fn _ =>
        (case
          Concept_Search.search_with_counts
            {max_distance = NONE, closing = Concept_Search.no_closing}
            (bounded {goals = 1000, closing_goals = 100, depth = 100} ctxt0)
            (S.goal ctxt0 "m (gl S)")
         of (r, {goals, ...}) => shown ctxt0 r ^ "; goals " ^ string_of_int goals)) [1, 2, 3, 4]));
    (*a call counts its goals on a counter of its own alone: a counter of goals that is open
      around it counts none of them and refuses none*)
    GBT.out ("a counter of goals around a call: " ^
      (case
        Goal_Count.counting 3 (fn ctxt =>
          Concept_Search.search_with_counts
            {max_distance = NONE, closing = Concept_Search.no_closing} ctxt
            (S.goal ctxt0 "m (gl S)"))
          (bounded {goals = 1000, closing_goals = 100, depth = 100} ctxt0)
       of
        (Exn.Res (r, {goals, ...}), n) =>
          shown ctxt0 r ^ "; goals " ^ string_of_int goals ^ "; the counter around counted " ^
          string_of_int n
      | (Exn.Exn exn, n) =>
          "RAISED " ^ General.exnName exn ^ "; the counter around counted " ^ string_of_int n))
  end;

(*The cases of the limit on the searches around a search.  The stand-in is called by the
  closings of a search: its call at the nesting d starts a search with d searches around it.  So
  under the limit n its greatest nesting is n + 1 where the limit ends the nesting, and the
  search of that call is not made*)
fun run_nesting ctxt0 =
  let
    val limited = Config.put Concept_Search.max_nesting_depth;
    val ctxt = bounded {goals = 1000, closing_goals = 100, depth = 100} ctxt0;
    val standin = Simplifier.add_proc \<^simproc>\<open>gb_fact\<close>;
    val p1 = ctxt |> Simplifier.add_simp @{thm pp_m} |> Simplifier.add_simp @{thm pq_m} |> standin;
    val in_simp =
      bounded {goals = 1000, closing_goals = 1000, depth = 100} ctxt0
      |> Config.put Concept_Fact.solver_in_simp true;
    val nq = in_simp |> Simplifier.add_simp @{thm nq_cond};
    val nx = in_simp |> Simplifier.add_simp @{thm nx_mem};
    val dn = ctxt |> Simplifier.add_simp @{thm dn_cond} |> standin;
    val ca = ctxt |> Simplifier.add_simp @{thm cc_cond} |> standin;
    val dn1 = "m (dn S)";
    val dn2 = "m (dn (dn S))";
    val dn3 = "m (dn (dn (dn S)))";
    val dn4 = "m (dn (dn (dn (dn S))))";

    (*the closing has no bound on steps, so that its steps count on a counter around the search*)
    fun searching closing s c =
      shown c
        (Concept_Search.search {max_distance = NONE, closing = closing} c (S.goal c s));
    val search = searching (Concept_Search.simplifier NONE);
    fun by tac s c =
      (case SINGLE (tac c 1) (Goal.init (Thm.cterm_of c (S.goal c s))) of
        SOME st => if Thm.no_prems st then "proved" else "left"
      | NONE => "failed");
    val simp = by asm_full_simp_tac;
    val method =
      by (Concept_Fact.concept_fact_tac
        {instantiate = true, conditions = true, max_distance = NONE, warn_goal_limit = true});

    (*f under the limit n, with the cache and without: what it gives, the goals told, the
      simplifier steps and the greatest nesting of the stand-in are the same*)
    fun case_at label {count} f c n =
      let
        fun run cached =
          let
            val _ = GBT.reset ();
            val goals = Unsynchronized.ref 0;
            val (c', steps) =
              limited n c |> Config.put Concept_Search.cache_for_tests cached
              |> Concept_Search.count_goals_for_tests goals |> Simp_Steps.meter;
            val result = Timeout.apply (Time.fromSeconds 20) f c';
          in (result, ! goals, steps (), GBT.deepest ()) end;
        val seen as (result, goals, _, deepest) = run true;
      in
        GBT.out (label ^ ", the nesting limit " ^ string_of_int n ^ ": " ^ result ^ "; goals " ^
          string_of_int goals ^
          (if count then "; the stand-in: greatest nesting " ^ string_of_int deepest else "") ^
          (if seen = run false then "" else "; OTHERWISE WITHOUT THE CACHE"))
      end;

    (*the searches made for each of the goals, asked one after the other in one table: what they
      give is what they give without the cache*)
    fun records n goals =
      let
        val made = Unsynchronized.ref 0;
        val c = limited n dn |> Concept_Search.count_made_for_tests made;
        fun asked c' s = (made := 0; (search s c', ! made));
        val seen =
          #1 (Concept.with_concept_cache (fn c' => fn () => (map (asked c') goals, c')) c ());
        val uncached = Config.put Concept_Search.cache_for_tests false c;
        val alone = map (fn s => search s uncached) goals;
      in
        GBT.out ("one table, the nesting limit " ^ string_of_int n ^ ": " ^
          commas (map2 (fn s => fn (r, k) => s ^ " " ^ r ^ ", searches made " ^ string_of_int k)
            goals seen) ^
          (if map #1 seen = alone then "" else "; OTHERWISE WITHOUT THE CACHE"))
      end;

    (*the lines that f traces on a search that was not made*)
    val with_trace = Config.put Concept_Type.trace true;
    fun said label {count} f c =
      let
        val _ = GBT.reset ();
        val lines =
          filter (String.isSubstring "a search was not made")
            (S.traced (fn () => ignore (Timeout.apply (Time.fromSeconds 20) f c)));
      in
        GBT.out ("the trace, " ^ label ^
          (if count then ", calls of the stand-in " ^ string_of_int (GBT.calls ()) else "") ^
          ": " ^ (if null lines then "none" else space_implode " ;; " lines))
      end;
  in
    (*two nestings without end, which the depth bound ends where the nesting limit is out of
      reach.  In the first one the closings of the top goal ask for m (pc (pf a)) five times:
      twice for each of its two conditions, and once for the condition that joins them, since
      one run of the simplifier asks once for a condition that it meets twice.  Each search of
      the second one tells one goal: the outermost one and the n inside it that the limit n
      allows*)
    List.app (case_at "P1 doubled" counting (search "m (pc a)") p1) [0, 1, 2, 4, 32, 1000];
    List.app (case_at "a condition without end, by simp" plain
      (simp "nqcond S") nq) [0, 1, 2, 4, 32, 1000];
    (*no search where the condition has a variable of its own: nothing nests*)
    case_at "a condition with a variable of its own, by simp" plain
      (simp "x \<in> A \<Longrightarrow> x \<in> m.carrier S") nx 32;
    (*a search that the making of a form starts counts too: under the limit 0 that of gb_kc is not
      made, the goal is its own form, and pv_m proves it*)
    List.app (case_at "a search while a form is made" plain
      (searching Concept_Search.no_closing "m (pv (gx S))") ctxt) [1, 0];
    (*a proof under the limit that it needs, and one below: there the condition stays open*)
    List.app (case_at "a proof that nests once" counting (search "m (ca S)") ca) [1, 0];
    List.app (case_at "a proof that nests three times" counting (search dn3) dn) [3, 2];
    (*The record of the search for m (dn S) that the first goal makes has one search around it
      and one inside it.  The second goal asks for it with two around: under the limit 3 it is
      given, under the limit 2 it does not fit there and the search is made.  What did not fit
      is given with as many searches around, as to the same goal again, and not with fewer.
      The record of the search for m (dn (dn S)) that the second goal makes has two inside it,
      the innermost one by the record given in it: the third goal asks for it with two around,
      where it does not fit under the limit 3*)
    records 3 [dn2, dn3, dn4];
    records 2 [dn2, dn3];
    records 2 [dn3, dn3, dn2, dn1];
    (*the line of the trace: once in a call, however many searches were not made, here 20 and 10;
      whatever made the call.  By simp the goal is the condition m (nq (gh S)) of nq_cond*)
    said "P1 doubled, the nesting limit 2" counting (search "m (pc a)") (with_trace (limited 2 p1));
    said "P1 doubled, the nesting limit 1" counting (search "m (pc a)") (with_trace (limited 1 p1));
    said "by simp" plain (simp "nqcond S") (with_trace nq);
    said "by the method" plain (method "m (nq S)") (with_trace nq);
    said "by the attribute" plain
      (fn c => Concept_Fact.prove_proposition c ("m (nq S)", Position.none)) (with_trace nq);
    (*what the cache holds from a call without the trace is not given to one with it*)
    said "P1 doubled, the nesting limit 2, after the same call without the trace" plain
      (fn c =>
        #1 (Concept.with_concept_cache (fn c' => fn () =>
          ((search "m (pc a)" c', search "m (pc a)" (with_trace c')), c')) c ()))
      (limited 2 p1);
    (*no line where every search was made, nor where the depth bound alone ended the nesting*)
    said "a proof that nests three times, the nesting limit 3" counting (search dn3)
      (with_trace (limited 3 dn));
    said "P1 doubled, the depth bound 4" counting (search "m (pc a)")
      (with_trace (Config.put Concept_Search.max_search_distance 4 p1))
  end;

(*what the cases gave, line by line: a line that differs fails the theory*)
val expected =
   ["two rules without conditions, 100 goals: stopped; goals 101",
    "two rules without conditions, a search without conditions: none",
    "a loop and a rule with a condition, the depth bound 100: found, conditions [gcond S]; goals 51",
    "a loop and a rule with a condition, the depth bound out of reach: stopped; goals 1001",
    "P1 doubled, the bound of the call alone, the depth bound 11: stopped; goals 201; the stand-in: calls 26, greatest nesting 12",
    "P1 doubled, the depth bound 11: found, conditions [pq (pf a) \<or> pp (pf a)]; goals 506; the stand-in: calls 57, greatest nesting 12",
    "P1 doubled, the depth bound 99: found, conditions [pq (pf a) \<or> pp (pf a)]; goals 506; the stand-in: calls 177, greatest nesting 33",
    "P1 doubled, a closing without a bound on steps, the depth bound 99: found, conditions [pq (pf a) \<or> pp (pf a)]; goals 506; the stand-in: calls 177, greatest nesting 33",
    "P1 doubled, the searches inside started under other bounds: found, conditions [pq (pf a) \<or> pp (pf a)]; goals 506; the stand-in: calls 177, greatest nesting 33",
    "a rule whose closing runs away beside one that proves the goal: found, conditions []; goals 103; the stand-in: calls 45, greatest nesting 33",
    "P1 doubled at the depth bound 4, under every bound of the call from 0 to 150: a value each time, stopped or cut short exactly where the goals pass the bound",
    "a STOP that a procedure swallows while a condition is read: found, cut short, conditions [gcond (gx S)]; goals 11",
    "a STOP that a procedure swallows, then no rule: stopped; goals 11",
    "a swallowed STOP in the form before a literal match: stopped; goals 11",
    "numeral comparison alone: found, conditions []; goals 2",
    "a refused goal in a value argument: stopped; goals 3",
    "a failed search in a value argument: found, conditions []; goals 3",
    "a swallowed STOP in a value argument: stopped; goals 3",
    "a goal whose form needs the goal itself: stopped; goals 21",
    "  the procedure on m (gt _): greatest nesting 20",
    "a closing that reached its bound on goals after a search inside: found: m (rc S) by rc_m [cond rccond S, (m (nb S) by nb_m)]; conditions [rccond S]",
    "the trace of P1 doubled: the simplification of a condition stopped: it reached its bound of 100 goals   simplifying: pq (pf a) ;; the simplification of a condition stopped: it reached its bound of 100 goals   simplifying: pp (pf a) ;; the simplification of a condition stopped: it reached its bound of 100 goals   simplifying: pq (pf a) \<or> pp (pf a)",
    "a condition closed at one goal and met again at the next: found, conditions []; goals 3; the stand-in: calls 1, greatest nesting 1",
    "searches inside that gave a value after a counter around them had run out: 0",
    "closing_rewrite on distinct [1 .. 8], the option at 400 and at 150: true, false",
    "the trace of P1 doubled where the stand-in loses the STOP: the simplification of a condition stopped: it reached its bound of 100 goals   simplifying: pq (pf a) ;; the simplification of a condition stopped: it reached its bound of 100 goals   simplifying: pp (pf a) ;; the simplification of a condition stopped: it reached its bound of 100 goals   simplifying: pq (pf a) \<or> pp (pf a)",
    "a closing that a give-up ended: found, conditions [dcond S]; lines of the trace on a bound: 0",
    "two rules without conditions, 100 goals, again: stopped; goals 101",
    "four calls side by side: found, conditions [gcond S]; goals 51, found, conditions [gcond S]; goals 51, found, conditions [gcond S]; goals 51, found, conditions [gcond S]; goals 51",
    "a counter of goals around a call: found, conditions [gcond S]; goals 51; the counter around counted 0",
    "P1 doubled, the nesting limit 0: found, conditions [pq (pf a) \<or> pp (pf a)]; goals 1; the stand-in: greatest nesting 1",
    "P1 doubled, the nesting limit 1: found, conditions [pq (pf a) \<or> pp (pf a)]; goals 6; the stand-in: greatest nesting 2",
    "P1 doubled, the nesting limit 2: found, conditions [pq (pf a) \<or> pp (pf a)]; goals 16; the stand-in: greatest nesting 3",
    "P1 doubled, the nesting limit 4: found, conditions [pq (pf a) \<or> pp (pf a)]; goals 76; the stand-in: greatest nesting 5",
    "P1 doubled, the nesting limit 32: found, conditions [pq (pf a) \<or> pp (pf a)]; goals 506; the stand-in: greatest nesting 33",
    "P1 doubled, the nesting limit 1000: found, conditions [pq (pf a) \<or> pp (pf a)]; goals 506; the stand-in: greatest nesting 101",
    "a condition without end, by simp, the nesting limit 0: left; goals 1",
    "a condition without end, by simp, the nesting limit 1: left; goals 2",
    "a condition without end, by simp, the nesting limit 2: left; goals 3",
    "a condition without end, by simp, the nesting limit 4: left; goals 5",
    "a condition without end, by simp, the nesting limit 32: left; goals 33",
    "a condition without end, by simp, the nesting limit 1000: left; goals 101",
    "a condition with a variable of its own, by simp, the nesting limit 32: left; goals 0",
    "a search while a form is made, the nesting limit 1: stopped; goals 1001",
    "a search while a form is made, the nesting limit 0: found, conditions []; goals 1",
    "a proof that nests once, the nesting limit 1: found, conditions []; goals 3; the stand-in: greatest nesting 1",
    "a proof that nests once, the nesting limit 0: found, conditions [ccond S]; goals 2; the stand-in: greatest nesting 1",
    "a proof that nests three times, the nesting limit 3: found, conditions []; goals 4; the stand-in: greatest nesting 3",
    "a proof that nests three times, the nesting limit 2: found, conditions [dncond (dn (dn S))]; goals 5; the stand-in: greatest nesting 3",
    "one table, the nesting limit 3: m (dn (dn S)) found, conditions [], searches made 3, m (dn (dn (dn S))) found, conditions [], searches made 2, m (dn (dn (dn (dn S)))) found, conditions [dncond (dn (dn (dn S)))], searches made 5",
    "one table, the nesting limit 2: m (dn (dn S)) found, conditions [], searches made 3, m (dn (dn (dn S))) found, conditions [dncond (dn (dn S))], searches made 4",
    "one table, the nesting limit 2: m (dn (dn (dn S))) found, conditions [dncond (dn (dn S))], searches made 4, m (dn (dn (dn S))) found, conditions [dncond (dn (dn S))], searches made 0, m (dn (dn S)) found, conditions [], searches made 3, m (dn S) found, conditions [], searches made 1",
    "the trace, P1 doubled, the nesting limit 2, calls of the stand-in 35: concept_fact: in the search for the goal \"m (pc a)\", a search was not made: it would have had more than 2 searches around it",
    "the trace, P1 doubled, the nesting limit 1, calls of the stand-in 15: concept_fact: in the search for the goal \"m (pc a)\", a search was not made: it would have had more than 1 search around it",
    "the trace, by simp: concept_fact: in the search for the goal \"m (nq (gh S))\", a search was not made: it would have had more than 32 searches around it",
    "the trace, by the method: concept_fact: in the search for the goal \"m (nq S)\", a search was not made: it would have had more than 32 searches around it",
    "the trace, by the attribute: concept_fact: in the search for the goal \"m (nq S)\", a search was not made: it would have had more than 32 searches around it",
    "the trace, P1 doubled, the nesting limit 2, after the same call without the trace: concept_fact: in the search for the goal \"m (pc a)\", a search was not made: it would have had more than 2 searches around it",
    "the trace, a proof that nests three times, the nesting limit 3, calls of the stand-in 3: none",
    "the trace, P1 doubled, the depth bound 4, calls of the stand-in 155: none"];

fun check () =
  let
    val seen = rev (! GBT.lines);
    val bad =
      map_filter (fn (e, l) => if e = l then NONE else SOME ("expected: " ^ e ^ "\nseen:     " ^ l))
        (ListPair.zip (expected, seen));
  in
    if length seen <> length expected then
      error ("Goal_Bound_Test: " ^ string_of_int (length seen) ^ " lines for " ^
        string_of_int (length expected))
    else if null bad then ()
    else error (cat_lines ("Goal_Bound_Test:" :: bad))
  end;

end
\<close>

lemma
  fixes S a :: "'a m" and A :: "'a set" and x :: 'a
  assumes s [concept_intro]: "m S"
  shows True
proof -
  ML_val \<open>
    (GBT_Cases.run_all \<^context>; GBT_Cases.run_nesting \<^context>; GBT_Cases.check ())
  \<close>
  show ?thesis ..
qed

end
