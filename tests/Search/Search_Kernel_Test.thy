theory Search_Kernel_Test
  imports Concept.Concept
begin

text \<open>The kernel of the search against a model of it: random rule sets with the results that
  the model gives (search_vectors.txt, made by scripts outside the package).\<close>

ML \<open>
structure V =
struct
  structure K = Concept_Search_Kernel;

  val int = the o Int.fromString;

  (*no goal stands under a wrapper; conditions are the same when they are equal*)
  fun reading trivial : (int, unit, int) K.reading =
    {wrapper = K NONE, trivial = trivial, same = op =, at_wrapper = fn (_, (_, l)) => SOME l};

  (*the search on a problem whose goals and conditions take no search of their own, from the
    top goal 0; within a minute, so that a search that does not end fails its case*)
  fun search {key, steps, simplify, reading}
      {max_search_distance, max_leaps, max_solution_number, unconditional} top =
    Timeout.apply (Time.fromSeconds 60)
      (K.search
       {key = K key, steps = K steps, simplify = K simplify, as_written = I, reading = reading,
        solved = K (K ()), judged = K (), trace = false, unconditional = K unconditional}
       {max_search_distance = max_search_distance, max_leaps = max_leaps,
        max_solution_number = max_solution_number}) {goal = top, dist = 0, steps = 0};

  (*sets of conditions, as sorted lists*)
  fun part (s, t) = subset (op =) (s, t);
  fun absorb sets =
    distinct (op =) sets
    |> (fn sets => filter_out (fn s => exists (fn t => part (t, s) andalso t <> s) sets) sets);
  fun products xs ys =
    absorb (maps (fn x => map (fn y => sort_distinct int_ord (x @ y)) ys) xs);
  (*the minimal sets of conditions under which a conjunction holds*)
  fun dnf conj =
    let
      fun options (K.Cond c) = [[c]]
        | options (K.Or bs) = absorb (maps dnf bs)
        | options (K.Under (_, l)) = options l;
    in fold (products o options) conj [[]] end;
  (*the goal of number n in a derivation, with its solutions*)
  fun goal_at ({goals, ...}: ('g, 'r, 's) K.derivation) n = the (Inttab.lookup goals n);
  (*the same sets of a derivation, read off as it stands*)
  fun dnf_derivation (derivation as {top, ...}) =
    let
      fun sets n =
        absorb (maps (fn {premises, ...} =>
          fold (fn K.Subgoal (_, m) => products (sets m) | K.Condition c => products [[c]])
            premises [[]]) (#solutions (goal_at derivation n)));
    in sets top end;
  fun show sets =
    space_implode ";"
      (sort_strings (map (fn [] => "T" | s => space_implode "," (map string_of_int s)) sets));

  (*a line of search_vectors.txt: the bounds, the problem, what the model finds under each
    limit on the number of solutions (0: no limit)*)
  fun parse line =
    let
      val bounds :: rules :: expected = space_explode "|" line;
      val [max_depth, max_leaps] = map int (space_explode " " bounds);
      val steps =
        space_explode ";" rules |> map_index (fn (i, rule) =>
          let
            (*conditional: the number of the condition, or - for none*)
            val [head, conditional, leap, premises] = space_explode "," rule;
            val premises' =
              if premises = "" then []
              else
                space_explode "." premises |> map (fn premise =>
                  let val [goal, keeps] = space_explode ":" premise
                  in (int goal, keeps = "1") end);
          in
            (int head,
              {rule = i,
               premises =
                (if conditional = "-" then [] else [K.Condition (int conditional)]) @
                  map K.Subgoal premises',
               leap = int leap, tried = NONE, after_unconditional = false})
          end);
      val problem =
        {key = I, steps = fn goal => map #2 (filter (fn (head, _) => head = goal) steps),
         simplify = I, reading = reading (K false)};
      fun limits n =
        {max_search_distance = max_depth, max_leaps = max_leaps,
         max_solution_number = if n = 0 then 1000000000 else n,
         unconditional = false};
    in (problem, limits, expected, steps) end;

  (*a derivation is a proof of the goal 0 by the steps: every solution is a step on its goal,
    with the premises of the step in their order; the number of a premise is one of its goal,
    below that of the goal of the step.  It has no goal that the top goal does not need*)
  fun proof_by steps (derivation as {top, goals}) =
    let
      fun step_on (n, goal) {rule, premises} =
        let val (head, step: (int, int, int) K.step) = nth steps rule in
          head = goal andalso
          map (fn K.Subgoal (g, _) => K.Subgoal g | K.Condition c => K.Condition c) premises =
          map (fn K.Subgoal (g, _) => K.Subgoal g | K.Condition c => K.Condition c)
            (#premises step) andalso
          premises |> forall
            (fn K.Subgoal (g, m) => m < n andalso #goal (goal_at derivation m) = g
              | K.Condition _ => true)
        end;
      val needed =
        K.fold_premises (fn K.Subgoal (_, n) => insert (op =) n | K.Condition _ => I)
          derivation [top];
    in
      #goal (goal_at derivation top) = 0 andalso
      goals |> Inttab.forall (fn (n, {goal, solutions}) => forall (step_on (n, goal)) solutions)
        andalso eq_set (op =) (Inttab.keys goals, needed)
    end;

  (*under each limit: the distance, the number of solutions and the minimal sets of conditions
    of the model.  Always: the derivation is a proof by the steps, and the conditions are those
    that the derivation leaves*)
  fun check (n, line) =
    let
      val (problem, limits, expected, steps) = parse line;
      fun fail what = error ("line " ^ string_of_int (n + 1) ^ ": " ^ what);
      fun found m =
        (case search problem (limits m) 0 of
          K.Failed (K.No_Plan _) => "fail"
        | K.Failed K.Stopped => fail "stopped"
        | K.Found {derivation, conditions, distance, count, cut_short} =>
            if not (proof_by steps derivation) then fail "the derivation is no proof"
            else if show (dnf conditions) <> show (dnf_derivation derivation)
            then fail "the conditions differ from the derivation"
            else if K.conditions (#reading problem) derivation <> conditions
            then fail "the conditions are not those that the derivation leaves"
            else if cut_short then fail "cut short"
            else
              space_implode " "
                [string_of_int distance, string_of_int m, string_of_int count,
                 show (dnf conditions)]);
      fun under distance run =
        let val m = int (hd (space_explode " " run)) in
          if found m = distance ^ " " ^ run then ()
          else fail ("under the limit " ^ string_of_int m ^ " found " ^ found m)
        end;
    in
      (case expected of
        ["fail"] => if found 0 = "fail" then () else fail ("found " ^ found 0)
      | distance :: runs => List.app (under distance) runs)
    end;
end
\<close>

ML \<open>
  val lines =
    File.read_lines (Path.append (Resources.master_directory \<^theory>)
      (Path.basic "search_vectors.txt"));
  val _ = @{assert} (length lines = 2145);
  (*every line that the kernel and the model read differently goes to kernel_disagreements.out,
    with the conditions of the kernel under no limit*)
  local
    structure K = Concept_Search_Kernel;
    fun conj ls = space_implode " & " (map lit ls)
    and lit (K.Cond c) = "c" ^ string_of_int c
      | lit (K.Or bs) = "(" ^ space_implode " | " (map conj bs) ^ ")"
      | lit (K.Under (_, l)) = lit l;
    val out =
      Path.append (Resources.master_directory \<^theory>) (Path.basic "kernel_disagreements.out");
    val _ = File.write out "";
    val bad = Unsynchronized.ref 0;
  in
  val _ = map_index I lines |> List.app (fn (n, line) =>
    V.check (n, line) handle ERROR msg =>
      let
        val (problem, limits, _, _) = V.parse line;
        val kernel =
          (case V.search problem (limits 0) 0 of
            K.Found {conditions, count, distance, ...} =>
              string_of_int distance ^ ", count " ^ string_of_int count ^ ": " ^ conj conditions
          | _ => "fail");
      in
        Unsynchronized.inc bad;
        File.append out (msg ^ "\n  model:  " ^ space_implode "|" (drop 2 (space_explode "|" line)) ^
          "\n  kernel: " ^ kernel ^ "\n")
      end);
  val _ = if ! bad = 0 then () else error (string_of_int (! bad) ^ " lines differ from the model");
  end;
\<close>

text \<open>Work that leaves the result as it is shows in the goals that are expanded, in their
  order: the problem is asked for the steps of a goal once each time.  Steps are written (goal,
  rule, conditions, leap, goals of the premises); the conditions stand before the goals\<close>
ML \<open>
  structure K = Concept_Search_Kernel;
  fun premises conds goals = map K.Condition conds @ map K.Subgoal goals;
  val expanded = Unsynchronized.ref ([]: int list);
  fun run_within max_search_distance steps =
    (expanded := [];
     V.search
      {key = I,
       steps = fn goal =>
        (Unsynchronized.change expanded (cons goal);
         steps |> map_filter (fn (head, rule, conds, leap, goals) =>
          if head = goal then SOME {rule = rule, premises = premises conds goals, leap = leap, tried = NONE,
                                    after_unconditional = false}
          else NONE)),
       simplify = I, reading = V.reading (K false)}
      {max_search_distance = max_search_distance, max_leaps = 20, max_solution_number = 10,
       unconditional = false} 0);
  fun run steps = run_within 100 steps;
  fun found (K.Found {distance, conditions, cut_short, ...}) =
        SOME (distance, V.show (V.dnf conditions), cut_short)
    | found (K.Failed _) = NONE;
  fun expansions () = rev (! expanded);

  (*a goal is not entered again while it is being solved below on the same branch: the rules
    that turn goal 0 into goal 1 and back give one expansion of each, and the rule with the
    condition 2 closes goal 0.  That solution leaves a condition, so the search goes on for
    solutions that tie with it: goal 0, now solved, is entered once more, at the distance 2 below
    goal 1; there goal 1 is still being solved on the branch, and the search ends*)
  val _ = @{assert} (found (run
    [(0, 0, [], 1, [(1, false)]), (1, 1, [], 1, [(0, false)]),
     (0, 2, [2], 0, [])]) = SOME (0, "2", false));
  val _ = @{assert} (expansions () = [0, 1, 0]);

  (*a first solution that leaves no condition ends the search: rule 0 closes goal 0 with nothing
    left, and the branch of rule 1, which leaves the condition 5 at the same distance and comes
    after it in the queue, is not worked on: its goal 1 is not expanded*)
  val _ = @{assert} (found (run
    [(0, 0, [], 0, []), (0, 1, [5], 0, [(1, false)]), (1, 2, [], 0, [])]) =
    SOME (0, "T", false));
  val _ = @{assert} (expansions () = [0]);

  (*A solution that contains an admitted solution of its goal is not looked for.  Goal 0 has three
    rules that leave the condition 1: one without premises, and two over the goals 1 and 2,
    which have the same three rules over the goals 3 to 6.  ends_first: the rule without
    premises is the first of each goal*)
  fun family ends_first =
    let
      fun rules goal rule goals =
        let
          val ends = (goal, rule, [1], 0, []);
          val goes = map_index (fn (i, g) => (goal, rule + 1 + i, [1], 0, [(g, false)])) goals;
        in if ends_first then ends :: goes else goes @ [ends] end;
    in
      rules 0 0 [1, 2] @ rules 1 3 [3, 4] @ rules 2 6 [5, 6] @
      rules 3 9 [] @ rules 4 10 [] @ rules 5 11 [] @ rules 6 12 []
    end;
  (*the rule without premises solves goal 0 first; the branches of the other two can only end
    in solutions of goal 0 that ask for the condition 1 and more: they are dropped before
    their goals are told*)
  val _ = @{assert} (found (run (family true)) = SOME (0, "1", false));
  val _ = @{assert} (expansions () = [0]);
  (*with that rule last, the goals 1 and 2 are entered before goal 0 is solved.  Once it is,
    the branches inside them are set aside, being the ones that solve these goals; the rule
    without premises solves each of the two, they come back, and are dropped there: the goals
    3 to 6 are not entered*)
  val _ = @{assert} (found (run (family false)) = SOME (0, "1", false));
  val _ = @{assert} (expansions () = [0, 1, 2]);

  (*a goal solved without conditions is not solved again at another distance: goal 3 is needed
    at the distances 0 and 1, and is expanded once*)
  val _ = @{assert} (found (run
    [(0, 0, [], 0, [(1, false), (2, false)]), (1, 1, [], 0, [(3, false)]),
     (2, 2, [], 1, [(3, false)]), (3, 3, [], 0, [])]) = SOME (0, "T", false));
  val _ = @{assert} (expansions () = [0, 1, 3, 2]);

  (*once a solution of distance 1 is there, a branch of distance 2 is not worked on: its goal 1
    is not expanded*)
  val _ = @{assert} (found (run
    [(0, 0, [0], 1, []), (0, 1, [1], 2, [(1, false)]), (1, 2, [], 0, [])]) =
    SOME (1, "0", false));
  val _ = @{assert} (expansions () = [0]);

  (*A disjunction that a disjunction beside it implies is dropped: the goals 1 and 2 leave
    1 or 2, and 1 or 2 or 3; each branch of the first has a branch of the second*)
  val implied =
    run [(0, 0, [], 0, [(1, false), (2, false)]),
      (1, 1, [1], 0, []), (1, 2, [2], 0, []),
      (2, 3, [1], 0, []), (2, 4, [2], 0, []), (2, 5, [3], 0, [])];
  val _ =
    @{assert}
      (case implied of
        K.Found {conditions = [K.Or [[K.Cond 1], [K.Cond 2]]], count = 2, ...} => true
      | _ => false);
  (*the other way round the larger one comes first in the order of the premises; the result is
    the same*)
  val implied' =
    run [(0, 0, [], 0, [(2, false), (1, false)]),
      (1, 1, [1], 0, []), (1, 2, [2], 0, []),
      (2, 3, [1], 0, []), (2, 4, [2], 0, []), (2, 5, [3], 0, [])];
  val _ =
    @{assert}
      (case implied' of
        K.Found {conditions = [K.Or [[K.Cond 1], [K.Cond 2]]], count = 2, ...} => true
      | _ => false);

  (*The search gives the result as it was last evaluated, without the solutions admitted without
    an evaluation that still say no more than another.  The rules of the solutions of the top
    goal in the derivation*)
  fun top_rules (K.Found {derivation, ...}) =
        map #rule (#solutions (V.goal_at derivation (#top derivation)))
    | top_rules (K.Failed _) = [];
  (*rule 1 reaches the condition 1 through goal 1: it says no more than rule 0, enters
    without the result being evaluated again, and is left out of what the search gives*)
  val c0 = [(0, 0, [1], 0, []), (0, 1, [], 0, [(1, false)]), (1, 2, [1], 0, [])];
  val r = run c0;
  val _ = @{assert} (found r = SOME (0, "1", false));
  val _ = @{assert} (expansions () = [0, 1] andalso top_rules r = [0]);
  (*the same, then rule 3, which leaves 2 and is evaluated after it: that evaluation leaves out
    rule 1, which still says no more than rule 0, so the derivation does not depend on rule 3*)
  val r =
    run (c0 @ [(0, 3, [2], 0, [(3, false)]), (3, 4, [], 0, [(4, false)]), (4, 5, [], 0, [])]);
  val _ = @{assert} (found r = SOME (0, "1;2", false));
  val _ = @{assert} (expansions () = [0, 1, 3, 4] andalso top_rules r = [0, 3]);
  (*the solutions admitted without an evaluation are checked again latest first: rule 4 under
    goal 3 is left out first, so that rule 0's conditions are followed down and rule 0 is left
    out too; checked earliest first, or not at all, the top keeps rules 1 and 0*)
  val r =
    run [(0, 0, [], 0, [(3, true), (1, false), (1, false)]), (0, 1, [1001], 0, []),
      (1, 2, [1001], 0, []), (1, 3, [1002], 0, [(1, true)]), (3, 4, [1001], 0, []),
      (3, 5, [], 0, [(1, false), (5, false)]), (5, 6, [1001], 0, [])];
  val _ = @{assert} (expansions () = [0, 3, 1, 5] andalso top_rules r = [1]);

  (*A limitation older than containment: the steps of a goal are made where it is first
    entered.  Rule 2 would solve goal 10 through goal 3 after rule 1 has solved it without
    conditions: its branch is dropped, so goal 3 is first entered by the way through the
    goals 4, 5 and 6 at 5 steps, where rule 8 is cut, and the top goal waits for it for good.
    Without rule 2 the search fails the same way without containment; within 6 it is found*)
  val depth =
    [(0, 0, [], 0, [(10, false), (1, false), (3, false)]),
     (10, 1, [], 0, []), (10, 2, [], 0, [(3, false)]),
     (1, 3, [], 0, [(20, false)]), (1, 4, [], 0, [(4, false)]),
     (4, 5, [], 0, [(5, false)]), (5, 6, [], 0, [(6, false)]), (6, 7, [], 0, [(3, false)]),
     (3, 8, [], 0, [(9, false)]), (9, 9, [1], 0, []),
     (20, 10, [], 0, [(21, false)]), (21, 11, [], 0, [(22, false)]),
     (22, 12, [], 0, [(23, false)]), (23, 13, [], 0, [])];
  val _ = @{assert} (found (run_within 5 depth) = NONE);
  val _ = @{assert} (expansions () = [0, 10, 1, 20, 4, 21, 5, 22, 6, 23, 3]);
  val _ = @{assert} (found (run_within 6 depth) = SOME (0, "1", false));
  val _ = @{assert} (expansions () = [0, 10, 1, 20, 4, 21, 5, 22, 6, 23, 3, 9]);
\<close>

text \<open>A step that leaves a condition is not taken where its leap reaches the limit on the
  effective distance.\<close>
ML \<open>
  val _ = @{assert} (case run [(0, 0, [7], 20, [])] of
    K.Failed (K.No_Plan _) => true | _ => false);

  (*nothing applies*)
  val _ = @{assert} (case run [(1, 0, [], 0, [])] of
    K.Failed (K.No_Plan _) => true | _ => false);

  (*a goal that two goals need, forty times one below the other: what is built for it is built
    once, and stands in the derivation once*)
  val diamonds =
    maps (fn i =>
      [(3 * i, 3 * i, []: int list, 0, [(3 * i + 1, false), (3 * i + 2, false)]),
       (3 * i + 1, 3 * i + 1, [], 0, [(3 * i + 3, false)]),
       (3 * i + 2, 3 * i + 2, [], 0, [(3 * i + 3, false)])]) (0 upto 39) @
    [(120, 120, [], 0, [])];
  val r = run diamonds;
  val _ = @{assert} (found r = SOME (0, "T", false));
  val _ = @{assert}
    (case r of K.Found {derivation, ...} => Inttab.size (#goals derivation) = 121 | _ => false);
\<close>

text \<open>Two goals that need each other, each with a condition of its own, both needed by the top goal:
  each stands twice in the derivation, once with both solutions and once below the other, where
  the solution that leads back is left out.\<close>
ML \<open>
  val _ = @{assert}
    (case
      run [(0, 0, [], 0, [(1, true), (2, true)]), (1, 1, [1], 0, []), (1, 2, [], 0, [(2, true)]),
        (2, 3, [2], 0, []), (2, 4, [], 0, [(1, true)])]
     of
      K.Found {derivation = {top, goals}, ...} =>
        top = 5 andalso
        Inttab.dest goals =
         [(1, {goal = 2, solutions = [{rule = 3, premises = [K.Condition 2]}]}),
          (2, {goal = 1, solutions =
            [{rule = 1, premises = [K.Condition 1]}, {rule = 2, premises = [K.Subgoal (2, 1)]}]}),
          (3, {goal = 1, solutions = [{rule = 1, premises = [K.Condition 1]}]}),
          (4, {goal = 2, solutions =
            [{rule = 3, premises = [K.Condition 2]}, {rule = 4, premises = [K.Subgoal (1, 3)]}]}),
          (5, {goal = 0, solutions =
            [{rule = 0, premises = [K.Subgoal (1, 2), K.Subgoal (2, 4)]}]})]
    | _ => false);
\<close>

text \<open>Two goals of one key are one entry of the table; in the derivation each premise is its
  own goal, with the number of what was made of the entry.  The second premise is closed by the
  entry of the first: without conditions (taken from the goals solved without conditions) and
  with one\<close>
ML \<open>
  fun premises_of conds =
    (case
      V.search
       {key = fn goal => goal mod 10,
        steps = fn goal =>
          if goal mod 10 = 0 then
            [{rule = 0, premises = premises [] [(1, false), (11, false)], leap = 0, tried = NONE,
              after_unconditional = false}]
          else [{rule = 1, premises = premises conds [], leap = 0, tried = NONE,
                 after_unconditional = false}],
        simplify = I, reading = V.reading (K false)}
       {max_search_distance = 100, max_leaps = 20, max_solution_number = 10,
        unconditional = false} 0
     of
      K.Found {derivation, ...} =>
        (case V.goal_at derivation (#top derivation) of
          {goal = 0, solutions = [{rule = 0, premises = [K.Subgoal (g, n), K.Subgoal (g', n')]}]} =>
            (@{assert} (n = n');
             @{assert}
              (#solutions (V.goal_at derivation n) = [{rule = 1, premises = premises conds []}]);
             [g, g'])
        | _ => [])
    | _ => []);
  val _ = @{assert} (premises_of [] = [1, 11]);
  val _ = @{assert} (premises_of [5] = [1, 11]);
\<close>

text \<open>The conditions of a solution are simplified once, and only when the solution is in the
  result or is judged for it.  Goal 1 has two solutions that tie, with the conditions 101 and
  102; the second is recorded before the top goal is solved.  Under the limit 1 it is never
  judged\<close>
ML \<open>
  fun simplified max_solution_number =
    let
      val calls = Unsynchronized.ref ([]: int list);
      val _ =
        V.search
         {key = I,
          steps =
            fn 0 => [{rule = 0, premises = premises [] [(1, false), (2, false)], leap = 0, tried = NONE,
                      after_unconditional = false}]
             | 1 =>
                [{rule = 1, premises = premises [101] [], leap = 1, tried = NONE,
                  after_unconditional = false},
                 {rule = 2, premises = premises [102] [], leap = 1, tried = NONE,
                  after_unconditional = false}]
             | _ => [{rule = 3, premises = premises [103] [], leap = 1, tried = NONE,
                      after_unconditional = false}],
          simplify = fn c => (Unsynchronized.change calls (cons c); c),
          reading = V.reading (K false)}
         {max_search_distance = 100, max_leaps = 20, max_solution_number = max_solution_number, unconditional = false} 0;
    in sort int_ord (! calls) end;
  val _ = @{assert} (simplified 1 = [101, 103]);
  val _ = @{assert} (simplified 10 = [101, 102, 103]);
\<close>

text \<open>Only steps without conditions: the solution with the condition is not taken\<close>
ML \<open>
  fun unconditional steps =
    V.search
     {key = I,
      steps = fn goal =>
       (Unsynchronized.change expanded (cons goal);
        steps |> map_filter (fn (head, rule, conds, leap, goals) =>
          if head = goal then
            SOME {rule = rule, premises = premises conds goals, leap = leap, tried = NONE,
                  after_unconditional = false}
          else NONE)),
      simplify = I, reading = V.reading (K false)}
     {max_search_distance = 100, max_leaps = 20, max_solution_number = 10,
        unconditional = true} 0;
  val _ = @{assert} (case unconditional [(0, 0, [0], 0, [])] of
    K.Failed (K.No_Plan _) => true | _ => false);
  val _ = @{assert} (case
    unconditional [(0, 0, [0], 0, []), (0, 1, [], 3, [(1, false)]), (1, 2, [], 0, [])] of
    K.Found {distance = 0, conditions = [], ...} => true | _ => false);

  (*such a goal has one entry for all distances: goal 1 is met at the distance 0 and, through
    goal 2, at the distance 1, and is expanded once, with the m + 1 goals of the chain below it,
    which ends without a rule*)
  fun met_twice m =
    [(0, 0, [], 0, [(1, false)]), (0, 1, [], 1, [(2, false)]), (2, 2, [], 0, [(1, false)]),
     (1, 3, [], 0, [(10, false)])] @
    map (fn goal => (goal, 4, [], 0, [(goal + 1, false)])) (10 upto 9 + m);
  val _ = [10, 20, 40] |> List.app (fn m =>
   (expanded := [];
    @{assert} (case unconditional (met_twice m) of K.Failed (K.No_Plan _) => true | _ => false);
    @{assert} (length (expansions ()) = m + 4)));

  (*An accepted cost of that: the bound 100 judges the steps of such a goal where the branch that
    comes first makes them.  The top goal 0 leads to goal 200 by a rule and 30 rules of leap 2, and
    by one rule that has 40 facts to solve before it.  The long way comes first, at the distance 60
    after 31 steps, so of the proof of goal 200, a chain of h rules, the last step with a goal is
    judged at 60 + 31 + h - 2.  With 11 rules it is refused, and the short way, which comes to
    goal 200 at the distance 0 after 1 step, waits in the same entry: goal 0 is not proved, though
    it is without the long way*)
  fun chain leap goals last =
    map2 (fn goal => fn next => (goal, goal, [], leap, [(next, leap = 0)]))
      goals (tl goals @ [last]);
  fun long_way leap = (0, 0, [], 0, [(1, true)]) :: chain leap (1 upto 30) 200;
  fun short_way h =
    (0, 400, [], 0, map (rpair true) ((301 upto 340) @ [200])) ::
    map (fn goal => (goal, goal, [], 0, [])) (301 upto 340) @
    chain 0 (200 upto 198 + h) (199 + h) @ [(199 + h, 199 + h, [], 0, [])];
  fun proved steps =
    (case unconditional steps of
      K.Found {distance = 0, conditions = [], ...} => true
    | _ => false);
  val _ = @{assert} (proved (long_way 2 @ short_way 10));
  val _ = @{assert} (not (proved (long_way 2 @ short_way 11)));
  val _ = @{assert} (not (proved (long_way 2 @ short_way 12)));
  val _ = @{assert} (proved (short_way 12));
\<close>

text \<open>Conditions are simplified once they are for the user: one that holds as it stands is
  dropped, and two that are the same then are one\<close>
ML \<open>
  val result =
    V.search
     {key = I,
      steps = fn 0 => [{rule = 0, premises = premises [10, 21, 31] [], leap = 0, tried = NONE,
                        after_unconditional = false}]
        | _ => [],
      simplify = fn c => c mod 10, reading = V.reading (fn c => c = 0)}
     {max_search_distance = 100, max_leaps = 20, max_solution_number = 10,
        unconditional = false} 0;
  val _ = @{assert} (case result of
    K.Found {conditions = [K.Cond 1], derivation, ...} =>
      map #premises (#solutions (V.goal_at derivation (#top derivation))) =
        [premises [0, 1, 1] []]
  | _ => false);
\<close>

text \<open>The conditions for the user stand in the order of the premises that leave them\<close>
ML \<open>
  fun ordered top =
    (case
      V.search
       {key = I,
        steps = fn 0 => [{rule = 0, premises = top, leap = 0, tried = NONE,
                          after_unconditional = false}]
          | _ => [{rule = 1, premises = [K.Condition 5], leap = 0, tried = NONE,
                   after_unconditional = false}],
        simplify = I, reading = V.reading (K false)}
       {max_search_distance = 100, max_leaps = 20, max_solution_number = 10,
        unconditional = false} 0
     of
      K.Found {conditions, ...} => conditions
    | K.Failed _ => []);
  val _ = @{assert}
    (ordered [K.Subgoal (1, false), K.Condition 7] = [K.Cond 5, K.Cond 7]);
  val _ = @{assert}
    (ordered [K.Condition 7, K.Subgoal (1, false), K.Condition 8] =
      [K.Cond 7, K.Cond 5, K.Cond 8]);
\<close>

text \<open>Two wrappers that say the same may name what they bind differently: what stands under the
  second is read with the names of the first.  Here a wrapper is a name with a class, wrappers
  of one class say the same, and a condition is a number with the name that it speaks of.\<close>
ML \<open>
  local
    (*how often a goal was asked for its wrapper*)
    val asked = Unsynchronized.ref 0;
    val reading: (int, string * int, string * int) K.reading =
      {wrapper = fn goal =>
        (Unsynchronized.inc asked;
         (case goal of 1 => SOME ("x", 7) | 11 => SOME ("y", 7) | 21 => SOME ("z", 8) | _ => NONE)),
       trivial = K false, same = op =,
       at_wrapper = fn ((x, class), ((y, class'), lit)) =>
         if class <> class' then NONE
         else if x = y then SOME lit
         else
           let
             fun has_first (K.Cond (name, _)) = name = x
               | has_first (K.Or branches) = exists (exists has_first) branches
               | has_first (K.Under (_, l)) = has_first l;
             fun renamed (K.Cond (name, n)) = K.Cond (if name = y then x else name, n)
               | renamed (K.Or branches) = K.Or (map (map renamed) branches)
               | renamed (K.Under (w, l)) = K.Under (w, renamed l);
           in if has_first lit then NONE else SOME (renamed lit) end};
    (*a goal with its solutions, put into the table of a derivation below the goals that need it:
      it gives its number*)
    fun put goal solutions table =
      let
        val (made, table') = fold_map (fold_map (fn premise => premise)) solutions table;
        val n = Inttab.size table' + 1;
        val solutions' = map (fn premises => {rule = (), premises = premises}) made;
      in (n, Inttab.update (n, {goal = goal, solutions = solutions'}) table') end;
    fun left solutions =
      let val (top, goals) = put 0 solutions Inttab.empty
      in K.conditions reading {top = top, goals = goals} end;
    fun under goal solutions = put goal solutions #>> (fn n => K.Subgoal (goal, n));
    fun cond c = pair (K.Condition c);
    val x5 = K.Under (("x", 7), K.Cond ("x", 5));
  in
    (*a goal is asked for its wrapper only where it leaves something: not where it has two
      solutions that both leave nothing*)
    val _ = asked := 0;
    val _ = @{assert} (null (left [[under 1 [[], []]]]) andalso ! asked = 0);
    (*two alternatives under wrappers of one class, each with the condition 5 on its own name*)
    val _ = @{assert}
      (left [[under 1 [[cond ("x", 5)]]], [under 11 [[cond ("y", 5)]]]] = [x5]);
    (*of another class: two alternatives*)
    val _ = @{assert}
      (left [[under 1 [[cond ("x", 5)]]], [under 21 [[cond ("z", 5)]]]] =
        [K.Or [[x5], [K.Under (("z", 8), K.Cond ("z", 5))]]]);
    (*what holds under the first holds under the second: its alternative there needs nothing
      more*)
    val _ = @{assert}
      (left
        [[under 1 [[cond ("x", 5)]],
          under 11 [[cond ("y", 5)], [cond ("y", 6)]]]] = [x5]);
    (*what stands under the second and speaks of the name of the first is under the first:
      another condition*)
    val _ = @{assert}
      (left [[under 1 [[cond ("x", 5)]]], [under 11 [[cond ("x", 5)]]]] =
        [K.Or [[x5], [K.Under (("y", 7), K.Cond ("x", 5))]]]);
    val _ = @{assert}
      (left [[under 1 [[cond ("x", 5), under 11 [[cond ("x", 5)]]]]]] =
        [x5]);
    val _ = @{assert}
      (left [[under 1 [[cond ("x", 5), under 11 [[cond ("x", 6)]]]]]] =
        [x5, K.Under (("x", 7), K.Under (("y", 7), K.Cond ("x", 6)))]);
  end;
\<close>

text \<open>A premise under a wrapper: its goal is solved like any goal, and what the solution leaves
  stands under the wrapper.  Steps are written (goal, rule, conditions, leap, goals of the
  premises); the goals 1 and 11 are one entry of the table; a goal stands under the wrapper
  that wrappers gives it\<close>
ML \<open>
  fun wrapped wrappers steps =
    let
      val reading: (int, string, int) K.reading =
        {wrapper = AList.lookup (op =) wrappers, trivial = fn c => c = 0, same = op =,
         at_wrapper = fn (w, (w', l)) => if w = w' then SOME l else NONE};
    in
      (case
        V.search
         {key = fn goal => goal mod 10,
          steps = fn goal =>
            steps |> map_filter (fn (head, rule, conds, leap, goals) =>
              if head = goal mod 10 then
                SOME {rule = rule, premises = premises conds (map (rpair false) goals),
                  leap = leap, tried = NONE, after_unconditional = false}
              else NONE),
          simplify = I, reading = reading}
         {max_search_distance = 100, max_leaps = 20, max_solution_number = 10,
        unconditional = false} 0
       of
        K.Found {conditions, derivation, count, ...} =>
          (*the conditions are those that the derivation leaves*)
          (@{assert} (K.conditions reading derivation = conditions); SOME (conditions, count))
      | K.Failed _ => NONE)
    end;
  val w = [(1, "w")];

  fun u l = K.Under ("w", l) and v l = K.Under ("v", l);
  (*each literal that the solution leaves stands under the wrapper*)
  val _ = @{assert} (wrapped w [(0, 0, [], 0, [1]), (1, 1, [5, 6], 0, [])] =
    SOME ([u (K.Cond 5), u (K.Cond 6)], 1));
  (*alternatives under a wrapper are counted*)
  val _ = @{assert} (wrapped w [(0, 0, [], 0, [1]), (1, 1, [5], 1, []), (1, 2, [6], 1, [])] =
    SOME ([u (K.Or [[K.Cond 5], [K.Cond 6]])], 2));
  (*nothing is left: no literal*)
  val _ = @{assert} (wrapped w [(0, 0, [], 0, [1]), (1, 1, [], 0, [])] = SOME ([], 1));
  val _ = @{assert} (wrapped w [(0, 0, [], 0, [1]), (1, 1, [0], 0, [])] = SOME ([], 1));
  (*a condition that holds around the wrapper is dropped under it*)
  val _ = @{assert} (wrapped w [(0, 0, [5], 0, [1]), (1, 1, [5, 6], 0, [])] =
    SOME ([K.Cond 5, u (K.Cond 6)], 1));
  val _ = @{assert} (wrapped w [(0, 0, [5], 0, [1]), (1, 1, [5], 0, [])] = SOME ([K.Cond 5], 1));
  (*the wrapper belongs to the premise, not to the entry of its goal: one entry closes two
    premises, each under its own wrapper, or one of them under none.  This problem is outside
    the contract of problem: containment would take the two premises for one goal.  Goal 0 has
    one step, so nothing is compared*)
  val _ = @{assert}
    (wrapped [(1, "v"), (11, "w")] [(0, 0, [], 0, [1, 11]), (1, 1, [5], 0, [])] =
      SOME ([v (K.Cond 5), u (K.Cond 5)], 1));
  val _ = @{assert} (wrapped [(11, "w")] [(0, 0, [], 0, [1, 11]), (1, 1, [5], 0, [])] =
    SOME ([K.Cond 5], 1));
  (*what two premises leave under the same wrapper: each condition once, in the order of the
    premises, with what stands between them*)
  val _ = @{assert}
    (wrapped [(1, "w"), (11, "w")] [(0, 0, [], 0, [1, 11]), (1, 1, [5], 0, [])] =
      SOME ([u (K.Cond 5)], 1));
  val _ = @{assert}
    (wrapped [(1, "w"), (2, "w")]
      [(0, 0, [], 0, [1, 2]), (1, 1, [5], 0, []), (2, 2, [5, 6], 0, [])] =
      SOME ([u (K.Cond 5), u (K.Cond 6)], 1));
  val _ = @{assert}
    (wrapped [(1, "w"), (3, "w")]
      [(0, 0, [], 0, [1, 2, 3]), (1, 1, [5], 0, []), (2, 2, [8], 0, []), (3, 3, [6], 0, [])] =
      SOME ([u (K.Cond 5), K.Cond 8, u (K.Cond 6)], 1));
  (*a condition that holds two levels up is dropped under the inner wrapper*)
  val _ = @{assert}
    (wrapped [(1, "w"), (2, "v")]
      [(0, 0, [5], 0, [1]), (1, 1, [6], 0, [2]), (2, 2, [5, 7], 0, [])] =
      SOME ([K.Cond 5, u (K.Cond 6), u (v (K.Cond 7))], 1));
  (*a wrapper under a wrapper*)
  val _ = @{assert}
    (wrapped [(1, "w"), (2, "v")] [(0, 0, [], 0, [1]), (1, 1, [6], 0, [2]), (2, 2, [5], 0, [])] =
      SOME ([u (K.Cond 6), u (v (K.Cond 5))], 1));
  (*in a branch of alternatives*)
  val _ = @{assert}
    (wrapped w [(0, 0, [7], 1, []), (0, 1, [], 1, [1]), (1, 2, [5], 0, [])] =
      SOME ([K.Or [[K.Cond 7], [u (K.Cond 5)]]], 2));
  (*what all alternatives have is taken out of them, also when it stands under a wrapper*)
  val _ = @{assert}
    (wrapped w [(0, 0, [7], 1, [1]), (0, 1, [8], 1, [1]), (1, 2, [5], 0, [])] =
      SOME ([u (K.Cond 5), K.Or [[K.Cond 7], [K.Cond 8]]], 2));
  (*under one wrapper in two alternatives that tie: the alternative that has the other as a
    part is dropped; what both have is taken out; what holds around the alternatives is
    dropped from them.  The goals 1, 2 and 3 leave 5, 6 and 7 under the wrapper*)
  val three = [(1, "w"), (2, "w"), (3, "w")];
  val _ = @{assert}
    (wrapped three
      [(0, 0, [], 0, [1]), (0, 1, [], 0, [1, 2]), (1, 11, [5], 1, []), (2, 12, [6], 0, [])] =
      SOME ([u (K.Cond 5)], 1));
  val _ = @{assert}
    (wrapped three
      [(0, 0, [], 1, [1, 2]), (0, 1, [], 1, [1, 3]), (1, 11, [5], 0, []), (2, 12, [6], 0, []),
       (3, 13, [7], 0, [])] =
      SOME ([u (K.Cond 5), K.Or [[u (K.Cond 6)], [u (K.Cond 7)]]], 2));
  val _ = @{assert}
    (wrapped ((4, "w") :: three)
      [(0, 0, [], 0, [4, 9]), (4, 14, [5], 0, []), (9, 1, [], 0, [1, 2]), (9, 2, [8], 1, []),
       (1, 11, [5], 0, []), (2, 12, [6], 1, [])] =
      SOME ([u (K.Cond 5), K.Or [[K.Cond 8], [u (K.Cond 6)]]], 2));
  (*alternatives under a wrapper of which one holds under the same wrapper: nothing more*)
  val _ = @{assert}
    (wrapped [(1, "w"), (2, "w")]
      [(0, 0, [], 0, [1, 2]), (1, 1, [5], 0, []), (2, 2, [5], 1, []), (2, 3, [6], 1, [])] =
      SOME ([u (K.Cond 5)], 1));
  (*a tie enters without evaluation only through goals under no wrapper: the rule 1 leaves 5
    under the wrapper of goal 1, which asks less than 5; it is evaluated and kept*)
  val _ = @{assert}
    (wrapped w [(0, 0, [5], 0, []), (0, 1, [], 0, [1]), (1, 2, [5], 0, [])] =
      SOME ([K.Or [[K.Cond 5], [u (K.Cond 5)]]], 2));
\<close>

text \<open>What the functions of a problem may do: stop the search, make a branch wait for a goal
  that is under way on it, and read where the search stands.  Steps are written (goal, rule,
  conditions, leap, goals of the premises); a condition that is simplified gains 1000, one
  that is given as written is negated.\<close>
ML \<open>
  fun problem key simplify steps =
    {key = key,
     steps = fn _ => fn goal =>
       steps |> map_filter (fn (head, rule, conds, leap, goals) =>
         if head = goal then
           SOME {rule = rule, premises = premises conds goals, leap = leap, tried = NONE,
                 after_unconditional = false}
         else NONE),
     solved = K (K ()), simplify = simplify, as_written = fn c: int => ~ c,
     reading = V.reading (K false), judged = K (), trace = false, unconditional = K false};
  fun limits n = {max_search_distance = 100, max_leaps = 20, max_solution_number = n};
  val top = {goal = 0, dist = 0, steps = 0};
  fun result (K.Found {distance, conditions, count, cut_short, ...}) =
        SOME (distance, conditions, count, cut_short)
    | result (K.Failed _) = NONE;
  fun stopped (K.Failed K.Stopped) = true
    | stopped _ = false;
  fun stop_at n x = if x = n then raise K.STOP else x;
  fun gain c = c + 1000;


  (* the key of a goal stops the search *)

  (*of the top goal; of a goal before any solution*)
  val _ = @{assert}
    (stopped (K.search (problem (K (stop_at 0)) (K gain) [(0, 0, [], 0, [])]) (limits 10) top));
  val _ = @{assert}
    (stopped (K.search
      (problem (K (stop_at 1)) (K gain) [(0, 0, [], 0, [(1, false)]), (1, 1, [], 0, [])])
      (limits 10) top));
  (*after the first solution, while the solutions that tie with it are collected*)
  val _ = @{assert}
    (result (K.search
      (problem (K (stop_at 1)) (K gain)
        [(0, 0, [5], 1, []), (0, 1, [6], 1, [(1, false)]), (1, 2, [], 0, [])])
      (limits 10) top) = SOME (1, [K.Cond 1005], 1, true));


  (* the simplifying of a condition stops the search *)

  fun simplifying stop steps n =
    let
      val calls = Unsynchronized.ref ([]: int list);
      val found =
        K.search
          (problem (K I) (fn _ => fn c => (Unsynchronized.change calls (cons c); gain (stop c)))
            steps)
          (limits n) top;
    in (result found, rev (! calls)) end;

  (*of the first solution: the conditions not yet simplified are given as written, at whatever
    distance and under whatever limit on the number of solutions*)
  val _ = @{assert}
    (simplifying (stop_at 6) [(0, 0, [5, 6, 7], 0, [])] 10 =
      (SOME (0, [K.Cond 1005, K.Cond ~6, K.Cond ~7], 1, true), [5, 6]));
  val _ = @{assert}
    (simplifying (stop_at 5) [(0, 0, [5, 6], 0, [])] 10 =
      (SOME (0, [K.Cond ~5, K.Cond ~6], 1, true), [5]));
  val _ = @{assert}
    (simplifying (stop_at 6) [(0, 0, [5, 6, 7], 1, [])] 10 =
      (SOME (1, [K.Cond 1005, K.Cond ~6, K.Cond ~7], 1, true), [5, 6]));
  val _ = @{assert}
    (simplifying (stop_at 6) [(0, 0, [5, 6, 7], 1, [])] 1 =
      (SOME (1, [K.Cond 1005, K.Cond ~6, K.Cond ~7], 1, true), [5, 6]));
  (*after that no further solution is taken up: the rule 1 ties with the rule 0*)
  val _ = @{assert}
    (simplifying (stop_at 5) [(0, 0, [5], 1, []), (0, 1, [8], 1, [])] 10 =
      (SOME (1, [K.Cond ~5], 1, true), [5]));
  (*a search that is not stopped is not cut short*)
  val _ = @{assert}
    (simplifying I [(0, 0, [5, 6], 0, [])] 10 =
      (SOME (0, [K.Cond 1005, K.Cond 1006], 1, false), [5, 6]));

  (*of a recorded solution that is judged: the result is as it was before, and a solution
    judged earlier stays.  The rules 0, 1 and 2 tie*)
  val ties = [(0, 0, [5], 1, []), (0, 1, [6], 1, []), (0, 2, [7], 1, [])];
  val _ = @{assert}
    (simplifying (stop_at 6) ties 10 = (SOME (1, [K.Cond 1005], 1, true), [5, 6]));
  val _ = @{assert}
    (simplifying (stop_at 7) ties 10 =
      (SOME (1, [K.Or [[K.Cond 1005], [K.Cond 1006]]], 2, true), [5, 6, 7]));
  val _ = @{assert}
    (simplifying I ties 10 =
      (SOME (1, [K.Or [[K.Cond 1005], [K.Cond 1006], [K.Cond 1007]]], 3, false), [5, 6, 7]));


  (* a branch waits *)

  (*The goal 1 cannot be told while the goal 0 is under way on its branch.  The branch of the
    rule 0 waits for the entry of the goal 0; the rule 1 solves that goal; then the branch is
    taken up again, the goal 1 is told, and the rule 0 gives a solution that ties*)
  val asked = Unsynchronized.ref ([]: (int * (int * (int * int)) list) list);
  fun waiting ({under_way, ...}: int K.situation) goal =
    (Unsynchronized.change asked (cons (goal, under_way));
     (case (goal, under_way) of
       (1, (0, entry) :: _) => raise K.WAIT entry
     | _ => goal));
  val _ = @{assert}
    (result (K.search
      (problem waiting (K gain)
        [(0, 0, [8], 1, [(1, false)]), (0, 1, [9], 1, []), (1, 2, [], 0, [])])
      (limits 10) top) =
      SOME (1, [K.Or [[K.Cond 1009], [K.Cond 1008]]], 2, false));
  val _ = @{assert}
    (rev (! asked) = [(0, []), (0, []), (1, [(0, (0, 0))]), (1, [])]);

  (*a branch that has waited by WAIT tells its goal again before it is dropped: the rule 0
    asks for the condition 9 of the rule 1, which solves the top goal while the branch waits*)
  val _ = asked := [];
  val _ = @{assert}
    (result (K.search
      (problem waiting (K gain)
        [(0, 0, [9], 1, [(1, false)]), (0, 1, [9], 1, []), (1, 2, [], 0, [])])
      (limits 10) top) = SOME (1, [K.Cond 1009], 1, false));
  val _ = @{assert} (rev (! asked) = [(0, []), (0, []), (1, [(0, (0, 0))]), (1, [])]);

  (*A branch that has waited may bring a cheaper solution than the first: it is dropped.  The
    branch of the rule 1 is under the goals 1 and 5 when it first asks for the goal 8, and
    waits for the top goal.  The rule 0 solves that with the condition 9: on its way the goals
    5 and 8 are solved without conditions, one leap out.  Taken up again, the branch asks for
    the goal 8 with only the goal 1 under way: the goal 5 is solved, though not yet at the
    distance of this branch.  The solution without conditions that it then has comes too late*)
  val asked = Unsynchronized.ref ([]: (int * int) list list);
  fun late ({dist, under_way, ...}: int K.situation) goal =
    if goal = 8 andalso dist = 0 then
     (Unsynchronized.change asked (cons (map (fn (g, (_, d)) => (g, d)) under_way));
      (case ! asked of
        [_] => raise K.WAIT (the (AList.lookup (op =) under_way 0))
      | _ => goal))
    else goal;
  val _ = @{assert}
    (result (K.search
      (problem late (K gain)
        [(0, 0, [9], 1, [(5, false)]), (0, 1, [], 0, [(1, true)]), (1, 2, [], 0, [(5, true)]),
         (5, 5, [], 0, [(8, true)]), (8, 8, [], 0, [])])
      (limits 10) top) = SOME (1, [K.Cond 1009], 1, false));
  val _ = @{assert} (rev (! asked) = [[(5, 0), (1, 0), (0, 0)], [(1, 0)]]);

  (*A limitation: if the goal that a branch waits for is never solved, the entries that the
    branch has opened stay under way, and the branches that reach them wait for good.  The
    goal 4 cannot be told while the goal 1 is under way.  The branch through the goal 1 opens
    the entry of the goal 3 and then waits for the goal 1; the branch through the goal 2
    reaches that entry and waits for it.  The rules 1, 3, 4 and 5 prove the top goal without
    the goal 1*)
  fun stranding ({under_way, ...}: int K.situation) goal =
    (case (goal, AList.lookup (op =) under_way 1) of
      (4, SOME entry) => raise K.WAIT entry
    | _ => goal);
  (*a goal that cannot be told in this search: its branch is dropped, and the search goes
    on.  The goal 1 cannot be told; the rule 1 proves the top goal without it.  Where the top
    goal itself cannot be told, nothing is found*)
  fun aside n (_: int K.situation) goal = if goal = n then raise K.ASIDE else goal;
  val _ = @{assert}
    (result (K.search
      (problem (aside 1) (K gain) [(0, 0, [], 0, [(1, true)]), (0, 1, [9], 1, [])])
      (limits 10) top) = SOME (1, [K.Cond 1009], 1, false));
  val _ = @{assert}
    (case K.search (problem (aside 0) (K gain) [(0, 0, [], 0, [])]) (limits 10) top of
      K.Failed (K.No_Plan _) => true | _ => false);
  val _ = @{assert}
    (case
      K.search
        (problem stranding (K gain)
          [(0, 0, [], 0, [(1, true)]), (0, 1, [], 0, [(2, true)]), (1, 2, [], 0, [(3, true)]),
           (2, 3, [], 0, [(3, true)]), (3, 4, [], 0, [(4, true)]), (4, 5, [], 0, [])])
        (limits 10) top
     of K.Failed (K.No_Plan _) => true | _ => false);
  (*where the step through a goal that cannot be told comes first, the goal is asked for
    before the top goal is solved; where it comes last, its branch contains the first
    solution (both leave 9) and is dropped before its goal is asked for*)
  val asked_goals = Unsynchronized.ref ([]: int list);
  fun aside_at n (_: int K.situation) goal =
    (Unsynchronized.change asked_goals (cons goal); if goal = n then raise K.ASIDE else goal);
  val _ = @{assert}
    (result (K.search
      (problem (aside_at 1) (K gain) [(0, 0, [9], 1, [(1, true)]), (0, 1, [9], 1, [])])
      (limits 10) top) = SOME (1, [K.Cond 1009], 1, false));
  val _ = @{assert} (rev (! asked_goals) = [0, 0, 1]);
  val _ = asked_goals := [];
  val _ = @{assert}
    (result (K.search
      (problem (aside_at 1) (K gain) [(0, 0, [9], 1, []), (0, 1, [9], 1, [(1, true)])])
      (limits 10) top) = SOME (1, [K.Cond 1009], 1, false));
  val _ = @{assert} (rev (! asked_goals) = [0, 0]);


  (* where the search stands *)

  (*the distance and the steps of the goal that is told, and the goals under way on its
    branch.  The goal 4 is told when 1 and 3 are solved and 0 and 2 are under way*)
  val seen = Unsynchronized.ref ([]: string list);
  fun looking ({dist, steps, under_way, ...}: int K.situation) goal =
    (if goal = 4 then
      Unsynchronized.change seen (cons
        ("at " ^ string_of_int dist ^ " after " ^ string_of_int steps ^ "; under way " ^
          commas (map (fn (g, (id, d)) => implode_space (map string_of_int [g, id, d]))
            under_way)))
     else ();
     goal);
  val steps_of_five =
    [(0, 0, [], 2, [(1, true), (2, false)]), (1, 1, [], 0, [(3, true)]), (3, 3, [], 0, []),
     (2, 2, [], 1, [(4, false)]), (4, 4, [], 0, [])];
  val _ = K.search (problem looking (K gain) steps_of_five) (limits 10) top;
  val _ = @{assert} (! seen = ["at 3 after 2; under way 2 2 2, 0 0 0"]);

  (*the steps of a goal are asked for at its distance and steps, with the goal and the unsolved
    top goal under way, each at its entry; each goal once*)
  fun asked_steps rules =
    let
      val asked = Unsynchronized.ref ([]: (int * int * int * (int * (int * int)) list) list);
      val {key, steps = steps_of, solved, simplify, as_written, reading, judged, trace,
        unconditional} =
        problem (K I) (K gain) rules;
      val _ =
        K.search
         {key = key, solved = solved, simplify = simplify,
          as_written = as_written, reading = reading, judged = judged, trace = trace,
          unconditional = unconditional,
          steps = fn situation as {dist, steps, under_way, ...} => fn goal =>
            (Unsynchronized.change asked (cons (goal, dist, steps, under_way));
             steps_of situation goal)}
         (limits 10) top;
    in sort (int_ord o apply2 #1) (! asked) end;
  val _ = @{assert} (asked_steps steps_of_five =
    [(0, 0, 0, [(0, (0, 0))]), (1, 0, 1, [(1, (1, 0)), (0, (0, 0))]),
     (2, 2, 1, [(2, (2, 2)), (0, (0, 0))]), (3, 0, 2, [(3, (3, 0)), (0, (0, 0))]),
     (4, 3, 2, [(4, (4, 3)), (0, (0, 0))])]);
  (*once the top goal is solved, the goal alone is under way: the rule 0 has solved the goal 0
    when the branch of the rule 1, which ties, takes up the goal 1*)
  val _ = @{assert}
    (asked_steps [(0, 0, [5], 1, []), (0, 1, [6], 1, [(1, false)]), (1, 2, [], 0, [])] =
      [(0, 0, 0, [(0, (0, 0))]), (1, 1, 1, [(1, (1, 1))])]);

  (*a goal that is solved without conditions is announced once, when it is solved, with what
    gives its derivation, also after the search: here every goal, the innermost first; one
    solved with a condition is not*)
  fun show_solutions (derivation as {top, ...}: (int, int, int) K.derivation) =
    let
      fun show n =
        commas (#solutions (V.goal_at derivation n) |> map (fn {rule, premises} =>
          string_of_int rule ^
          enclose "[" "]" (commas (premises |> map
            (fn K.Subgoal (goal, m) => string_of_int goal ^ " by " ^ show m
              | K.Condition c => "cond " ^ string_of_int c)))));
    in show top end;
  fun announced steps =
    let
      val solved = Unsynchronized.ref ([]: (int * (unit -> (int, int, int) K.derivation)) list);
      val {key, steps = steps_of, simplify, as_written, reading, judged, trace, unconditional,
        ...} = problem (K I) (K gain) steps;
      val _ =
        K.search
         {key = key, steps = steps_of, simplify = simplify,
          as_written = as_written, reading = reading, judged = judged, trace = trace,
          unconditional = unconditional,
          solved = fn goal => fn made => Unsynchronized.change solved (cons (goal, made))}
         (limits 10) top;
    in rev (! solved) |> map (fn (goal, made) => (goal, show_solutions (made ()))) end;
  val _ = @{assert}
    (announced steps_of_five =
      [(3, "3[]"), (1, "1[3 by 3[]]"), (4, "4[]"), (2, "2[4 by 4[]]"),
       (0, "0[1 by 1[3 by 3[]], 2 by 2[4 by 4[]]]")]);
  (*the goal 1 is needed at two distances and announced once; the goal 2 leaves a condition*)
  val _ = @{assert}
    (announced
      [(0, 0, [], 0, [(1, true), (3, true)]), (3, 1, [], 1, [(1, false), (2, false)]),
       (1, 2, [], 0, []), (2, 3, [7], 0, [])] =
      [(1, "2[]")]);

  (*for a condition: the distance and the steps of the goal whose solution leaves it, and no
    goal under way*)
  val seen = Unsynchronized.ref ([]: (int * int * int * int) list);
  val _ =
    K.search
      (problem (K I)
        (fn {dist, steps, under_way, ...} => fn c =>
          (Unsynchronized.change seen (cons (c, dist, steps, length under_way)); c))
        [(0, 0, [5], 2, [(1, false)]), (1, 1, [6], 1, [(2, true)]), (2, 2, [7], 0, [])])
      {max_search_distance = 100, max_leaps = 20, max_solution_number = 10} top;
  val _ = @{assert} (sort (prod_ord int_ord (K EQUAL) o apply2 (fn (c, d, s, u) => (c, (d, s, u)))) (! seen) =
    [(5, 0, 0, 0), (6, 2, 1, 0), (7, 2, 2, 0)]);


  (* a search that goes on from a distance and a number of steps *)

  (*the top goal is told there, its entry is at that distance, and the bound on the distance
    and the steps counts from there: the rule on the goal 1 has a premise, and the goal 1 comes
    after one step more*)
  val chain = [(0, 0, [], 0, [(1, true)]), (1, 1, [], 0, [(2, true)]), (2, 2, [], 0, [])];
  fun from dist steps bound =
    let
      val told = Unsynchronized.ref ([]: (int * int * int) list);
      val found =
        K.search
          (problem
            (fn {dist, steps, ...} => fn goal =>
              (Unsynchronized.change told (insert (op =) (goal, dist, steps)); goal))
            (K gain) chain)
          {max_search_distance = bound, max_leaps = 20, max_solution_number = 10}
          {goal = 0, dist = dist, steps = steps};
    in (is_some (result found), rev (! told)) end;
  val _ = @{assert} (from 0 0 2 = (true, [(0, 0, 0), (1, 0, 1), (2, 0, 2)]));
  val _ = @{assert} (from 3 4 9 = (true, [(0, 3, 4), (1, 3, 5), (2, 3, 6)]));
  val _ = @{assert} (from 3 4 8 = (false, [(0, 3, 4), (1, 3, 5)]));
\<close>


text \<open>A condition that holds as it is written is no condition of its step: the step adds no
  effective distance, a search without conditions takes it, and its goal is solved without
  conditions.\<close>

ML \<open>
local
  structure K = Concept_Search_Kernel;
  fun search unconditional =
    let val solved = Unsynchronized.ref ([]: int list) in
      (K.search
        {key = K I,
         steps = K (fn 0 => [{rule = (), premises = [K.Condition 0], leap = 1, tried = NONE,
                              after_unconditional = false}]
           | _ => []),
         simplify = K I, as_written = I, reading = V.reading (fn c => c = 0),
         solved = fn goal => fn _ => Unsynchronized.change solved (cons goal), judged = K (),
         trace = false, unconditional = K unconditional}
        {max_search_distance = 10, max_leaps = 10, max_solution_number = 10}
        {goal = 0, dist = 0, steps = 0},
       ! solved)
    end;
  fun free_of_conditions (K.Found {conditions = [], distance = 0, cut_short = false, ...}, [0]) =
        true
    | free_of_conditions _ = false;
in
  val _ = @{assert} (free_of_conditions (search false));
  val _ = @{assert} (free_of_conditions (search true));
end
\<close>

end
