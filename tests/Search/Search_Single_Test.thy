theory Search_Single_Test
  imports Search_Kernel_Test
begin

text \<open>One search: a step with a condition that does not hold as written has a trying, which
  runs where the search must know its outcome (CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md 3.4,
  the tests of 8.7).  Toy problems: goals and conditions are numbers; the condition 0 holds as
  written; a trying closes the conditions of its step in their order, each to 0 where it is among
  those that close, up to the first that stays open.  Each case names the change of the kernel
  that it catches; each such change was made to the kernel and run.\<close>

ML \<open>
structure T =
struct
  structure K = Concept_Search_Kernel;

  (*the tryings that ran, as (goal, rule), the latest first; the goals told; the goals expanded;
    the goals announced as solved without conditions, with the conditions of their solutions*)
  val runs = Unsynchronized.ref ([]: (int * int) list);
  val told = Unsynchronized.ref ([]: int list);
  val expanded = Unsynchronized.ref ([]: int list);
  val announced = Unsynchronized.ref ([]: (int * int list) list);
  val judgments = Unsynchronized.ref ([]: string list);

  fun close_in_order closes conds =
    let
      fun go [] _ = []
        | go (c :: cs) trying =
            if trying andalso (c = 0 orelse member (op =) closes c) then 0 :: go cs true
            else c :: go cs false;
    in go conds true end;

  (*a step: (goal, rule, conditions, goals); its trying, where a condition is not 0: lazy, or
    known already where the goal is in known, with the outcome that it would give; a goal in far
    with the rule is a leap of 3 further, the others stay at the distance*)
  fun step far closes known stop_at (goal, rule, conds, goals) : (int, int, int) K.step =
    {rule = rule,
     premises =
      map K.Condition conds @
        map (fn g => K.Subgoal (g, not (member (op =) far (rule, g)))) goals,
     leap = if exists (fn (r, _) => r = rule) far then 3 else 0, after_unconditional = false,
     tried =
      if forall (fn c => c = 0) conds then NONE
      else if member (op =) known (goal, rule) then SOME (Lazy.value (rule, close_in_order closes conds))
      else
        SOME (Lazy.lazy (fn () =>
          (Unsynchronized.change runs (cons (goal, rule));
           if member (op =) stop_at (goal, rule) then raise K.STOP else ();
           (rule, close_in_order closes conds))))};

  (*what is announced: the conditions of the first solution of each goal*)
  fun conds_of (derivation: (int, int, int) K.derivation) =
    (case #solutions (V.goal_at derivation (#top derivation)) of
      {premises, ...} :: _ => map_filter (fn K.Condition c => SOME c | _ => NONE) premises
    | [] => []);

  (*the search on a problem: steps as above; unconditional: the goals that must be solved
    without conditions; key and mark_steps: also told the situation, for marks, where a goal is
    told and where its steps are made; depth: max_search_distance*)
  fun search_within {depth, far}
      {steps, closes, unconditional, known, stop_at, key, mark_steps} top =
    (runs := []; told := []; expanded := []; announced := []; judgments := [];
     Timeout.apply (Time.fromSeconds 60) (K.search
      {key = fn situation => fn goal => (Unsynchronized.change told (cons goal); key situation goal),
       steps = fn situation => fn goal =>
        (Unsynchronized.change expanded (cons goal);
         mark_steps situation goal;
         steps |> filter (fn (head, _, _, _) => head = goal)
           |> map (step far closes known stop_at)),
       solved = fn goal => fn made =>
         Unsynchronized.change announced (cons (goal, conds_of (made ()))),
       simplify = K I, as_written = I, reading = V.reading (fn c => c = 0),
       judged = fn K.Depth d => Unsynchronized.change judgments (cons ("depth " ^ string_of_int d))
         | K.Leaps => Unsynchronized.change judgments (cons "leaps"),
       trace = false, unconditional = member (op =) unconditional}
      {max_search_distance = depth, max_leaps = 20, max_solution_number = 10})
      {goal = top, dist = 0, steps = 0});

  fun plain steps closes unconditional =
    {steps = steps, closes = closes, unconditional = unconditional, known = [], stop_at = [],
     key = K I, mark_steps = K (K ())};

  fun result (K.Found {derivation, conditions, distance, ...}) =
        let
          fun show n =
            let val {goal, solutions} = V.goal_at derivation n in
              string_of_int goal ^ " by " ^
              space_implode " | " (solutions |> map (fn {rule, premises} =>
                string_of_int rule ^
                enclose "[" "]" (commas (premises |> map
                  (fn K.Subgoal (_, m) => show m | K.Condition c => "c" ^ string_of_int c)))))
            end;
        in
          show (#top derivation) ^ "; d " ^ string_of_int distance ^ "; " ^
            V.show (V.dnf conditions)
        end
    | result (K.Failed K.Stopped) = "stopped"
    | result (K.Failed (K.No_Plan _)) = "no plan";

  (*the result of a search on a problem, or the exception that it raised: a failure of the kernel
    is a failed check, and the later cases still run*)
  fun outcome_within bounds problem top =
    \<^try>\<open>result (search_within bounds problem top)
      catch exn => "exception " ^ Runtime.exn_message exn\<close>;
  fun outcome problem = outcome_within {depth = 100, far = []} problem;

  fun ran () = rev (! runs);
  (*the checks that failed, the latest first; finish, at the end of the theory, fails with all of
    them, so that every case runs whatever fails before it*)
  val failures = Unsynchronized.ref ([]: string list);
  fun expect name expected actual =
    if actual = expected then ()
    else
      Unsynchronized.change failures
        (cons ("Failed check: " ^ name ^ "\n  expected: " ^ expected ^ "\n  got:      " ^ actual));
  fun finish () =
    (case rev (! failures) of
      [] => ()
    | fs => (failures := []; error (cat_lines fs)));
end
\<close>

text \<open>The cases.  Rules are written (goal, rule, conditions, goals).\<close>

ML \<open>
  open T;
  fun runs_text () = commas (map (fn (g, r) => string_of_int g ^ "/" ^ string_of_int r) (ran ()));

  (*A branch dearer at its Done comes back after a cheaper one: the top goal 0 by rule 0, whose
    condition 5 does not close and which has no goal, or by rule 1 without a condition.  Rule 0's
    branch is the older at an equal queue key: its trying runs at the Done of the top goal, the
    step then leaves a condition, and the branch is pushed back; rule 1 ends the search.  The
    depth of rule 1's step is judged where it is made, rule 0's step by max_leaps at its Done,
    where its trying left the condition open.  Catches: a branch not pushed back where its
    numbers grew at its Done, and the numbers carried by the branch in the place of those read
    at its Done (rule 0 would give the solution, with c5); the note of max_leaps made where the
    step is made, or not made at the Done*)
  val _ = expect "a branch dearer at its Done comes back after a cheaper one"
    "0 by 1[1 by 2[]]; d 0; T"
    (outcome (plain [(0, 0, [5], []), (0, 1, [], [1]), (1, 2, [], [])] [] []) 0);
  val _ = expect "its trying ran once, at the Done" "0/0" (runs_text ());
  val _ = expect "the depth where a step is made, max_leaps at the Done" "depth 0, leaps"
    (commas (rev (! judgments)));

  (*Goals that must be solved without conditions, the top goal among them: goal 1 is recorded
    provisional by rule 3, whose trying has not run; the top goal's Done checks it, the trying
    leaves 5 open, goal 1 is taken back, and the top goal's branch waits in goal 1.  Rule 4's
    branch goes on, as goal 1 is needed: it records goal 2, then goal 1, which releases the
    waiting branch, then the top goal, which ends the search before the released branch runs.
    Catches: the top goal recorded without a check (0 by 1 with goal 1 by 3, leaving c5)*)
  val _ = expect "the top goal is never provisional; rule 4's branch records goal 1 and the top"
    "0 by 1[1 by 4[2 by 5[]]]; d 0; T"
    (outcome (plain
      [(0, 1, [], [1]), (1, 3, [5], []), (1, 4, [], [2]), (2, 5, [], [])] [] [0, 1]) 0);
  val _ = expect "the trying of rule 3 ran once, at the check" "1/3" (runs_text ());
  (*goal 1 is announced once, when it is settled, by rule 4*)
  val _ = expect "a goal is announced once, when it is settled"
    "2: , 1: , 0: " (commas (map (fn (g, cs) => string_of_int g ^ ": " ^ commas (map string_of_int cs))
      (rev (! announced))));

  (*The mixed form: goals 0 and 1 may leave conditions.  At the Done of goal 1 the trying of
    rule 2 runs; that of rule 1, the step above, would run only at the Done of goal 0, which its
    branch never reaches: goal 5 has no rule.  Catches: the Done of a goal forcing the tryings
    of the frames above it (0/1 would run too)*)
  val _ = expect "a Done forces the trying of its own step only" "no plan"
    (outcome (plain [(0, 1, [3], [1, 5]), (1, 2, [4], [])] [4] []) 0);
  val _ = expect "the inner trying alone" "1/2" (runs_text ());

  (*The outer step first: a chain where only the innermost condition stays open.  Goal 0 by
    rule 1 with the condition 6, which closes, and goal 1, which must be solved without
    conditions; goal 1 by rule 2 with the condition 7, which closes, and goal 2; goal 2 by rule
    3 with the condition 5, which stays open, or by rule 4 without one, one step later.  The
    check at the top goal tries rule 1, then goal 1 by rule 2, then goal 2 by rule 3, which is
    open: goal 2 and goal 1, which rests on it, are taken back.  Rule 4 solves goal 2, and its
    branch records goal 1 again, the trying of rule 2 known by then.  Catches: the entries
    resting on the root left provisional (the top goal's check would then fail on goal 1,
    which is still solved, and the kernel fails: "a check failed on a solved entry")*)
  val _ = expect "a take-back reaches the entries resting on the root"
    "0 by 1[c0, 1 by 2[c0, 2 by 4[3 by 5[]]]]; d 0; T"
    (outcome (plain
      [(0, 1, [6], [1]), (1, 2, [7], [2]), (2, 3, [5], []), (2, 4, [], [3]), (3, 5, [], [])]
      [6, 7] [1, 2]) 0);
  val _ = expect "the outer trying first, each once" "0/1, 1/2, 2/3" (runs_text ());

  (*A trying known open at the match, in a goal that must be solved without conditions: the
    step is not taken, and its depth is not judged.  Catches: the test at the match left out
    (the step would be judged by the depth, which the cache records, before course_of drops
    its branch)*)
  val _ = expect "a trying known open at the match drops its step"
    "0 by 2[]; d 0; T"
    (outcome
      {steps = [(0, 1, [5], [1]), (1, 3, [], []), (0, 2, [], [])], closes = [],
       unconditional = [0], known = [(0, 1)], stop_at = [], key = K I, mark_steps = K (K ())} 0);
  val _ = expect "goal 1 is not expanded" "0" (commas (map string_of_int (rev (! expanded))));
  val _ = expect "nothing is judged" "" (commas (rev (! judgments)));

  (*STOP raised by a trying where the top goal's Done checks it: the search is stopped.
    Catches: a STOP inside a check lost (the trying is taken as open without an outcome, and
    the take-back that follows fails in the kernel: more take-backs than tryings found open)*)
  val _ = expect "a STOP inside a check stops the search" "stopped"
    (outcome
      {steps = [(0, 1, [], [1]), (1, 2, [5], [])], closes = [5], unconditional = [1],
       known = [], stop_at = [(1, 2)], key = K I, mark_steps = K (K ())} 0);

  (*Marks.  A mark arises where goal 2 is told; it is registered on its branch, and it counts
    only where that branch is confirmed at an empty queue: its frame's trying holds.  The
    search has no solution.  Catches: a registered mark that counts without a confirmation (the
    second case); one that never counts (the first)*)
  fun mark_case closes =
    let
      val verdict = Unsynchronized.ref (K false);
      fun key (situation: int K.situation) g =
        (if g = 2 then verdict := #register situation (K true) else (); g);
      val r =
        outcome
          {steps = [(0, 1, [4], [2]), (2, 3, [], [9])], closes = closes, unconditional = [],
           known = [], stop_at = [], key = key, mark_steps = K (K ())} 0;
    in r ^ "; the mark counts: " ^ Bool.toString (! verdict ()) end;
  val _ = expect "a mark on a branch whose trying holds counts"
    "no plan; the mark counts: true" (mark_case [4]);
  val _ = expect "a mark on a branch whose trying stays open does not count"
    "no plan; the mark counts: false" (mark_case []);
\<close>

text \<open>More cases: entries taken back while branches rest on them, the order of the checks, the
  announcements, the waiting cells and the marks (EWC 8.7).  told: the goals told, in order,
  each time a branch tells one.\<close>

ML \<open>
  open T;
  fun runs_text () = commas (map (fn (g, r) => string_of_int g ^ "/" ^ string_of_int r) (ran ()));
  fun ints xs = commas (map string_of_int xs);
  fun told_text () = ints (rev (! told));
  fun announced_text () =
    commas (map (fn (g, cs) => string_of_int g ^ ": " ^ ints cs) (rev (! announced)));
  fun solve steps closes unconditional = outcome (plain steps closes unconditional) 0;

  (*A taker in flight is parked by S4 and proved later.  Goal 1 is entered on the branch of rule
    7 (by rule 10 of goal 9); the branch of rule 1 waits in entry 1, takes it up once rule 3 has
    recorded it provisional, and goes on with goal 2.  Rule 7's branch checks entry 1 at the
    Done of goal 9: rule 3's trying leaves 5 open, and entry 1 is taken back.  Rule 1's branch,
    about to take up goal 4, is parked by S4: it waits in entry 1 and is set aside under entry
    2.  Rule 4 solves goal 1 again; the branch comes back, tells goal 4, the last goal told, and
    gives the solution; rule 7's branch fails at goal 8.  Catches: a taker in flight dropped
    (no plan)*)
  val _ = expect "a taker in flight parked by S4 is proved later"
    "0 by 1[12 by 13[], 1 by 4[3 by 5[]], 2 by 6[4 by 11[]]]; d 0; T"
    (solve
      [(0, 7, [], [9, 8]), (0, 1, [], [12, 1, 2]), (9, 10, [], [1, 14]), (1, 3, [5], []),
       (1, 4, [], [3]), (3, 5, [], []), (12, 13, [], []), (14, 15, [], []), (2, 6, [], [4]),
       (4, 11, [], [])]
      [] [1]);
  val _ = expect "goal 4 told after goal 1 is solved again"
    "0, 0, 9, 12, 1, 1, 14, 1, 2, 3, 14, 8, 4" (told_text ());

  (*A Done on an entry being solved records nothing where the step rests on an entry taken
    back.  Goals 1 and 2 must be solved without conditions.  Rule 6's branch (goal 2) takes up
    entry 1 while it is provisional and enters goal 16; rule 7's branch takes entry 1 back at the
    Done of goal 9; rule 6's branch then reaches the Done of goal 2, where S4 makes it record
    nothing and wait in entry 1.  Rule 4 solves goal 1 again, and the branch records goal 2.
    Catches: S4 not asked at the Done (goal 2 recorded on entry 1 while it is being solved; the
    top goal's check then fails on entry 2, which is solved, and the kernel fails: "a check
    failed on a solved entry")*)
  val _ = expect "a Done records nothing on an entry taken back"
    "0 by 1[2 by 6[1 by 4[3 by 5[]], 16 by 17[]]]; d 0; T"
    (solve
      [(0, 7, [], [9, 8]), (0, 1, [], [2]), (9, 10, [], [1, 14]), (1, 3, [5], []),
       (1, 4, [], [3]), (3, 5, [], []), (14, 15, [], []), (2, 6, [], [1, 16]), (16, 17, [], [])]
      [] [1, 2]);

  (*An entry recorded again by a step that does not rest on K stays when K is taken back.
    Entry 1 is provisional by rule 3, entry 2 by rule 6, which rests on it.  The top goal's check
    takes entry 1 back (rule 3's trying leaves 5 open), entry 2 with it.  Rule 8 records entry 2
    again, provisional, before rule 4, slower, records entry 1 again; the top goal's check takes
    entry 1 back a second time (rule 4's trying leaves 7 open): entry 2 does not rest on it and
    stays.  No rule solves goal 1.  Catches: the map from an entry to the entries resting on it
    kept from the first take-back (entry 2 taken back by the second, and the kernel fails: "a
    twin that rests on no entry taken back")*)
  val _ = expect "an entry recorded again by a step that does not rest on K stays" "no plan"
    (solve
      [(0, 10, [], [1, 2]), (1, 3, [5], []), (1, 4, [7], [40]), (40, 41, [], [42]),
       (42, 43, [], []), (2, 6, [], [1]), (2, 8, [9], [])]
      [9] [1, 2]);
  val _ = expect "two take-backs, each of entry 1" "1/3, 1/4" (runs_text ());

  (*on_solved is called once a goal's entry is settled, with the conditions as tried: entry 1
    is provisional; the top goal's check runs rule 2's trying, which closes 6, and entry 1 is
    settled and announced then.  Catches: the solution kept as written (1: 6, and c6 in the
    derivation)*)
  val _ = expect "a settled entry is announced with the conditions as tried"
    "0 by 1[1 by 2[c0]]; d 0; T" (solve [(0, 1, [], [1]), (1, 2, [6], [])] [6] [1]);
  val _ = expect "the announcements" "1: 0, 0: " (announced_text ());

  (*The order of a check: a step's own trying, then the entries that it closed.  Entry 1's
    trying leaves 5 open, so entry 1 is taken back; entry 2's trying, which would stop the
    search, never runs.  Catches: the entries closed checked before the step's own trying (the
    search is stopped)*)
  val _ = expect "a check runs the step's own trying before the entries it closed" "no plan"
    (outcome
      {steps = [(0, 1, [], [1]), (1, 2, [5], [2]), (2, 3, [6], [])], closes = [6],
       unconditional = [1, 2], known = [], stop_at = [(2, 3)], key = K I,
       mark_steps = K (K ())} 0);
  val _ = expect "the inner trying never runs" "1/2" (runs_text ());

  (*A chain of k steps below the top goal, the innermost the only one whose condition stays
    open: the top goal's check runs the k + 1 tryings, the outer first.  Catches, for k of 3
    and 5: the entries closed checked first (two runs, 0/1 at the top's Done and k/(k + 1)); for
    k = 1 the two orders run the same tryings*)
  fun chain k =
    (map (fn i => (i, i + 1, [10 + i], if i < k then [i + 1] else [])) (0 upto k),
     map (fn i => 10 + i) (0 upto k - 1), 1 upto k);
  val _ = [1, 3, 5] |> List.app (fn k =>
    let val (steps, closes, unconditional) = chain k in
      expect ("a chain of " ^ string_of_int k ^ " fails") "no plan"
        (solve steps closes unconditional);
      expect ("a chain of " ^ string_of_int k ^ ": the tryings, the outer first")
        (commas (map (fn i => string_of_int i ^ "/" ^ string_of_int (i + 1)) (0 upto k)))
        (runs_text ())
    end);

  (*No waiting cell comes back twice.  The branch of rule 1 closes entry 1 (provisional by rule
    3) and enters goal 2, which may leave conditions; the branch of rule 7 takes entry 1 back at
    the Done of goal 30.  The branches of rules 8 and 11, about to tell goals 9 and 13, are
    parked by S4 at the top goal's Done item: each waits in entry 1 and is set aside under entry
    2, one cell in two lists.  Rule 4 solves goal 1 again: the cells come back; entry 2 is
    needed (rule 1's branch, back, waits in it), so both go on and tell their goals.  When rule
    1's branch waits in entry 2, the cells set aside under entry 2, which have come back already,
    are put back.  Catches: a cell pushed again at that put-back after it has come back (goals 9
    and 13 told twice)*)
  val _ = expect "a waiting cell comes back once"
    "0 by 1[1 by 4[20 by 21[]], 2 by 8[9 by 10[]]]; d 0; T"
    (solve
      [(0, 1, [], [1, 2]), (0, 7, [], [30, 99]), (30, 31, [], [1]), (1, 3, [5], []),
       (1, 4, [], [20]), (20, 21, [], []), (2, 8, [], [9]), (9, 10, [], []),
       (2, 11, [12], [13]), (13, 14, [], [15]), (15, 16, [], [])]
      [] [1]);
  val _ = expect "goals 9 and 13 told once each" "0, 0, 1, 30, 2, 1, 20, 2, 99, 9, 13"
    (told_text ());

  (*Marks: one registered where goal g is told (key) or where its steps are made (steps), live
    while live () holds; whether it counts*)
  fun marked at g live steps closes unconditional =
    let
      val verdict = Unsynchronized.ref (K false);
      fun register (situation: int K.situation) goal =
        if goal = g then verdict := #register situation live else ();
      val r =
        outcome
          {steps = steps, closes = closes, unconditional = unconditional, known = [],
           stop_at = [],
           key = fn situation => fn goal =>
             (if at = "key" then register situation goal else (); goal),
           mark_steps = fn situation => fn goal =>
             if at = "steps" then register situation goal else ()} 0;
    in r ^ "; the mark counts: " ^ Bool.toString (! verdict ()) end;
  (*Rule 1's branch, void (its trying leaves 5 open), enters entry 2; rule 3's branch, valid,
    waits in entry 2, which no rule solves*)
  val second_way_steps =
    [(0, 1, [5], [2]), (0, 3, [], [9, 2]), (9, 10, [], []), (2, 4, [], [6])];

  (*A mark that holds by the second way only: it arises at goal 6, inside entry 2, on the void
    branch.  At the empty queue the first way finds the branch void; the second finds entry 2
    being solved, rule 3's branch waiting in it valid, and the frame inside entry 2 valid.
    Catches: no second way (the mark would not count)*)
  val _ = expect "a mark that holds by the second way only counts"
    "no plan; the mark counts: true" (marked "key" 6 (K true) second_way_steps [] []);

  (*The same mark registered where the steps of entry 2 are made: entry 2 is the entry being
    entered, with no frame inside it.  Catches: a mark of steps registered as one of key (its
    entry would be the top goal's, in which no branch waits: undecided, it does not count)*)
  val _ = expect "a mark registered where steps are made counts by the second way"
    "no plan; the mark counts: true" (marked "steps" 2 (K true) second_way_steps [] []);

  (*A mark withdrawn (live false) is not decided, and its branch's trying is not run.
    Catches: a withdrawn mark decided (it would count, and 0/1 would run)*)
  val _ = expect "a withdrawn mark is not decided"
    "no plan; the mark counts: false"
    (marked "key" 2 (K false) [(0, 1, [4], [2]), (2, 3, [], [9])] [4] []);
  val _ = expect "a withdrawn mark runs no trying" "" (runs_text ());

  (*A confirmation that changes an entry lets the search go on.  Rule 5 records entry 1
    provisional; rule 3's branch takes it up and tells goal 8, which has no rule, where the
    mark arises; rule 6's branch is set aside under entry 1.  At the empty queue the
    confirmation checks entry 1, whose trying leaves 7 open, and takes it back: rule 6's branch
    comes back, tells goal 10 and solves goal 1, and rule 3's branch, back, meets goal 8 again.
    At the next empty queue the mark is valid.  Catches: no work after a confirmation (goal 10
    never told, and the mark undecided)*)
  val _ = expect "a confirmation that takes an entry back lets the search go on"
    "no plan; the mark counts: true"
    (marked "key" 8 (K true)
      [(0, 1, [], [2]), (2, 3, [], [1, 8]), (1, 5, [7], []), (1, 6, [], [10]), (10, 11, [], [])]
      [] [1]);
  val _ = expect "goal 10 is told after the confirmation" "0, 0, 2, 1, 8, 10, 8" (told_text ());
\<close>

text \<open>An entry that was taken back and is solved again: the branch that solves it ends there, as the
  one that went on from the solution taken back is there still, but where one of its goals may
  leave conditions, which may have been solved at another distance since (may_differ).\<close>

ML \<open>
  open T;
  fun runs_text () = commas (map (fn (g, r) => string_of_int g ^ "/" ^ string_of_int r) (ran ()));
  fun told_text () = commas (map string_of_int (rev (! told)));

  (*Goal 1 is solved by rule 2, by rule 3 and by rule 4, one later than the other; the conditions
    of the first two stay open, and the top goal's check takes entry 1 back twice.  The branch
    that went on from the first solution is at the top goal's Done each time, and gives the
    solution with that of rule 4, which has another number of steps.  Catches: a branch that goes
    on from each solution (goal 2 told three times); the solution by the steps of a solution taken
    back*)
  val _ = expect "an entry taken back twice, solved a third time"
    "0 by 1[1 by 4[30 by 7[31 by 8[32 by 9[]]]], 2 by 10[]]; d 0; T"
    (outcome (plain
      [(0, 1, [], [1, 2]), (1, 2, [5], []), (1, 3, [7], [20]), (20, 5, [], [21]), (21, 6, [], []),
       (1, 4, [], [30]), (30, 7, [], [31]), (31, 8, [], [32]), (32, 9, [], []), (2, 10, [], [])]
      [] [0, 1, 2, 20, 21, 30, 31, 32]) 0);
  val _ = expect "both tryings, each once" "1/2, 1/3" (runs_text ());
  val _ = expect "goal 2 is told once" "0, 0, 1, 2, 20, 30, 21, 31, 32" (told_text ());

  (*A loop of two rules beside a rule whose condition stays open: goal i needs 2i or 2i + 1, each
    with goal 0, which is solved; no rule for a goal above m.  Each goal is solved by its third
    rule first and taken back.  The 2 m branches of the loop each tell their goal 2i or 2i + 1;
    goal 0 is told once for each goal from 2 to m, by the branch that goes on from it, and once
    more by the one that waits for goal 0; the top goal is told twice, goal 1 once.  Catches: a
    branch that goes on from each solution of a goal (684 goals for m = 100, 1557 for 200)*)
  fun loop m =
    (plain
      ((~1, 0, [], [1]) :: (0, 1, [], []) ::
        maps (fn i =>
          [(i, 2, [], [2 * i, 0]), (i, 3, [], [2 * i + 1, 0]), (i, 4, [5], [])]) (1 upto m))
      [] (~1 upto 2 * m + 1));
  val _ = [100, 200, 400] |> List.app (fn m =>
    (expect ("a loop of " ^ string_of_int m ^ " goals") "no plan" (outcome (loop m) ~1);
     expect ("the goals told in a loop of " ^ string_of_int m) (string_of_int (3 * m + 3))
       (string_of_int (length (! told)))));

  (*The same loop below goal ~2, which may leave conditions and is under way on every branch of
    the loop, and not the top goal.  Goal ~2 is not solved at another distance, so the branches
    end as above; told counts the branches that come to a goal.  Catches: a goal under way that
    may leave conditions keeps them going, wherever it is solved (may_differ; 685 for m = 100,
    1558 for 200)*)
  fun loop_below m =
    (plain
      ((~1, 5, [], [~2]) :: (~2, 0, [], [1]) :: (0, 1, [], []) ::
        maps (fn i =>
          [(i, 2, [], [2 * i, 0]), (i, 3, [], [2 * i + 1, 0]), (i, 4, [5], [])]) (1 upto m))
      [] (0 upto 2 * m + 1));
  val _ = [100, 200, 400] |> List.app (fn m =>
    (expect ("a loop of " ^ string_of_int m ^ " goals below a goal that may leave conditions")
       "no plan" (outcome (loop_below m) ~1);
     expect ("the goals told in that loop of " ^ string_of_int m) (string_of_int (3 * m + 4))
       (string_of_int (length (! told)))));

  (*A goal of the step that may leave conditions, solved elsewhere since.  Rule 1 needs goal 1,
    which must be solved without conditions, and goal 2, which may leave some, a leap further:
    there the bound on the depth cuts rule 12, and no branch solves entry 2.  Goal 1 is solved
    first by rule 2, whose condition stays open, and taken back at the Done of goal 7; goal 2 is
    solved at the distance 0 meanwhile.  Goal 1 is solved again by rule 3: this branch takes goal
    2 as it is solved.  Catches: the branch ends there as in other steps (no plan)*)
  val _ = expect "a goal still to do was solved at another distance since"
    "0 by 1[1 by 3[10 by 4[11 by 5[]]], 2 by 12[8 by 13[]]]; d 0; T"
    (outcome_within {depth = 4, far = [(1, 2)]} (plain
      [(0, 1, [], [1, 2]), (1, 2, [5], []), (1, 3, [], [10]), (10, 4, [], [11]), (11, 5, [], []),
       (0, 6, [], [7, 99]), (7, 7, [], [1]), (0, 9, [], [2, 98]), (2, 12, [], [8]), (8, 13, [], [])]
      [] [1, 10, 11]) 0);

  (*The same with a goal under way.  Goal 3 cannot be told while goal 2 is under way.  Goal 2 is
    needed a leap further by rule 1; there rule 2 needs goals 1 and 3, which must be solved
    without conditions, and the bound on the depth cuts the chain of rule 8.  Goal 1 is solved
    first by rule 3, whose condition stays open, and the branch waits by WAIT in entry 2.  Goal 2
    is solved at the distance 0, then entry 1 is taken back at the Done of goal 7 and solved again
    by rule 4: goal 2 is not under way for this branch, which solves entry 2.  Catches: only the
    goals still to do looked at (no plan)*)
  val _ = expect "a goal under way was solved at another distance since"
    "0 by 1[2 by 2[1 by 4[10 by 5[]], 3 by 6[]]]; d 0; T"
    (outcome_within {depth = 6, far = [(1, 2)]}
      {steps =
        [(0, 1, [], [2]), (2, 2, [], [1, 3]), (1, 3, [5], []), (1, 4, [], [10]), (10, 5, [], []),
         (3, 6, [], []), (0, 7, [], [2, 98]), (2, 8, [], [8]), (8, 9, [], [9]), (9, 10, [], [13]),
         (13, 11, [], []), (0, 12, [], [7, 99]), (7, 13, [], [70, 1]), (70, 14, [], [71]),
         (71, 15, [], [72]), (72, 16, [], [73]), (73, 17, [], [])],
       closes = [], unconditional = [1, 3, 10, 70, 71, 72, 73], known = [], stop_at = [],
       key = fn {under_way, ...}: int K.situation => fn g =>
         (case (g, find_first (fn (g', _) => g' = 2) under_way) of
           (3, SOME (_, k)) => raise K.WAIT k
         | _ => g),
       mark_steps = K (K ())} 0);
\<close>

text \<open>The checks of the theory that failed, all at once\<close>

ML \<open>T.finish ()\<close>

end
