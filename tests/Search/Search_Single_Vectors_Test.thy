theory Search_Single_Vectors_Test
  imports Search_Kernel_Test
begin

text \<open>The random rule sets of Search_Kernel_Test, each in two forms: the conditions closed at
  the match (an even condition to 0), and the conditions left to tryings that close the even
  ones; under three ways of telling which goals must be solved without conditions: none, all,
  and all but the top goal (the shape of a search of concept_fact).  The two forms give the
  same result in every way; a set where they differ fails.  The kernel asserts that no
  take-back has more roots than tryings found open, and that no check fails on a solved entry,
  nor a twin rests on no entry taken back: a counter here makes sure that tryings of goals that
  must be solved without conditions stayed open, without which a take-back cannot happen.  For
  four sets, the number of goals that the tried form tells is pinned (the vector search found
  them; the mutations change no result there).  Output: search_single_vectors.out.  A theory of
  its own, beside Search_Single_Test: a search that breaks the ML runtime here stops only this
  theory, and the cases there are reported all the same.\<close>

ML \<open>
local
  structure K = Concept_Search_Kernel;
  val lines =
    split_lines (File.read (Path.append (Resources.master_directory \<^theory>)
      (Path.basic "search_vectors.txt")))
    |> filter (fn l => l <> "");
  fun even c = c mod 2 = 0;
  (*the tryings of goals that must be solved without conditions that left a condition open*)
  val open_tryings = Unsynchronized.ref 0;
  fun solve (problem: (int, unit, int, int, int) K.problem) limits =
    \<^try>\<open>
      (case
        Timeout.apply (Time.fromSeconds 60) (K.search problem limits)
          {goal = 0, dist = 0, steps = 0}
       of
        K.Found {conditions, distance, count, ...} =>
          string_of_int distance ^ " " ^ string_of_int count ^ " " ^ V.show (V.dnf conditions)
      | K.Failed _ => "fail")
      catch exn => "exception " ^ Runtime.exn_message exn\<close>;
  (*the result of each form, and the goals that the tried form told*)
  fun forms unconditional line =
    let
      val (_, limits, _, steps) = V.parse line;
      val {max_search_distance, max_leaps, max_solution_number, ...} = limits 0;
      val limits' =
        {max_search_distance = max_search_distance, max_leaps = max_leaps,
         max_solution_number = max_solution_number};
      val told = Unsynchronized.ref 0;
      fun problem f =
        {key = K (fn g => (Unsynchronized.inc told; g)),
         steps = K (fn goal =>
           map_filter (fn (head, s) => if head = goal then SOME (f head s) else NONE) steps),
         solved = K (K ()), simplify = K I, as_written = I, reading = V.reading (fn c => c = 0),
         judged = K (), trace = false, unconditional = unconditional};
      fun at_match _ ({rule, premises, leap, ...}: (int, int, int) K.step) : (int, int, int) K.step =
        {rule = rule, leap = leap, after_unconditional = false, tried = NONE,
         premises = map (fn K.Condition c => K.Condition (if even c then 0 else c) | p => p) premises};
      fun tried head ({rule, premises, leap, ...}: (int, int, int) K.step) : (int, int, int) K.step =
        {rule = rule, leap = leap, after_unconditional = false, premises = premises,
         tried =
          if exists (fn K.Condition _ => true | _ => false) premises then
            SOME (Lazy.lazy (fn () =>
              let
                val conds =
                  map_filter (fn K.Condition c => SOME (if even c then 0 else c) | _ => NONE)
                    premises;
                val _ =
                  if unconditional head andalso exists (fn c => c <> 0) conds
                  then ignore (Unsynchronized.inc open_tryings) else ();
              in (rule, conds) end))
          else NONE};
      val a = solve (problem at_match) limits';
      val _ = told := 0;
      val b = solve (problem tried) limits';
    in (a, b, ! told) end;
  val out = Path.append (Resources.master_directory \<^theory>) (Path.basic "search_single_vectors.out");
  val _ = File.write out "";
  val ways = [("none", K false), ("all", K true), ("all but the top", fn g => g <> 0)];
  (*Sets whose goals told are pinned, by the way, the line, the goals told, and the mutation
    that changes them.  S4 asked before S2 and S3: a branch that S2 or S3 stops waits in an
    entry being solved, which keeps the branches that solve that entry going (284: 131 goals;
    2026: 36).  The count of steps that a branch carries kept at its Done in the place of the
    one read from the table (1180: 19 goals; 2102: 14): the entry closed was solved again by
    another number of steps, and the branch takes its place in the queue by a stale count.  The
    mutations were run when a goal that must be solved without conditions had an entry for each
    distance, and 130, 39, 20 and 16 goals were told; it has one entry for all distances now.
    Since a branch that solves an entry again ends there, an entry that is solved again does not
    have its goals to do told once more: 30 for 37 goals at 2026, 19 for 21 at 1180, 14 for 16 at
    2102, where goal 2 was told only while goal 3 before it in a step stood provisionally, which
    no rule solves*)
  val pinned =
    [("all", 284, 16), ("all", 2026, 30), ("all", 1180, 19), ("all", 2102, 14)];
  val failures = Unsynchronized.ref ([]: string list);
  fun fail msg = Unsynchronized.change failures (cons msg);
  val _ =
    ways |> List.app (fn (way, unconditional) =>
      let
        val _ = open_tryings := 0;
        val differ = Unsynchronized.ref 0;
        val _ =
          lines |> map_index I |> List.app (fn (n, line) =>
            let val (a, b, told) = forms unconditional line in
              if a = b then ()
              else
                (File.append out
                   (way ^ ", line " ^ string_of_int (n + 1) ^ ": at the match " ^ a ^ "; tried " ^
                     b ^ "\n");
                 Unsynchronized.inc differ; ());
              (case find_first (fn (w, l, _) => w = way andalso l = n + 1) pinned of
                SOME (_, _, goals) =>
                  if told = goals then ()
                  else
                    fail (way ^ ", line " ^ string_of_int (n + 1) ^ ": " ^ string_of_int told ^
                      " goals told, not " ^ string_of_int goals)
              | NONE => ())
            end);
      in
        if ! differ = 0 then ()
        else
          fail (way ^ ": the forms differ on " ^ string_of_int (! differ) ^
            " sets (search_single_vectors.out)");
        if way <> "none" andalso ! open_tryings = 0 then
          fail ("no trying of a goal that must be solved without conditions stayed open (" ^
            way ^ ")")
        else ()
      end);
in
  val _ = if null (! failures) then () else error (cat_lines (rev (! failures)));
end
\<close>

end
