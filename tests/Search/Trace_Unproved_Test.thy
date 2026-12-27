(*the trace of a search without a plan: the entries reached from the top goal along proposals
  and the premises that stayed unproved (concept_trace_unproved_premise_design_2026-12-07); the
  lines printed by the outermost search with conditions only*)
theory Trace_Unproved_Test
  imports Search_Test
begin

section \<open>The kernel\<close>

text \<open>Goals and keys are numbers; a step is (goal, rule, goals of its premises), each premise
  at the distance of its goal, no condition.  The search fails where the top goal 0 stays
  unproved; the list is then (goal, [(rule, premise)]) for each entry reached, in preorder.\<close>

ML \<open>
  structure K = Concept_Search_Kernel;
  val reading: (int, unit, int) K.reading =
    {wrapper = K NONE, trivial = K false, same = op =, at_wrapper = fn (_, (_, l)) => SOME l};
  fun problem key trace steps : (int, unit, int, int, int) K.problem =
    {key = key,
     steps = fn _ => fn goal =>
       steps |> map_filter (fn (head, rule, goals) =>
         if head = goal then
           SOME {rule = rule, premises = map (fn g => K.Subgoal (g, true)) goals, leap = 0, tried = NONE,
                 after_unconditional = false}
         else NONE),
     solved = K (K ()), simplify = K I, as_written = I, reading = reading, judged = K (),
     trace = trace, unconditional = K false};
  val limits =
    {max_search_distance = 100, max_leaps = 20, max_solution_number = 10};
  val top = {goal = 0, dist = 0, steps = 0};
  fun unproved_by key trace steps =
    (case K.search (problem key trace steps) limits top of
      K.Failed (K.No_Plan {unproved, ...}) =>
        SOME (unproved |> map (fn {goal, needs} =>
          (goal, map (fn {rule, premise} => (rule, premise)) needs)))
    | _ => NONE);
  val unproved = unproved_by (K I) true;

  (*a chain: rule 10 on 0 needs 1, rule 11 on 1 needs 2, and 2 has no rule*)
  val _ = \<^assert>
    (unproved [(0, 10, [1]), (1, 11, [2])] = SOME [(0, [(10, 1)]), (1, [(11, 2)]), (2, [])]);
  (*without trace, nothing is recorded*)
  val _ = \<^assert>
    (unproved_by (K I) false [(0, 10, [1]), (1, 11, [2])] = SOME []);

  (*The example of the review (R2.1): R = 10 on T = 0 needs K = 1 and Q = 2; r1 = 11 on K needs
    A = 3, which 13 proves; r2 = 12 on K needs P = 4, which 14 proves through Z = 5, which 15
    proves; Q has no rule.  K is solved, so neither it nor P is listed, in both orders of r1
    and r2*)
  val proves = [(3, 13, []), (4, 14, [5]), (5, 15, [])];
  val _ = \<^assert>
    (unproved ([(0, 10, [1, 2]), (1, 11, [3]), (1, 12, [4])] @ proves) =
      SOME [(0, [(10, 2)]), (2, [])]);
  val _ = \<^assert>
    (unproved ([(0, 10, [1, 2]), (1, 12, [4]), (1, 11, [3])] @ proves) =
      SOME [(0, [(10, 2)]), (2, [])]);

  (*a proposal of a branch that waits: goal 1 cannot be told while goal 0 is under way on its
    branch (WAIT), and goal 0 is never solved.  The branch waits in the entry of goal 0 with
    goal 1, never told, as its premise; that entry is reached already*)
  fun waiting ({under_way, ...}: int K.situation) goal =
    (case (goal, under_way) of
      (1, (0, entry) :: _) => raise K.WAIT entry
    | _ => goal);
  val _ = \<^assert> (unproved_by waiting true [(0, 10, [1])] = SOME [(0, [(10, 1)])]);

  (*an entry appears once: two rules on 0 need goal 1, which needs nothing it can have*)
  val _ = \<^assert>
    (unproved [(0, 10, [1]), (0, 11, [1]), (1, 12, [2])] =
      SOME [(0, [(10, 1), (11, 1)]), (1, [(12, 2)]), (2, [])]);

  (*the proposals at an entry in the order in which they were made, by branches that made an
    entry and by branches that began to wait in one: the order of the rules*)
  val _ = \<^assert>
    (unproved [(0, 10, [1]), (0, 11, [2]), (0, 12, [2]), (0, 13, [1])] =
      SOME [(0, [(10, 1), (11, 2), (12, 2), (13, 1)]), (1, []), (2, [])]);
  val _ = \<^assert>
    (unproved [(0, 10, [1]), (0, 11, [1]), (0, 12, [2])] =
      SOME [(0, [(10, 1), (11, 1), (12, 2)]), (1, []), (2, [])]);
  (*15 waits in the entry of 3, 16 in that of 2, which were made in the other order*)
  val _ = \<^assert>
    (unproved [(0, 10, [3]), (0, 11, [2]), (0, 12, [1]), (1, 15, [3]), (1, 16, [2])] =
      SOME [(0, [(10, 3), (11, 2), (12, 1)]), (3, []), (2, []), (1, [(15, 3), (16, 2)])]);

  (*Steps with a leap: rule 11 puts goal 1 one leap out, so goal 1 has an entry at two
    distances, and each proposes goal 2 by rule 12*)
  fun unproved_leaps steps =
    (case
      K.search
       {key = K I,
        steps = fn _ => fn goal =>
          steps |> map_filter (fn (head, rule, leap, goals) =>
            if head = goal then SOME {rule = rule, premises = map K.Subgoal goals, leap = leap, tried = NONE,
                                      after_unconditional = false}
            else NONE),
        solved = K (K ()), simplify = K I, as_written = I, reading = reading, judged = K (),
        trace = true, unconditional = K false}
       limits top
     of
      K.Failed (K.No_Plan {unproved, ...}) =>
        SOME (unproved |> map (fn {goal, needs} =>
          (goal, map (fn {rule, premise} => (rule, premise)) needs)))
    | _ => NONE);
  val _ = \<^assert>
    (unproved_leaps [(0, 10, 0, [(1, true)]), (0, 11, 1, [(1, false)]), (1, 12, 0, [(2, true)])] =
      SOME [(0, [(10, 1), (11, 1)]), (1, [(12, 2)]), (2, []), (1, [(12, 2)]), (2, [])]);
\<close>


section \<open>The lines of the search\<close>

text \<open>The lines are written to trace_unproved_test.out, one block for each case.\<close>

ML \<open>
  val out = \<^master_dir> + \<^path>\<open>trace_unproved_test.out\<close>;
  val _ = File.write out "";
  fun write name lines = File.append out (cat_lines (("== " ^ name) :: lines) ^ "\n");
  val ctxt = Config.put Concept_Type.trace true \<^context>;
  (*the lines of the new kind, and the line of the head*)
  fun unproved_lines lines =
    filter (fn line =>
      String.isPrefix "concept_fact: a rule" line orelse
      String.isSubstring "\" has no solution" line) lines;
  fun searched closing s =
    S.traced (fn () =>
      ignore (Concept_Search.search {max_distance = NONE, closing = closing} ctxt (S.goal ctxt s)));

  (*section 6 of the design, example 2: a premise under a wrapper, printed as the rule writes it*)
  val lines = searched Concept_Search.lookup_only "grp (gprod J K)";
  val _ = write "a premise under a wrapper" lines;
  val _ =
    \<^assert> (member (op =) lines "concept_fact: the goal \"grp (gprod J K)\" has no solution");
  val _ = \<^assert>
    (exists (fn l =>
      String.isPrefix "concept_fact: a rule" l andalso
      String.isSuffix
        (" for \"grp (gprod J K)\" needs \"\<And>i. i \<in> J \<Longrightarrow> grp (K i)\", " ^
          "which was not proved automatically") l)
      lines);

  (*a goal written eta-long: the lines are those of its beta-eta normal form, and show that*)
  val long = searched Concept_Search.lookup_only "grp (gprod {i. L i} (\<lambda>i. K i))";
  val _ = write "a goal written eta-long" long;
  val _ = \<^assert> (long = searched Concept_Search.lookup_only "grp (gprod (Collect L) K)");
  val _ =
    \<^assert> (member (op =) long
      "concept_fact: the goal \"grp (gprod (Collect L) K)\" has no solution");

  (*for a caller that goes on after the search: search_with_way says nothing of finding no
    plan; what it hands back says the same lines, each term shown as the caller tells it*)
  val handed: ((term -> term) -> unit) Unsynchronized.ref = Unsynchronized.ref (K ());
  val quiet =
    S.traced (fn () =>
      handed :=
        #3 (Concept_Search.search_with_way
          {max_distance = NONE, closing = Concept_Search.lookup_only} ctxt
          (S.goal ctxt "grp (gprod J K)")));
  val _ = \<^assert> (null (unproved_lines quiet));
  val _ = \<^assert> (unproved_lines (S.traced (fn () => ! handed I)) = unproved_lines lines);
  val schematic = Term.map_aterms (fn Free ("J", T) => Var (("J", 0), T) | t => t);
  val shown = S.traced (fn () => ! handed schematic);
  val _ = write "the lines handed back, J shown as ?J" shown;
  val _ =
    \<^assert> (member (op =) shown "concept_fact: the goal \"grp (gprod ?J K)\" has no solution");

  (*the attribute fixes the schematic variables of its proposition for the search; where the
    call fails, the lines show them as they were written*)
  val of_attribute =
    S.traced (fn () =>
      ignore (try (Concept_Fact.prove_proposition ctxt) ("grp (?F a)", Position.none)));
  val _ = write "the attribute on a proposition with a schematic variable" of_attribute;
  val _ =
    \<^assert> (member (op =) of_attribute "concept_fact: the goal \"grp (?F a)\" has no solution");

  (*with concept_fact_trace or concept_extraction_trace, the cache neither gives nor records
    (15 of 8.1 of the plan of the cache)*)
  val gprod = S.goal ctxt "grp (gprod J K)";
  fun twice first second =
    let
      val made = Unsynchronized.ref 0;
      val ctxt' = Concept_Search.count_made_for_tests made (Config.put Concept_Type.trace false ctxt);
      val lines =
        #1 (Concept.with_concept_cache (fn c => fn () =>
          let
            fun search c' =
              ignore (Concept_Search.search {max_distance = NONE, closing = Concept_Search.lookup_only}
                c' gprod);
            val _ = search (first c);
          in (S.traced (fn () => search (second c)), c) end) ctxt' ());
    in (lines, ! made) end;
  val traced = Config.put Concept_Type.trace true;
  val extraction = Config.put Concept_Reasoner.extraction_trace true;
  (*recorded without the trace: the search with the trace is made and says what it says alone*)
  val (lines15, made15) = twice I traced;
  val _ = \<^assert> (made15 = 1);
  val _ = \<^assert> (unproved_lines lines15 = unproved_lines lines);
  (*made with a trace: not recorded, so the search without it is made*)
  val _ = \<^assert> (#2 (twice traced I) = 1);
  val _ = \<^assert> (#2 (twice extraction I) = 1);
  (*the control: of two searches without a trace only the first is made*)
  val _ = \<^assert> (#2 (twice I I) = 1);
  (*each line once*)
  val _ = \<^assert> (not (has_duplicates (op =) (unproved_lines lines)));

  (*a search without conditions, as the simplifier's: no line*)
  val lines' =
    S.traced (fn () =>
      ignore (Concept_Search.search_unconditional Concept_Search.lookup_only ctxt
        (S.goal ctxt "grp (gprod J K)")));
  val _ = write "a search without conditions" lines';
  val _ = \<^assert> (null (unproved_lines lines'));

  (*A rule that does not apply: sub_cyclic, whose premise is the goal.  The outermost search
    with conditions says so; has_applicable_rule, which is no search, and a search without
    conditions do not*)
  fun dropped lines = filter (String.isSubstring "does not apply") lines;
  val sub = S.goal ctxt "grp (sub G H)";
  val by_search = searched Concept_Search.lookup_only "grp (sub G H)";
  val by_rule =
    S.traced (fn () => ignore (Concept_Search.has_applicable_rule ctxt [] sub));
  val by_unconditional =
    S.traced (fn () =>
      ignore (Concept_Search.search_unconditional Concept_Search.lookup_only ctxt sub));
  val _ = write "a rule that does not apply, in the outermost search" (dropped by_search);
  val _ = write "has_applicable_rule" (dropped by_rule);
  val _ = write "a search without conditions" (dropped by_unconditional);
  val _ = \<^assert> (not (null (dropped by_search)));
  val _ = \<^assert> (null (dropped by_rule));
  val _ = \<^assert> (null (dropped by_unconditional));
\<close>

text \<open>A goal reached at two distances: twd_a and twd_b give grp (twd G) from grp (tpd G), and
  nothing gives grp (tqd G).  twd_b also needs grp G, the fact of the lemma below, which is
  discharged at the match.\<close>

axiomatization twd :: "'a grp \<Rightarrow> 'a grp" and tpd :: "'a grp \<Rightarrow> 'a grp"
    and tqd :: "'a grp \<Rightarrow> 'a grp"
  where twd_a: "grp (tpd G) \<Longrightarrow> grp (twd G)"
    and twd_b: "grp G \<Longrightarrow> grp (tpd G) \<Longrightarrow> grp (twd G)"
    and tpd_q: "grp (tqd G) \<Longrightarrow> grp (tpd G)"

declare twd_a [concept_intro!] and twd_b [concept_intro] and tpd_q [concept_intro!]

text \<open>A goal proved, with grp G a rule of the context: the rule applied and no failure line.
  The other cases that need that fact.\<close>

lemma
  fixes G :: "'a grp"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = Config.put Concept_Type.trace true \<^context>;
    val proved =
      S.traced (fn () =>
        ignore (Concept_Search.search {max_distance = NONE, closing = Concept_Search.lookup_only}
          ctxt (S.goal ctxt "cgrp (center G)")));
    val _ = write "a goal proved" proved;
    val _ = \<^assert> (null (unproved_lines proved));
    fun applied lines = filter (String.isPrefix "concept_fact: applied the rule ") lines;
    val center = the_single (applied proved);
    val _ = \<^assert> (String.isPrefix
      "concept_fact: applied the rule \"grp ?G \<Longrightarrow> cgrp (center ?G)\"" center);
    val _ = \<^assert> (String.isSuffix
      " to \"cgrp (center G)\"; this step leaves no conditions" center);

    (*The parent does not repeat its child's condition.  The caller chooses when to report.*)
    val goal = S.goal ctxt "cgrp (center (sub G H))";
    val ((_, _, report), pending) = S.captured (fn () =>
      Concept_Search.search_with_way S.options ctxt goal);
    val _ = \<^assert> (null (applied pending));
    val taken = applied (S.traced (fn () => report I));
    val _ = write "a rule and the rule of its premise" taken;
    val _ = \<^assert> (length taken = 2 andalso
      String.isSuffix " to \"cgrp (center (sub G H))\"; this step leaves no conditions" (hd taken) andalso
      String.isSuffix (" to \"grp (sub G H)\"; this step leaves one condition: " ^
        "\"H \<subseteq> carrier\<^bsub>G\<^esub>\"") (nth taken 1));
    val _ = \<^assert> (null (applied (S.traced (fn () =>
      Concept_Search.search_unconditional Concept_Search.lookup_only ctxt
        (S.goal ctxt "cgrp (center G)")))));

    (*the line of a goal tried in its form: the outermost search prints it, a search without
      conditions does not*)
    fun form_lines lines = filter (String.isSubstring "also tried in its simplified form") lines;
    val pam = S.goal ctxt "mon (grp.mon (pam.grp G H))";
    val by_search =
      S.traced (fn () =>
        ignore (Concept_Search.search {max_distance = NONE, closing = Concept_Search.lookup_only}
          ctxt pam));
    val by_unconditional =
      S.traced (fn () =>
        ignore (Concept_Search.search_unconditional Concept_Search.lookup_only ctxt pam));
    val _ = write "the form of a goal, in the outermost search" (form_lines by_search);
    val _ =
      write "the form of a goal, in a search without conditions" (form_lines by_unconditional);
    val _ = \<^assert> (not (null (form_lines by_search)));
    val _ = \<^assert> (null (form_lines by_unconditional));

    (*twd_a puts grp (tpd G) at the distance of the goal, twd_b, unsafe, one leap out: grp (tpd G)
      has an entry at two distances, each with the line of tpd_q, which is printed once*)
    val twice =
      S.traced (fn () =>
        ignore (Concept_Search.search {max_distance = NONE, closing = Concept_Search.lookup_only}
          ctxt (S.goal ctxt "grp (twd G)")));
    val _ = write "a goal at two distances" twice;
    val _ = \<^assert> (null (applied twice));
    val alternatives = applied (S.traced (fn () =>
      Concept_Search.search S.options ctxt (S.goal ctxt "cgrp (quo G H)")));
    val _ = write "two alternatives" alternatives;
    val _ = \<^assert> (length alternatives = 2 andalso
      forall (fn c => exists (String.isSuffix ("this step leaves one condition: " ^ quote c))
        alternatives) ["cyclic H", "central G H"]);
    val _ = \<^assert>
      (length (filter (String.isSubstring " for \"grp (tpd G)\" needs \"grp (tqd G)\"") twice) = 1);
    val _ = \<^assert>
      (length (filter (String.isSubstring " for \"grp (twd G)\" needs \"grp (tpd G)\"") twice) = 2);
  \<close>
  show ?thesis ..
qed

section \<open>The trace of the method and the attribute\<close>

axiomatization twr :: "nat \<Rightarrow> nat grp" and twp :: "nat \<Rightarrow> bool"
  where twr_rule: "twp n \<Longrightarrow> twp 0 \<Longrightarrow> grp (twr n)"
declare twr_rule [concept_intro]

ML_val \<open>
local
  val ctxt = Config.put Concept_Type.trace true \<^context>;
  fun method c s =
    Concept_Fact.concept_fact_tac
      {instantiate = true, conditions = true, max_distance = NONE, warn_goal_limit = true}
      c 1 (Goal.init (Thm.cterm_of c (S.goal c s))) |> Seq.pull;
  val suffix = " to \"grp (twr ?n)\"; this step leaves 2 conditions: \"twp ?n\", \"twp 0\"";
  fun applied lines = filter (String.isPrefix "concept_fact: applied the rule ") lines;
  (*The first result instantiates the goal. Only the next uses twr_rule.*)
  val (first, lines) = S.captured (fn () => method ctxt "grp (twr 3) \<Longrightarrow> grp (twr ?n)");
  val (st, rest) = the first;
  val (second, fallback) = S.captured (fn () => Seq.pull rest);
  val attr = S.traced (fn () =>
    Concept_Fact.prove_proposition ctxt ("grp (twr ?n)", Position.none));
  val (failed, reason) = S.captured (fn () => method ctxt "twp 7");
  val local_rule = applied (S.traced (fn () =>
    method ctxt "grp (twr ?n) \<Longrightarrow> grp (twr ?n)"));
  val wrapped = applied (S.traced (fn () => Concept_Search.search S.options ctxt
    (S.goal ctxt "cgrp (prod (\<lambda>j. dir (A (i::nat)) (K j)))")));
in
  val _ = write "the result after instantiation" (applied fallback);
  val _ = write "not a concept fact" reason;
  val _ = write "a premise with a schematic variable" local_rule;
  val _ = write "a binder beside a free of the same name" wrapped;
  val _ = \<^assert> (local_rule = ["concept_fact: applied the rule \"grp (twr ?n)\" to " ^
    "\"grp (twr ?n)\"; this step leaves no conditions"]);
  val _ = \<^assert> (length wrapped = 2 andalso String.isSuffix
    (" to \"cgrp (dir (A i) (K ia))\"; this step leaves one condition: \"cyclic (K ia)\"")
    (nth wrapped 1));
  val _ = \<^assert> (Thm.no_prems st andalso null (applied lines));
  val _ = \<^assert> (Thm.nprems_of (#1 (the second)) = 2);
  val _ = \<^assert> (String.isSuffix suffix (the_single (applied fallback)));
  val _ = \<^assert> (String.isSuffix suffix (the_single (applied attr)));
  val _ = \<^assert> (is_none failed andalso
    reason = ["concept_fact: the goal \"twp 7\" is not a concept fact"]);
  val _ = \<^assert> (null (S.traced (fn () => method \<^context> "twp 7")));
  val _ = \<^assert> (null (S.traced (fn () =>
    try (Concept_Fact.prove_proposition ctxt) ("twp 7", Position.none))));
end
\<close>

end
