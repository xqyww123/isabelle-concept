(*  Title:      Looping_Rules_Test.thy

Where the counter of goals of a call stops a search, the user is told which rules may loop: the
rules that stand more than once on the way to the goal where the search stopped
(Concept_Search.may_loop).  On a goal with a schematic variable, the tactic says that it gave up
only where no instantiation from facts proves the goal either.
*)

theory Looping_Rules_Test
  imports Goal_Bound_Test
begin

text \<open>The rules, beside gs_h, gs_k, gl_h and gl_base of Goal_Bound_Test.
  \<^item> lb_c and lb_h: as gl_base and gl_h, but safe, and the rule that goes on to a larger goal
    leaves a condition too; the conditions differ from goal to goal, so no solution asks for
    all that another asks for.  The condition of a step is tried at its Done, which the loop
    of lb_h never reaches: the loop comes first, and the counter stops the search before any
    solution, as for gl.
  \<^item> lf_c and lf_h: lf_c leaves a condition; lf_h needs m (ln X), which ln_c solves only with a
    condition, and then m (lb X).  The branch of lf_h is dearer once it takes up m (ln X), so
    that the first solution, by lf_c, comes before the loop of lb; the counter then cuts the
    collecting short.
  \<^item> lw_1 to lw_6: six rules on the goal m (lw X), each asking for a goal that nothing proves.  A
    search that the counter stops there has applied no rule twice on any way.
  \<^item> lp: no rule; a premise of the subgoal loops on it.  As a rule, a premise with premises is
    unsafe: each step leaps, and the bound on leaps ends the search before the goal limit.
  \<^item> pc_m and pc_m2 of Goal_Bound_Test with pp_m and pq_m as simp rules: the loop goes through
    the closings of conditions.\<close>

axiomatization lb :: "'a m \<Rightarrow> 'a m" and lbcond :: "'a m \<Rightarrow> bool"
    and lbcond2 :: "'a m \<Rightarrow> bool"
  where lb_c: "lbcond X \<Longrightarrow> m (lb X)"
    and lb_h: "m (lb (gh X)) \<Longrightarrow> lbcond2 X \<Longrightarrow> m (lb X)"

declare lb_c [concept_intro!] and lb_h [concept_intro!]

axiomatization lf :: "'a m \<Rightarrow> 'a m" and ln :: "'a m \<Rightarrow> 'a m"
    and lfcond :: "'a m \<Rightarrow> bool" and lncond :: "'a m \<Rightarrow> bool"
  where lf_c: "lfcond X \<Longrightarrow> m (lf X)"
    and lf_h: "m (ln X) \<Longrightarrow> m (lb X) \<Longrightarrow> m (lf X)"
    and ln_c: "lncond X \<Longrightarrow> m (ln X)"

declare lf_c [concept_intro!] and lf_h [concept_intro!] and ln_c [concept_intro!]

axiomatization lp :: "'a m \<Rightarrow> 'a m"

axiomatization lw :: "'a m \<Rightarrow> 'a m"
    and lq1 :: "'a m \<Rightarrow> 'a m" and lq2 :: "'a m \<Rightarrow> 'a m" and lq3 :: "'a m \<Rightarrow> 'a m"
    and lq4 :: "'a m \<Rightarrow> 'a m" and lq5 :: "'a m \<Rightarrow> 'a m" and lq6 :: "'a m \<Rightarrow> 'a m"
  where lw_1: "m (lq1 X) \<Longrightarrow> m (lw X)"
    and lw_2: "m (lq2 X) \<Longrightarrow> m (lw X)"
    and lw_3: "m (lq3 X) \<Longrightarrow> m (lw X)"
    and lw_4: "m (lq4 X) \<Longrightarrow> m (lw X)"
    and lw_5: "m (lq5 X) \<Longrightarrow> m (lw X)"
    and lw_6: "m (lq6 X) \<Longrightarrow> m (lw X)"

declare lw_1 [concept_intro] and lw_2 [concept_intro] and lw_3 [concept_intro]
  and lw_4 [concept_intro] and lw_5 [concept_intro] and lw_6 [concept_intro]

ML \<open>
structure Looping =
struct
  val out_path =
    Path.append (Resources.master_directory \<^theory>) (Path.basic "looping_rules_test.out");
  val lines = Unsynchronized.ref ([]: string list);
  (*the file is written again after every line: a later failure loses nothing*)
  fun out s =
    (Unsynchronized.change lines (cons s);
     File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

  (*a message with the text of every position replaced by <here>*)
  fun without_positions s =
    (case first_field " (line " s of
      SOME (front, rest) =>
        (case first_field "\")" rest of
          SOME (_, back) => front ^ "<here>" ^ without_positions back
        | NONE => s)
    | NONE => s);

  (*the lines of the messages*)
  fun expect what (expected: string list) messages =
    let val got = maps split_lines messages in
      out (what ^ ":"); List.app (fn s => out ("  " ^ s)) got;
      if got = expected then ()
      else error (what ^ ": expected\n" ^ cat_lines expected ^ "\nbut got\n" ^ cat_lines got)
    end;
end
\<close>

lemma
  fixes X :: "'a m"
  shows True
proof -
  ML_val \<open>
    val ctxt = Context_Position.set_visible true \<^context>;
    fun limited n = Config.put Concept_Search.goal_limit n ctxt;
    val clean = Looping.without_positions o Protocol_Message.clean_output;

    (*the first state of the tactic on a goal, within a limit on the goals, and what it warns
      of*)
    fun tactic_with {instantiate, conditions} n goal =
      let
        val ctxt' = limited n;
        val st = Goal.init (Thm.cterm_of ctxt' (S.goal ctxt' goal));
        val options =
          {instantiate = instantiate, conditions = conditions, max_distance = NONE,
           warn_goal_limit = true};
        val (result, warnings) =
          S.warned (fn () => Seq.pull (Concept_Fact.concept_fact_tac options ctxt' 1 st));
      in (Option.map #1 result, map Looping.without_positions warnings) end;

    (*what the tactic warns of on a goal, within a limit on the goals*)
    fun tactic n goal = #2 (tactic_with {instantiate = true, conditions = true} n goal);

    (*what the attribute gives on a proposition, with what it warns of*)
    fun attribute n goal =
      let
        val ctxt' = limited n;
        val (result, warnings) =
          S.warned (fn () =>
            \<^try>\<open>
              "theorem, premises: " ^
                string_of_int
                  (Thm.nprems_of (Concept_Fact.prove_proposition ctxt' (goal, Position.none)))
              catch ERROR msg => "error: " ^ clean msg\<close>);
      in result :: map Looping.without_positions warnings end;

    (*two rules that loop, nothing found: both are named, the one applied more often first*)
    val gave_up_on_gs =
      ["Tactic concept_fact gave up after searching 40 goals (please increase it by \"declare [[concept_fact_goal_limit = 80]]\")",
      "The following rules may loop:",
      "  \"m (gs (gh ?X)) \<Longrightarrow> m (gs ?X)\"<here>",
      "  \"m (gs (gk ?X)) \<Longrightarrow> m (gs ?X)\"<here>"];
    val _ = Looping.expect "the tactic on m (gs X), 40 goals" gave_up_on_gs (tactic 40 "m (gs X)");
    val _ =
      Looping.expect "the attribute on m (gs X), 40 goals"
        ["error: concept_fact could not prove \"m (gs X)\": it gave up after searching 40 goals (please increase it by \"declare [[concept_fact_goal_limit = 80]]\")",
        "The following rules may loop:",
        "  \"m (gs (gh ?X)) \<Longrightarrow> m (gs ?X)\"<here>",
        "  \"m (gs (gk ?X)) \<Longrightarrow> m (gs ?X)\"<here>"]
        (attribute 40 "m (gs X)");
    (*one rule that loops, without a condition, beside a rule that leaves one: the loop is
      taken first, and the search gives up*)
    val _ =
      Looping.expect "the tactic on m (gl X), 20 goals"
        ["Tactic concept_fact gave up after searching 20 goals (please increase it by \"declare [[concept_fact_goal_limit = 40]]\")",
        "The following rule may loop:",
        "  \"m (gl (gh ?X)) \<Longrightarrow> m (gl ?X)\"<here>"]
        (tactic 20 "m (gl X)");
    val _ =
      Looping.expect "the attribute on m (gl X), 20 goals"
        ["error: concept_fact could not prove \"m (gl X)\": it gave up after searching 20 goals (please increase it by \"declare [[concept_fact_goal_limit = 40]]\")",
        "The following rule may loop:",
        "  \"m (gl (gh ?X)) \<Longrightarrow> m (gl ?X)\"<here>"]
        (attribute 20 "m (gl X)");
    (*a rule that loops, leaving a condition that is tried at its Done: the loop comes first,
      and the search gives up*)
    val _ =
      Looping.expect "the tactic on m (lb X), 6 goals"
        ["Tactic concept_fact gave up after searching 6 goals (please increase it by \"declare [[concept_fact_goal_limit = 12]]\")",
        "The following rule may loop:",
        "  \"\<lbrakk>m (lb (gh ?X)); lbcond2 ?X\<rbrakk> \<Longrightarrow> m (lb ?X)\"<here>"]
        (tactic 6 "m (lb X)");
    (*the same loop after the first solution: found, the collecting cut short*)
    val _ =
      Looping.expect "the tactic on m (lf X), 6 goals"
        ["Tactic concept_fact stopped collecting alternative solutions after searching 6 goals, so the proof obligations it outputs may not be the weakest and may thus be unprovable (please increase it by \"declare [[concept_fact_goal_limit = 12]]\")",
        "The following rule may loop:",
        "  \"\<lbrakk>m (lb (gh ?X)); lbcond2 ?X\<rbrakk> \<Longrightarrow> m (lb ?X)\"<here>"]
        (tactic 6 "m (lf X)");
    val _ =
      Looping.expect "the attribute on m (lf X), 6 goals"
        ["theorem, premises: 1",
        "concept_fact stopped collecting alternative solutions after searching 6 goals, so the premises of the theorem it returns may not be the weakest and may thus be unprovable (please increase it by \"declare [[concept_fact_goal_limit = 12]]\")",
        "The following rule may loop:",
        "  \"\<lbrakk>m (lb (gh ?X)); lbcond2 ?X\<rbrakk> \<Longrightarrow> m (lb ?X)\"<here>"]
        (attribute 6 "m (lf X)");
    (*no rule stands twice on the way: nothing is added*)
    val _ =
      Looping.expect "the tactic on m (lw X), 3 goals"
        ["Tactic concept_fact gave up after searching 3 goals (please increase it by \"declare [[concept_fact_goal_limit = 6]]\")"]
        (tactic 3 "m (lw X)");

    (*a premise of the subgoal that loops: the bound on leaps ends it, nothing is said*)
    val _ =
      Looping.expect "the tactic on a premise that loops, 20 goals" []
        (tactic 20 "(\<And>Y. m (lp (gh Y)) \<Longrightarrow> m (lp Y)) \<Longrightarrow> m (lp X)");
    (*a loop through the closings of conditions: the searches inside the closings go on along
      the way of the step whose condition they close*)
    val _ =
      let
        val p1 =
          ctxt |> Simplifier.add_simp @{thm pp_m} |> Simplifier.add_simp @{thm pq_m}
          |> Simplifier.add_proc \<^simproc>\<open>gb_fact\<close>
          |> GBT_Cases.bounded {goals = 200, closing_goals = 1000000000, depth = 12};
        val (_, way, _) =
          Concept_Search.search_with_way
            {max_distance = NONE, closing = Concept_Search.simplifier (SOME 400)} p1
            (S.goal p1 "m (pc a)");
      in
        Looping.expect "a loop through the closings, 200 goals"
          ["",
          "The following rules may loop:",
          "  \"pq (pf ?X) \<Longrightarrow> m (pc ?X)\"<here>",
          "  \"pp (pf ?X) \<Longrightarrow> m (pc ?X)\"<here>"]
          [clean (Concept_Search.may_loop p1 way)]
      end;

    (*the counting, on ways made by hand; a way is given from the goal of the call down*)
    fun entry user rule : Concept_Reasoner.entry =
      {concept = "m", rule = rule, user = user, safety = Concept_Reasoner.Unsafe,
       pos = Position.none, name = Thm_Name.empty};
    fun named way = [clean (Concept_Search.may_loop ctxt (rev way))];
    val [a, b, c, d] = map (entry true) @{thms gs_h gs_k gl_h lw_1};
    val s = entry false @{thm lw_2};
    (*three at most; the one applied most often first; of those applied equally often, the one
      applied first on the way*)
    val _ = Looping.expect "four rules on a way"
        ["",
        "The following rules may loop:",
        "  \"m (gs (gh ?X)) \<Longrightarrow> m (gs ?X)\"",
        "  \"m (lq1 ?X) \<Longrightarrow> m (lw ?X)\"",
        "  \"m (gl (gh ?X)) \<Longrightarrow> m (gl ?X)\""]
        (named [d, c, b, d, c, b, a, a, a]);
    (*a rule that the system makes is named too, without a position where it has none*)
    val _ =
      Looping.expect "a rule of the system twice"
        ["",
        "The following rule may loop:",
        "  \"m (lq2 ?X) \<Longrightarrow> m (lw ?X)\""]
        (named [s, a, s]);
    val _ = Looping.expect "no rule on the way" [] (named []);

    (*a rule that the system made where a concept was declared is shown with the position of
      that declaration, as the user sees it: the view of the major parent hidden*)
    val view_rule =
      Concept_Reasoner.entries_for ctxt (S.goal ctxt "mon (grp.mon G)")
      |> find_first (not o #user) |> the;
    val _ =
      Looping.expect "a view rule of a declaration twice"
        ["",
        "The following rule may loop:",
        "  \"grp ?\<S> \<Longrightarrow> mon ?\<S>\"<here>"]
        [clean (Concept_Search.may_loop ctxt [view_rule, view_rule])];

    (*m (gs ?Y): the search on the goal as it stands, ?Y fixed, gives up as that on m (gs X),
      and the tactic says so only where no instantiation proves the goal either.  The premise
      m (gs X) of the subgoal proves it; without instantiation the tactic gives up there too,
      so the premise does not end that search.  Each with conditions and without: the search
      on the goal as it stands is then one with conditions or one without*)
    fun outcome_at n how goal =
      let val (st, warnings) = tactic_with how n goal in
        (case st of
          SOME st' => if Thm.no_prems st' then "proved" else "open"
        | NONE => "failed") :: warnings
      end;
    val outcome = outcome_at 40;
    val with_premise = "m (gs X) \<Longrightarrow> m (gs (?Y :: 'a m))";
    val _ =
      [(true, "the tactic"), (false, "the tactic without conditions")]
      |> List.app (fn (conditions, label) =>
        (Looping.expect
          (label ^ " on m (gs ?Y) with the premise m (gs X), no instantiation, 40 goals")
          ("failed" :: gave_up_on_gs)
          (outcome {instantiate = false, conditions = conditions} with_premise);
         Looping.expect (label ^ " on m (gs ?Y) with the premise m (gs X), 40 goals")
          ["proved"] (outcome {instantiate = true, conditions = conditions} with_premise);
         Looping.expect (label ^ " on m (gs ?Y), 40 goals") ("failed" :: gave_up_on_gs)
          (outcome {instantiate = true, conditions = conditions} "m (gs (?Y :: 'a m))")));
    (*m (lf ?Y): the search on the goal as it stands, ?Y fixed, finds a solution and cuts the
      collecting short, as that on m (lf X).  The tactic says so in front of that solution, so
      not where the premise m (lf X) proves the goal by instantiation, which comes first*)
    val lf_premise = "m (lf X) \<Longrightarrow> m (lf (?Y :: 'a m))";
    val _ =
      Looping.expect "the tactic on m (lf ?Y) with the premise m (lf X), no instantiation, 6 goals"
        ["open",
        "Tactic concept_fact stopped collecting alternative solutions after searching 6 goals, so the proof obligations it outputs may not be the weakest and may thus be unprovable (please increase it by \"declare [[concept_fact_goal_limit = 12]]\")",
        "The following rule may loop:",
        "  \"\<lbrakk>m (lb (gh ?X)); lbcond2 ?X\<rbrakk> \<Longrightarrow> m (lb ?X)\"<here>"]
        (outcome_at 6 {instantiate = false, conditions = true} lf_premise);
    val _ =
      Looping.expect "the tactic on m (lf ?Y) with the premise m (lf X), 6 goals"
        ["proved"] (outcome_at 6 {instantiate = true, conditions = true} lf_premise);
  \<close>
  show ?thesis ..
qed

end
