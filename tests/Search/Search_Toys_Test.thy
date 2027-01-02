theory Search_Toys_Test
  imports Search_Test
begin

text \<open>The toys of the measurement of one search (EWC 8.7; concept B2's measuring agent, port/b2lazy:
  toys/gen_toys.py, decided/toys/chk/Toys_FS.thy and Toys_FJ.thy), each run once as the package runs
  it: one search, with the memo of the search used at the match.  Each is pinned at what that form
  gave in the measurement (cslh19, 2026-12-08 and 2026-12-09): whether the goal is proved; the
  conclusions of the subgoals left; the goals that the call tells; the runs of the closing on the
  conditions, by whether they closed the condition (one that ends at its goal bound counts as
  open; the measurement counted it apart); and what the user is told, without the positions of
  rules.  Also pinned: the searches that the cache does not give, which count the searches inside
  closings too (the measurement counted the outermost ones).  Above each toy: what it shows, in
  the words of its source; the toy's own expectation over the three forms; and what was measured
  at the match (the conditions of a step closed where it is matched), tried at the Done (each
  trying run at the Done of its step), and in one search without the memo used at the match (B2's
  single+rc; dy3's single).  In the measurement a goal that must be solved without conditions had
  an entry of the table for each distance; it has one for all distances now, and a provisional
  entry serves them all.  Where that changes what a toy gives, the comment above the toy ends
  with it.  V1 to V17, JR, F, FJ, A1 and the like name the examples
  of the sources that single_consolidated_spec.md (A.16) lists.  In the running example, (R) is
  the goal of crI, (P1) and (P2) are the goals of ringI, (D) is the goal that c_r solves, and L1,
  L2 are the laws, which are conditions.  The structures are values of the concept tc; the rules
  are axioms of the toy, declared concept_intro! unless the toy says otherwise.  Output:
  search_toys_test.out.\<close>

concept 'a tc = tcar :: "'a set" + tone :: 'a
  + assumes tunit: "tone \<in> tcar"

ML \<open>
structure Toy =
struct

val clean = Protocol_Message.clean_output;
(*a term in Isabelle's own printing, without the uncheck phases of packages*)
fun shown ctxt t =
  clean (Pretty.string_of
    (Syntax.unparse_term ctxt (singleton (Proof_Context.standard_term_uncheck ctxt) t)));
fun out thy = Path.append (Resources.master_directory thy) (Path.basic "search_toys_test.out");
fun start thy = File.write (out thy) "";
fun note thy line = File.append (out thy) (line ^ "\n");

fun fact_tac md warn ctxt =
  Concept_Fact.concept_fact_tac
    {instantiate = true, conditions = true, max_distance = md, warn_goal_limit = warn} ctxt 1;
fun method "simp" ctxt = CHANGED_PROP (asm_full_simp_tac ctxt 1)
  | method "concept_fact" ctxt = fact_tac NONE false ctxt
  | method "concept_fact (warn)" ctxt = fact_tac NONE true ctxt
  | method "concept_fact0" ctxt = fact_tac (SOME 0) false ctxt
  | method "concept_fact1" ctxt = fact_tac (SOME 1) false ctxt
  | method m _ = error ("unknown method " ^ m);

fun put_config ("concept_fact_condition_solver_goal_limit", n) =
      Config.put Concept_Search.condition_solver_goal_limit n
  | put_config ("concept_fact_max_search_distance", n) =
      Config.put Concept_Search.max_search_distance n
  | put_config ("concept_fact_goal_limit", n) = Config.put Concept_Search.goal_limit n
  | put_config ("concept_fact_max_solution_number", n) =
      Config.put Concept_Search.max_solution_number n
  | put_config (c, _) = error ("unknown config " ^ c);

(*a text without the positions of rules, " (line n of \"file\")"*)
fun no_positions s =
  let val (text, rest) = Substring.position " (line " (Substring.full s) in
    if Substring.isEmpty rest then s
    else
      let val (_, after) = Substring.position "\")" rest in
        Substring.string text ^
          (if Substring.isEmpty after then ""
           else no_positions (Substring.string (Substring.triml 2 after)))
      end
  end;

(*a text on one line, without the positions of rules*)
fun one_line s =
  let val words = space_explode " " (implode (map (fn "\n" => " " | c => c) (Symbol.explode s)))
  in space_implode " " (filter_out (fn w => w = "") words) |> no_positions end;

(*what the user is told while f runs in this thread (S.warned, S.captured of Search_Test): the
  warnings, then the tracing, a line for each line of a message*)
fun told f =
  let
    val ((r, traced), warnings) = S.warned (fn () => S.captured (fn () => Exn.result f ()));
    fun lines kind = maps (fn m => map (fn l => kind ^ ": " ^ one_line l) (split_lines m));
  in (r, lines "warning" warnings @ lines "tracing" traced) end;

(*the context of a run, with the cache of searches on or off*)
fun context thy config cache =
  let
    val ctxt0 =
      Proof_Context.init_global thy |> fold put_config config
      |> Config.put Concept_Search.cache_for_tests cache;
    val T = Syntax.read_typ ctxt0 "'a tc";
  in #2 (Proof_Context.add_fixes [(Binding.name "T", SOME T, NoSyn)] ctxt0) end;

(*the counters of a call: goals, simplifier steps, closings that closed and that did not,
  and searches that the cache does not give (none where the cache is off); the last always
  last*)
fun counted f ctxt =
  let
    val made = Unsynchronized.ref 0;
    val goals = Unsynchronized.ref 0;
    val held = Unsynchronized.ref 0;
    val opened = Unsynchronized.ref 0;
    val (ctxt', steps) =
      ctxt |> Concept_Search.count_made_for_tests made |> Concept_Search.count_goals_for_tests goals
      |> Concept_Search.count_closings_for_tests {held = held, opened = opened}
      |> Simp_Steps.meter;
    val (r, msgs) = told (fn () => f ctxt');
  in
    (r, "goals " ^ string_of_int (! goals) ^ "; steps " ^ string_of_int (steps ()) ^
      "; closings " ^ string_of_int (! held) ^ " held, " ^ string_of_int (! opened) ^
      " open; searches " ^ string_of_int (! made), msgs)
  end;

(*the goal of a chain of p_rq of depth k: the facts and the conclusion; the condition p_id of
  the outermost or of the innermost step is not among the facts*)
fun chain p k which =
  let
    fun term 0 = "T"
      | term 1 = p ^ "_rq T i1"
      | term j = p ^ "_rq (" ^ term (j - 1) ^ ") i" ^ string_of_int j;
    fun fact j =
      p ^ "_id i" ^ string_of_int j ^ " " ^ (if j = 1 then "T" else "(" ^ term (j - 1) ^ ")");
    val open_one = if which = "outer" then k else 1;
  in
    {facts = "tc T" :: map fact (filter (fn j => j <> open_one) (1 upto k)),
     concl = "tc (" ^ term k ^ ")"}
  end;

(*a run: the goal by the method; its line and what the user is told*)
fun run thy {facts, concl, method = m, config} cache =
  let
    val ctxt = context thy config cache;
    val goal = space_implode " \<Longrightarrow> " (facts @ [concl]);
    val st = Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt goal));
    val (result, counts, msgs) =
      counted (fn ctxt' =>
        Timeout.apply (Time.fromSeconds 120) (fn () => SINGLE (method m ctxt') st) ()) ctxt;
    val outcome =
      (case result of
        Exn.Res (SOME st') =>
          if Thm.no_prems st' then "proved"
          else
            "left " ^ string_of_int (Thm.nprems_of st') ^ ": " ^
              space_implode " ; " (Thm.prems_of st' |> map (fn prem =>
                one_line (shown ctxt (Logic.strip_imp_concl prem))))
      | Exn.Res NONE => "failed"
      | Exn.Exn exn => "EXCEPTION " ^ one_line (clean (Runtime.exn_message exn)));
  in (outcome ^ "; " ^ counts) :: map (fn l => "  told | " ^ l) msgs end;

(*the attribute concept_fact on a proposition*)
fun attribute thy prop cache =
  let
    val ctxt = context thy [] cache;
    val (r, counts, msgs) =
      counted (fn ctxt' => Concept_Fact.prove_proposition ctxt' (prop, Position.none)) ctxt;
    val outcome =
      (case r of
        Exn.Res th => "proved: " ^ one_line (shown ctxt (Thm.prop_of th))
      | Exn.Exn exn => "error: " ^ one_line (clean (Runtime.exn_message exn)));
  in (outcome ^ "; " ^ counts) :: map (fn l => "  told | " ^ l) msgs end;

val failures = Unsynchronized.ref ([]: string list);
(*the lines of a run without the searches that the cache does not give*)
fun without_searches (line :: lines) =
      Substring.string (#1 (Substring.position "; searches " (Substring.full line))) :: lines
  | without_searches [] = [];
(*A run with the cache of searches on, written, and checked against what was measured where that
  is given; and with the cache off, which must give the same but for the searches that the cache
  does not give (EWC 8.7: with take-backs, the same result, goals and steps either way)*)
fun check thy name run expected =
  let
    val lines = run true;
    val off = run false;
  in
    note thy (name ^ " | " ^ hd lines); List.app (note thy) (tl lines);
    (case expected of
      SOME e => if e = lines then () else Unsynchronized.change failures (cons name)
    | NONE => ());
    if without_searches lines = without_searches off then ()
    else
      (note thy (name ^ " without the cache | " ^ hd off);
       Unsynchronized.change failures (cons (name ^ " without the cache")))
  end;
fun finish () =
  if null (! failures) then ()
  else error ("Failed toys: " ^ commas (rev (! failures)) ^ "; see search_toys_test.out");

end;
\<close>

axiomatization v1_a :: "'a tc \<Rightarrow> 'a tc"
  and v1_b :: "'a tc \<Rightarrow> 'a tc"
  and v1_c :: "'a tc \<Rightarrow> 'a tc"
  and v1_d :: "'a tc \<Rightarrow> 'a tc"
  and v1_e :: "'a tc \<Rightarrow> 'a tc"
  and v1_dd :: "'a tc \<Rightarrow> 'a tc"
  and v1_ee :: "'a tc \<Rightarrow> 'a tc"
  and v1_cc :: "'a tc \<Rightarrow> 'a tc"
  and v1_L1 :: "'a tc \<Rightarrow> bool"
  and v1_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v1_crI: "tc (v1_b x) \<Longrightarrow> tc (v1_c x) \<Longrightarrow> tc (v1_a x)"
  and v1_ringI: "tc (v1_d x) \<Longrightarrow> tc (v1_e x) \<Longrightarrow> v1_L1 x \<Longrightarrow> v1_L2 x \<Longrightarrow> tc (v1_b x)"
  and v1_d_r: "tc (v1_dd x) \<Longrightarrow> tc (v1_d x)"
  and v1_e_r: "tc (v1_ee x) \<Longrightarrow> tc (v1_e x)"
  and v1_c_r: "tc (v1_cc x) \<Longrightarrow> tc (v1_c x)"

declare v1_crI [concept_intro!]

declare v1_ringI [concept_intro!]

declare v1_d_r [concept_intro!]

declare v1_e_r [concept_intro!]

declare v1_c_r [concept_intro!]

axiomatization v2_a :: "'a tc \<Rightarrow> 'a tc"
  and v2_b :: "'a tc \<Rightarrow> 'a tc"
  and v2_c :: "'a tc \<Rightarrow> 'a tc"
  and v2_d :: "'a tc \<Rightarrow> 'a tc"
  and v2_e :: "'a tc \<Rightarrow> 'a tc"
  and v2_dd :: "'a tc \<Rightarrow> 'a tc"
  and v2_ee :: "'a tc \<Rightarrow> 'a tc"
  and v2_cc :: "'a tc \<Rightarrow> 'a tc"
  and v2_L1 :: "'a tc \<Rightarrow> bool"
  and v2_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v2_crI: "tc (v2_b x) \<Longrightarrow> tc (v2_c x) \<Longrightarrow> tc (v2_a x)"
  and v2_ringI: "tc (v2_d x) \<Longrightarrow> tc (v2_e x) \<Longrightarrow> v2_L1 x \<Longrightarrow> v2_L2 x \<Longrightarrow> tc (v2_b x)"
  and v2_d_r: "tc (v2_dd x) \<Longrightarrow> tc (v2_d x)"
  and v2_e_r: "tc (v2_ee x) \<Longrightarrow> tc (v2_e x)"
  and v2_c_r: "tc (v2_cc x) \<Longrightarrow> tc (v2_c x)"

declare v2_crI [concept_intro!]

declare v2_ringI [concept_intro!]

declare v2_d_r [concept_intro!]

declare v2_e_r [concept_intro!]

declare v2_c_r [concept_intro!]

axiomatization v3_a :: "'a tc \<Rightarrow> 'a tc"
  and v3_b :: "'a tc \<Rightarrow> 'a tc"
  and v3_c :: "'a tc \<Rightarrow> 'a tc"
  and v3_d :: "'a tc \<Rightarrow> 'a tc"
  and v3_e :: "'a tc \<Rightarrow> 'a tc"
  and v3_dd :: "'a tc \<Rightarrow> 'a tc"
  and v3_ee :: "'a tc \<Rightarrow> 'a tc"
  and v3_cc :: "'a tc \<Rightarrow> 'a tc"
  and v3_L1 :: "'a tc \<Rightarrow> bool"
  and v3_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v3_crI: "tc (v3_b x) \<Longrightarrow> tc (v3_c x) \<Longrightarrow> tc (v3_a x)"
  and v3_ringI: "tc (v3_d x) \<Longrightarrow> tc (v3_e x) \<Longrightarrow> v3_L1 x \<Longrightarrow> v3_L2 x \<Longrightarrow> tc (v3_b x)"
  and v3_d_r: "tc (v3_dd x) \<Longrightarrow> tc (v3_d x)"
  and v3_e_r: "tc (v3_ee x) \<Longrightarrow> tc (v3_e x)"
  and v3_c_r: "tc (v3_cc x) \<Longrightarrow> tc (v3_c x)"

declare v3_crI [concept_intro!]

declare v3_ringI [concept_intro!]

declare v3_d_r [concept_intro!]

declare v3_e_r [concept_intro!]

declare v3_c_r [concept_intro!]

axiomatization v4_a :: "'a tc \<Rightarrow> 'a tc"
  and v4_b :: "'a tc \<Rightarrow> 'a tc"
  and v4_c :: "'a tc \<Rightarrow> 'a tc"
  and v4_d :: "'a tc \<Rightarrow> 'a tc"
  and v4_e :: "'a tc \<Rightarrow> 'a tc"
  and v4_dd :: "'a tc \<Rightarrow> 'a tc"
  and v4_ee :: "'a tc \<Rightarrow> 'a tc"
  and v4_cc :: "'a tc \<Rightarrow> 'a tc"
  and v4_L1 :: "'a tc \<Rightarrow> bool"
  and v4_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v4_crI: "tc (v4_b x) \<Longrightarrow> tc (v4_c x) \<Longrightarrow> tc (v4_a x)"
  and v4_ringI: "tc (v4_d x) \<Longrightarrow> tc (v4_e x) \<Longrightarrow> v4_L1 x \<Longrightarrow> v4_L2 x \<Longrightarrow> tc (v4_b x)"
  and v4_d_r: "tc (v4_dd x) \<Longrightarrow> tc (v4_d x)"
  and v4_e_r: "tc (v4_ee x) \<Longrightarrow> tc (v4_e x)"
  and v4_c_r: "tc (v4_cc x) \<Longrightarrow> tc (v4_c x)"

declare v4_crI [concept_intro!]

declare v4_ringI [concept_intro!]

declare v4_d_r [concept_intro!]

declare v4_e_r [concept_intro!]

declare v4_c_r [concept_intro!]

axiomatization v5_a :: "'a tc \<Rightarrow> 'a tc"
  and v5_b :: "'a tc \<Rightarrow> 'a tc"
  and v5_c :: "'a tc \<Rightarrow> 'a tc"
  and v5_d :: "'a tc \<Rightarrow> 'a tc"
  and v5_e :: "'a tc \<Rightarrow> 'a tc"
  and v5_dd :: "'a tc \<Rightarrow> 'a tc"
  and v5_ee :: "'a tc \<Rightarrow> 'a tc"
  and v5_cc :: "'a tc \<Rightarrow> 'a tc"
  and v5_r :: "'a tc \<Rightarrow> 'a tc"
  and v5_rr :: "'a tc \<Rightarrow> 'a tc"
  and v5_r1 :: "'a tc \<Rightarrow> 'a tc"
  and v5_r2c :: "'a tc \<Rightarrow> 'a tc"
  and v5_L1 :: "'a tc \<Rightarrow> bool"
  and v5_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v5_crI: "tc (v5_b x) \<Longrightarrow> tc (v5_c x) \<Longrightarrow> tc (v5_a x)"
  and v5_ringI: "tc (v5_d x) \<Longrightarrow> tc (v5_e x) \<Longrightarrow> v5_L1 x \<Longrightarrow> v5_L2 x \<Longrightarrow> tc (v5_b x)"
  and v5_d_r: "tc (v5_dd x) \<Longrightarrow> tc (v5_d x)"
  and v5_e_r: "tc (v5_ee x) \<Longrightarrow> tc (v5_e x)"
  and v5_c_r: "tc (v5_cc x) \<Longrightarrow> tc (v5_c x)"
  and v5_r2: "tc (v5_r x) \<Longrightarrow> tc (v5_b x)"
  and v5_r_r: "tc (v5_r1 x) \<Longrightarrow> tc (v5_r x)"
  and v5_r1_r: "tc (v5_r2c x) \<Longrightarrow> tc (v5_r1 x)"
  and v5_r2c_r: "tc (v5_rr x) \<Longrightarrow> tc (v5_r2c x)"

declare v5_crI [concept_intro!]

declare v5_ringI [concept_intro!]

declare v5_d_r [concept_intro!]

declare v5_e_r [concept_intro!]

declare v5_c_r [concept_intro!]

declare v5_r2 [concept_intro!]

declare v5_r_r [concept_intro!]

declare v5_r1_r [concept_intro!]

declare v5_r2c_r [concept_intro!]

axiomatization v6_a :: "'a tc \<Rightarrow> 'a tc"
  and v6_b :: "'a tc \<Rightarrow> 'a tc"
  and v6_c :: "'a tc \<Rightarrow> 'a tc"
  and v6_d :: "'a tc \<Rightarrow> 'a tc"
  and v6_e :: "'a tc \<Rightarrow> 'a tc"
  and v6_dd :: "'a tc \<Rightarrow> 'a tc"
  and v6_ee :: "'a tc \<Rightarrow> 'a tc"
  and v6_cc :: "'a tc \<Rightarrow> 'a tc"
  and v6_w :: "'a tc \<Rightarrow> 'a tc"
  and v6_L1 :: "'a tc \<Rightarrow> bool"
  and v6_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v6_crI: "tc (v6_b x) \<Longrightarrow> tc (v6_c x) \<Longrightarrow> tc (v6_a x)"
  and v6_ringI: "tc (v6_d x) \<Longrightarrow> tc (v6_e x) \<Longrightarrow> v6_L1 x \<Longrightarrow> v6_L2 x \<Longrightarrow> tc (v6_b x)"
  and v6_d_r: "tc (v6_dd x) \<Longrightarrow> tc (v6_d x)"
  and v6_e_r: "tc (v6_ee x) \<Longrightarrow> tc (v6_e x)"
  and v6_c_r: "tc (v6_cc x) \<Longrightarrow> tc (v6_c x)"
  and v6_crI2: "tc (v6_b x) \<Longrightarrow> tc (v6_w x) \<Longrightarrow> tc (v6_a x)"

declare v6_crI [concept_intro!]

declare v6_ringI [concept_intro!]

declare v6_d_r [concept_intro!]

declare v6_e_r [concept_intro!]

declare v6_c_r [concept_intro!]

declare v6_crI2 [concept_intro!]

axiomatization v7_a :: "'a tc \<Rightarrow> 'a tc"
  and v7_b :: "'a tc \<Rightarrow> 'a tc"
  and v7_c :: "'a tc \<Rightarrow> 'a tc"
  and v7_d :: "'a tc \<Rightarrow> 'a tc"
  and v7_e :: "'a tc \<Rightarrow> 'a tc"
  and v7_dd :: "'a tc \<Rightarrow> 'a tc"
  and v7_ee :: "'a tc \<Rightarrow> 'a tc"
  and v7_cc :: "'a tc \<Rightarrow> 'a tc"
  and v7_k :: "'a tc \<Rightarrow> 'a tc"
  and v7_L1 :: "'a tc \<Rightarrow> bool"
  and v7_L2 :: "'a tc \<Rightarrow> bool"
  and v7_Q :: "'a tc \<Rightarrow> bool"

axiomatization where
  v7_crI: "tc (v7_b x) \<Longrightarrow> tc (v7_c x) \<Longrightarrow> tc (v7_a x)"
  and v7_ringI: "tc (v7_d x) \<Longrightarrow> tc (v7_e x) \<Longrightarrow> v7_L1 x \<Longrightarrow> v7_L2 x \<Longrightarrow> tc (v7_b x)"
  and v7_d_r: "tc (v7_dd x) \<Longrightarrow> tc (v7_d x)"
  and v7_e_r: "tc (v7_ee x) \<Longrightarrow> tc (v7_e x)"
  and v7_c_r: "tc (v7_cc x) \<Longrightarrow> tc (v7_c x)"
  and v7_k_r: "v7_Q x \<Longrightarrow> tc (v7_k x)"
  and v7_q_b: "tc (v7_b x) \<Longrightarrow> v7_Q x"

declare v7_crI [concept_intro!]

declare v7_ringI [concept_intro!]

declare v7_d_r [concept_intro!]

declare v7_e_r [concept_intro!]

declare v7_c_r [concept_intro!]

declare v7_k_r [concept_intro!]

declare v7_q_b [simp]

axiomatization v8_a :: "'a tc \<Rightarrow> 'a tc"
  and v8_b :: "'a tc \<Rightarrow> 'a tc"
  and v8_c :: "'a tc \<Rightarrow> 'a tc"
  and v8_d :: "'a tc \<Rightarrow> 'a tc"
  and v8_e :: "'a tc \<Rightarrow> 'a tc"
  and v8_dd :: "'a tc \<Rightarrow> 'a tc"
  and v8_ee :: "'a tc \<Rightarrow> 'a tc"
  and v8_cc :: "'a tc \<Rightarrow> 'a tc"
  and v8_L1 :: "'a tc \<Rightarrow> bool"
  and v8_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v8_crI: "tc (v8_b x) \<Longrightarrow> tc (v8_c x) \<Longrightarrow> tc (v8_a x)"
  and v8_ringI: "tc (v8_d x) \<Longrightarrow> tc (v8_e x) \<Longrightarrow> v8_L1 x \<Longrightarrow> v8_L2 x \<Longrightarrow> tc (v8_b x)"
  and v8_d_r: "tc (v8_dd x) \<Longrightarrow> tc (v8_d x)"
  and v8_e_r: "tc (v8_ee x) \<Longrightarrow> tc (v8_e x)"
  and v8_c_r: "tc (v8_cc x) \<Longrightarrow> tc (v8_c x)"

declare v8_crI [concept_intro!]

declare v8_ringI [concept_intro!]

declare v8_d_r [concept_intro!]

declare v8_e_r [concept_intro!]

declare v8_c_r [concept_intro!]

axiomatization v9_a :: "'a tc \<Rightarrow> 'a tc"
  and v9_b :: "'a tc \<Rightarrow> 'a tc"
  and v9_c :: "'a tc \<Rightarrow> 'a tc"
  and v9_d :: "'a tc \<Rightarrow> 'a tc"
  and v9_e :: "'a tc \<Rightarrow> 'a tc"
  and v9_dd :: "'a tc \<Rightarrow> 'a tc"
  and v9_ee :: "'a tc \<Rightarrow> 'a tc"
  and v9_cc :: "'a tc \<Rightarrow> 'a tc"
  and v9_L1 :: "'a tc \<Rightarrow> bool"
  and v9_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v9_crI: "tc (v9_b x) \<Longrightarrow> tc (v9_c x) \<Longrightarrow> tc (v9_a x)"
  and v9_ringI: "tc (v9_d x) \<Longrightarrow> tc (v9_e x) \<Longrightarrow> v9_L1 x \<Longrightarrow> v9_L2 x \<Longrightarrow> tc (v9_b x)"
  and v9_d_r: "tc (v9_dd x) \<Longrightarrow> tc (v9_d x)"
  and v9_e_r: "tc (v9_ee x) \<Longrightarrow> tc (v9_e x)"
  and v9_c_r: "tc (v9_cc x) \<Longrightarrow> tc (v9_c x)"

declare v9_crI [concept_intro!]

declare v9_ringI [concept_intro]

declare v9_d_r [concept_intro!]

declare v9_e_r [concept_intro!]

declare v9_c_r [concept_intro!]

axiomatization v10_a :: "'a tc \<Rightarrow> 'a tc"
  and v10_b :: "'a tc \<Rightarrow> 'a tc"
  and v10_c :: "'a tc \<Rightarrow> 'a tc"
  and v10_d :: "'a tc \<Rightarrow> 'a tc"
  and v10_e :: "'a tc \<Rightarrow> 'a tc"
  and v10_dd :: "'a tc \<Rightarrow> 'a tc"
  and v10_ee :: "'a tc \<Rightarrow> 'a tc"
  and v10_cc :: "'a tc \<Rightarrow> 'a tc"
  and v10_r :: "'a tc \<Rightarrow> 'a tc"
  and v10_rr :: "'a tc \<Rightarrow> 'a tc"
  and v10_r1 :: "'a tc \<Rightarrow> 'a tc"
  and v10_r2c :: "'a tc \<Rightarrow> 'a tc"
  and v10_L1 :: "'a tc \<Rightarrow> bool"
  and v10_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v10_crI: "tc (v10_b x) \<Longrightarrow> tc (v10_c x) \<Longrightarrow> tc (v10_a x)"
  and v10_ringI: "tc (v10_d x) \<Longrightarrow> tc (v10_e x) \<Longrightarrow> v10_L1 x \<Longrightarrow> v10_L2 x \<Longrightarrow> tc (v10_b x)"
  and v10_d_r: "tc (v10_dd x) \<Longrightarrow> tc (v10_d x)"
  and v10_e_r: "tc (v10_ee x) \<Longrightarrow> tc (v10_e x)"
  and v10_r2: "tc (v10_r x) \<Longrightarrow> tc (v10_b x)"
  and v10_r_r: "tc (v10_r1 x) \<Longrightarrow> tc (v10_r x)"
  and v10_r1_r: "tc (v10_r2c x) \<Longrightarrow> tc (v10_r1 x)"
  and v10_r2c_r: "tc (v10_rr x) \<Longrightarrow> tc (v10_r2c x)"
  and v10_cmI: "tc (v10_b x) \<Longrightarrow> tc (v10_c x)"

declare v10_crI [concept_intro!]

declare v10_ringI [concept_intro!]

declare v10_d_r [concept_intro!]

declare v10_e_r [concept_intro!]

declare v10_r2 [concept_intro!]

declare v10_r_r [concept_intro!]

declare v10_r1_r [concept_intro!]

declare v10_r2c_r [concept_intro!]

declare v10_cmI [concept_intro!]

axiomatization v11_a :: "'a tc \<Rightarrow> 'a tc"
  and v11_b :: "'a tc \<Rightarrow> 'a tc"
  and v11_c :: "'a tc \<Rightarrow> 'a tc"
  and v11_d :: "'a tc \<Rightarrow> 'a tc"
  and v11_e :: "'a tc \<Rightarrow> 'a tc"
  and v11_dd :: "'a tc \<Rightarrow> 'a tc"
  and v11_ee :: "'a tc \<Rightarrow> 'a tc"
  and v11_cc :: "'a tc \<Rightarrow> 'a tc"
  and v11_w :: "'a tc \<Rightarrow> 'a tc"
  and v11_ww :: "'a tc \<Rightarrow> 'a tc"
  and v11_L1 :: "'a tc \<Rightarrow> bool"
  and v11_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v11_crI: "tc (v11_b x) \<Longrightarrow> tc (v11_c x) \<Longrightarrow> tc (v11_a x)"
  and v11_ringI: "tc (v11_d x) \<Longrightarrow> tc (v11_e x) \<Longrightarrow> v11_L1 x \<Longrightarrow> v11_L2 x \<Longrightarrow> tc (v11_b x)"
  and v11_d_r: "tc (v11_dd x) \<Longrightarrow> tc (v11_d x)"
  and v11_e_r: "tc (v11_ee x) \<Longrightarrow> tc (v11_e x)"
  and v11_cmI: "tc (v11_b x) \<Longrightarrow> tc (v11_c x)"
  and v11_cmI2: "tc (v11_w x) \<Longrightarrow> tc (v11_c x)"
  and v11_w_r: "tc (v11_ww x) \<Longrightarrow> tc (v11_w x)"

declare v11_crI [concept_intro!]

declare v11_ringI [concept_intro!]

declare v11_d_r [concept_intro!]

declare v11_e_r [concept_intro!]

declare v11_cmI [concept_intro!]

declare v11_cmI2 [concept_intro!]

declare v11_w_r [concept_intro!]

axiomatization v12_a :: "'a tc \<Rightarrow> 'a tc"
  and v12_b :: "'a tc \<Rightarrow> 'a tc"
  and v12_c :: "'a tc \<Rightarrow> 'a tc"
  and v12_d :: "'a tc \<Rightarrow> 'a tc"
  and v12_e :: "'a tc \<Rightarrow> 'a tc"
  and v12_dd :: "'a tc \<Rightarrow> 'a tc"
  and v12_ee :: "'a tc \<Rightarrow> 'a tc"
  and v12_cc :: "'a tc \<Rightarrow> 'a tc"
  and v12_w :: "'a tc \<Rightarrow> 'a tc"
  and v12_w1 :: "'a tc \<Rightarrow> 'a tc"
  and v12_w2 :: "'a tc \<Rightarrow> 'a tc"
  and v12_w3 :: "'a tc \<Rightarrow> 'a tc"
  and v12_g :: "'a tc \<Rightarrow> 'a tc"
  and v12_gg :: "'a tc \<Rightarrow> 'a tc"
  and v12_L1 :: "'a tc \<Rightarrow> bool"
  and v12_L2 :: "'a tc \<Rightarrow> bool"
  and v12_K :: "'a tc \<Rightarrow> bool"

axiomatization where
  v12_crI: "tc (v12_b x) \<Longrightarrow> tc (v12_c x) \<Longrightarrow> tc (v12_a x)"
  and v12_ringI: "tc (v12_d x) \<Longrightarrow> tc (v12_e x) \<Longrightarrow> v12_L1 x \<Longrightarrow> v12_L2 x \<Longrightarrow> tc (v12_b x)"
  and v12_e_r: "tc (v12_ee x) \<Longrightarrow> tc (v12_e x)"
  and v12_c_r: "tc (v12_cc x) \<Longrightarrow> tc (v12_c x)"
  and v12_crG: "tc (v12_w x) \<Longrightarrow> tc (v12_d x) \<Longrightarrow> tc (v12_a x)"
  and v12_w_r: "tc (v12_w1 x) \<Longrightarrow> tc (v12_w x)"
  and v12_w1_r: "tc (v12_w2 x) \<Longrightarrow> tc (v12_w1 x)"
  and v12_w2_r: "tc (v12_w3 x) \<Longrightarrow> tc (v12_w2 x)"
  and v12_gL: "v12_K x \<Longrightarrow> tc (v12_d x)"
  and v12_gV: "tc (v12_g x) \<Longrightarrow> tc (v12_d x)"
  and v12_g_r: "tc (v12_gg x) \<Longrightarrow> tc (v12_g x)"

declare v12_crI [concept_intro!]

declare v12_ringI [concept_intro!]

declare v12_e_r [concept_intro!]

declare v12_c_r [concept_intro!]

declare v12_crG [concept_intro!]

declare v12_w_r [concept_intro!]

declare v12_w1_r [concept_intro!]

declare v12_w2_r [concept_intro!]

declare v12_gL [concept_intro!]

declare v12_gV [concept_intro!]

declare v12_g_r [concept_intro!]

axiomatization v13_a :: "'a tc \<Rightarrow> 'a tc"
  and v13_b :: "'a tc \<Rightarrow> 'a tc"
  and v13_c :: "'a tc \<Rightarrow> 'a tc"
  and v13_d :: "'a tc \<Rightarrow> 'a tc"
  and v13_e :: "'a tc \<Rightarrow> 'a tc"
  and v13_dd :: "'a tc \<Rightarrow> 'a tc"
  and v13_ee :: "'a tc \<Rightarrow> 'a tc"
  and v13_cc :: "'a tc \<Rightarrow> 'a tc"
  and v13_r :: "'a tc \<Rightarrow> 'a tc"
  and v13_rr :: "'a tc \<Rightarrow> 'a tc"
  and v13_h :: "'a tc \<Rightarrow> 'a tc"
  and v13_r1 :: "'a tc \<Rightarrow> 'a tc"
  and v13_r2c :: "'a tc \<Rightarrow> 'a tc"
  and v13_L1 :: "'a tc \<Rightarrow> bool"
  and v13_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v13_ringI: "tc (v13_d x) \<Longrightarrow> tc (v13_e x) \<Longrightarrow> v13_L1 x \<Longrightarrow> v13_L2 x \<Longrightarrow> tc (v13_b x)"
  and v13_d_r: "tc (v13_dd x) \<Longrightarrow> tc (v13_d x)"
  and v13_e_r: "tc (v13_ee x) \<Longrightarrow> tc (v13_e x)"
  and v13_r2: "tc (v13_r x) \<Longrightarrow> tc (v13_b x)"
  and v13_r_r: "tc (v13_r1 x) \<Longrightarrow> tc (v13_r x)"
  and v13_r1_r: "tc (v13_r2c x) \<Longrightarrow> tc (v13_r1 x)"
  and v13_r2c_r: "tc (v13_rr x) \<Longrightarrow> tc (v13_r2c x)"
  and v13_cmZ: "tc (v13_b x) \<Longrightarrow> tc (v13_h x)"
  and v13_crI2: "tc (v13_b x) \<Longrightarrow> tc (v13_h x) \<Longrightarrow> tc (v13_a x)"

declare v13_ringI [concept_intro!]

declare v13_d_r [concept_intro!]

declare v13_e_r [concept_intro!]

declare v13_r2 [concept_intro!]

declare v13_r_r [concept_intro!]

declare v13_r1_r [concept_intro!]

declare v13_r2c_r [concept_intro!]

declare v13_cmZ [concept_intro]

declare v13_crI2 [concept_intro!]

axiomatization v14_a :: "'a tc \<Rightarrow> 'a tc"
  and v14_b :: "'a tc \<Rightarrow> 'a tc"
  and v14_c :: "'a tc \<Rightarrow> 'a tc"
  and v14_d :: "'a tc \<Rightarrow> 'a tc"
  and v14_e :: "'a tc \<Rightarrow> 'a tc"
  and v14_dd :: "'a tc \<Rightarrow> 'a tc"
  and v14_ee :: "'a tc \<Rightarrow> 'a tc"
  and v14_cc :: "'a tc \<Rightarrow> 'a tc"
  and v14_L1 :: "'a tc \<Rightarrow> bool"
  and v14_L2 :: "'a tc \<Rightarrow> bool"
  and v14_H :: "'a tc \<Rightarrow> bool"

axiomatization where
  v14_crI: "tc (v14_b x) \<Longrightarrow> tc (v14_c x) \<Longrightarrow> tc (v14_a x)"
  and v14_ringI: "tc (v14_d x) \<Longrightarrow> tc (v14_e x) \<Longrightarrow> v14_L1 x \<Longrightarrow> v14_L2 x \<Longrightarrow> tc (v14_b x)"
  and v14_d_r: "tc (v14_dd x) \<Longrightarrow> tc (v14_d x)"
  and v14_e_r: "tc (v14_ee x) \<Longrightarrow> tc (v14_e x)"
  and v14_cmH: "(v14_H x \<Longrightarrow> tc (v14_b x)) \<Longrightarrow> tc (v14_c x)"

declare v14_crI [concept_intro!]

declare v14_ringI [concept_intro!]

declare v14_d_r [concept_intro!]

declare v14_e_r [concept_intro!]

declare v14_cmH [concept_intro!]

axiomatization v15_a :: "'a tc \<Rightarrow> 'a tc"
  and v15_b :: "'a tc \<Rightarrow> 'a tc"
  and v15_c :: "'a tc \<Rightarrow> 'a tc"
  and v15_d :: "'a tc \<Rightarrow> 'a tc"
  and v15_e :: "'a tc \<Rightarrow> 'a tc"
  and v15_dd :: "'a tc \<Rightarrow> 'a tc"
  and v15_ee :: "'a tc \<Rightarrow> 'a tc"
  and v15_cc :: "'a tc \<Rightarrow> 'a tc"
  and v15_w :: "'a tc \<Rightarrow> 'a tc"
  and v15_w1 :: "'a tc \<Rightarrow> 'a tc"
  and v15_w2 :: "'a tc \<Rightarrow> 'a tc"
  and v15_L1 :: "'a tc \<Rightarrow> bool"
  and v15_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v15_crI: "tc (v15_b x) \<Longrightarrow> tc (v15_c x) \<Longrightarrow> tc (v15_a x)"
  and v15_ringI: "tc (v15_d x) \<Longrightarrow> tc (v15_e x) \<Longrightarrow> v15_L1 x \<Longrightarrow> v15_L2 x \<Longrightarrow> tc (v15_b x)"
  and v15_d_r: "tc (v15_dd x) \<Longrightarrow> tc (v15_d x)"
  and v15_e_r: "tc (v15_ee x) \<Longrightarrow> tc (v15_e x)"
  and v15_c_r: "tc (v15_cc x) \<Longrightarrow> tc (v15_c x)"
  and v15_crI2: "tc (v15_b x) \<Longrightarrow> tc (v15_w x) \<Longrightarrow> tc (v15_a x)"
  and v15_w_r: "tc (v15_w1 x) \<Longrightarrow> tc (v15_w x)"
  and v15_w1_r: "tc (v15_w2 x) \<Longrightarrow> tc (v15_w1 x)"

declare v15_crI [concept_intro!]

declare v15_ringI [concept_intro!]

declare v15_d_r [concept_intro!]

declare v15_e_r [concept_intro!]

declare v15_c_r [concept_intro!]

declare v15_crI2 [concept_intro!]

declare v15_w_r [concept_intro!]

declare v15_w1_r [concept_intro!]

axiomatization x_a :: "'a tc \<Rightarrow> 'a tc"
  and x_b :: "'a tc \<Rightarrow> 'a tc"
  and x_c :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_0 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_1 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_2 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_3 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_4 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_5 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_6 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_7 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_8 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_9 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_10 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_11 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_12 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_13 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_14 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_15 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_16 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_17 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_18 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_19 :: "'a tc \<Rightarrow> 'a tc"
  and x_P1_20 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_0 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_1 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_2 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_3 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_4 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_5 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_6 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_7 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_8 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_9 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_10 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_11 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_12 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_13 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_14 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_15 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_16 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_17 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_18 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_19 :: "'a tc \<Rightarrow> 'a tc"
  and x_P2_20 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_0 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_1 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_2 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_3 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_4 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_5 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_6 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_7 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_8 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_9 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_10 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_11 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_12 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_13 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_14 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_15 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_16 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_17 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_18 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_19 :: "'a tc \<Rightarrow> 'a tc"
  and x_P3_20 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_0 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_1 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_2 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_3 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_4 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_5 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_6 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_7 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_8 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_9 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_10 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_11 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_12 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_13 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_14 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_15 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_16 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_17 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_18 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_19 :: "'a tc \<Rightarrow> 'a tc"
  and x_P4_20 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_0 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_1 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_2 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_3 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_4 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_5 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_6 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_7 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_8 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_9 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_10 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_11 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_12 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_13 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_14 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_15 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_16 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_17 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_18 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_19 :: "'a tc \<Rightarrow> 'a tc"
  and x_P5_20 :: "'a tc \<Rightarrow> 'a tc"
  and x_D0 :: "'a tc \<Rightarrow> 'a tc"
  and x_D1 :: "'a tc \<Rightarrow> 'a tc"
  and x_D2 :: "'a tc \<Rightarrow> 'a tc"
  and x_D3 :: "'a tc \<Rightarrow> 'a tc"
  and x_D4 :: "'a tc \<Rightarrow> 'a tc"
  and x_D5 :: "'a tc \<Rightarrow> 'a tc"
  and x_D6 :: "'a tc \<Rightarrow> 'a tc"
  and x_D7 :: "'a tc \<Rightarrow> 'a tc"
  and x_D8 :: "'a tc \<Rightarrow> 'a tc"
  and x_D9 :: "'a tc \<Rightarrow> 'a tc"
  and x_D10 :: "'a tc \<Rightarrow> 'a tc"
  and x_D11 :: "'a tc \<Rightarrow> 'a tc"
  and x_D12 :: "'a tc \<Rightarrow> 'a tc"
  and x_D13 :: "'a tc \<Rightarrow> 'a tc"
  and x_D14 :: "'a tc \<Rightarrow> 'a tc"
  and x_D15 :: "'a tc \<Rightarrow> 'a tc"
  and x_D16 :: "'a tc \<Rightarrow> 'a tc"
  and x_D17 :: "'a tc \<Rightarrow> 'a tc"
  and x_D18 :: "'a tc \<Rightarrow> 'a tc"
  and x_D19 :: "'a tc \<Rightarrow> 'a tc"
  and x_D20 :: "'a tc \<Rightarrow> 'a tc"
  and x_D21 :: "'a tc \<Rightarrow> 'a tc"
  and x_D22 :: "'a tc \<Rightarrow> 'a tc"
  and x_D23 :: "'a tc \<Rightarrow> 'a tc"
  and x_D24 :: "'a tc \<Rightarrow> 'a tc"
  and x_D25 :: "'a tc \<Rightarrow> 'a tc"
  and x_D26 :: "'a tc \<Rightarrow> 'a tc"
  and x_D27 :: "'a tc \<Rightarrow> 'a tc"
  and x_D28 :: "'a tc \<Rightarrow> 'a tc"
  and x_D29 :: "'a tc \<Rightarrow> 'a tc"
  and x_D30 :: "'a tc \<Rightarrow> 'a tc"
  and x_c1 :: "'a tc \<Rightarrow> bool"
  and x_c2 :: "'a tc \<Rightarrow> bool"
  and x_c3 :: "'a tc \<Rightarrow> bool"
  and x_c4 :: "'a tc \<Rightarrow> bool"
  and x_c5 :: "'a tc \<Rightarrow> bool"

axiomatization where
  x_crI: "tc (x_b x) \<Longrightarrow> tc (x_c x) \<Longrightarrow> tc (x_a x)"
  and x_r1: "tc (x_P1_0 x) \<Longrightarrow> x_c1 x \<Longrightarrow> tc (x_b x)"
  and x_P1_0: "tc (x_P1_1 x) \<Longrightarrow> tc (x_P1_0 x)"
  and x_P1_1: "tc (x_P1_2 x) \<Longrightarrow> tc (x_P1_1 x)"
  and x_P1_2: "tc (x_P1_3 x) \<Longrightarrow> tc (x_P1_2 x)"
  and x_P1_3: "tc (x_P1_4 x) \<Longrightarrow> tc (x_P1_3 x)"
  and x_P1_4: "tc (x_P1_5 x) \<Longrightarrow> tc (x_P1_4 x)"
  and x_P1_5: "tc (x_P1_6 x) \<Longrightarrow> tc (x_P1_5 x)"
  and x_P1_6: "tc (x_P1_7 x) \<Longrightarrow> tc (x_P1_6 x)"
  and x_P1_7: "tc (x_P1_8 x) \<Longrightarrow> tc (x_P1_7 x)"
  and x_P1_8: "tc (x_P1_9 x) \<Longrightarrow> tc (x_P1_8 x)"
  and x_P1_9: "tc (x_P1_10 x) \<Longrightarrow> tc (x_P1_9 x)"
  and x_P1_10: "tc (x_P1_11 x) \<Longrightarrow> tc (x_P1_10 x)"
  and x_P1_11: "tc (x_P1_12 x) \<Longrightarrow> tc (x_P1_11 x)"
  and x_P1_12: "tc (x_P1_13 x) \<Longrightarrow> tc (x_P1_12 x)"
  and x_P1_13: "tc (x_P1_14 x) \<Longrightarrow> tc (x_P1_13 x)"
  and x_P1_14: "tc (x_P1_15 x) \<Longrightarrow> tc (x_P1_14 x)"
  and x_P1_15: "tc (x_P1_16 x) \<Longrightarrow> tc (x_P1_15 x)"
  and x_P1_16: "tc (x_P1_17 x) \<Longrightarrow> tc (x_P1_16 x)"
  and x_P1_17: "tc (x_P1_18 x) \<Longrightarrow> tc (x_P1_17 x)"
  and x_P1_18: "tc (x_P1_19 x) \<Longrightarrow> tc (x_P1_18 x)"
  and x_P1_19: "tc (x_P1_20 x) \<Longrightarrow> tc (x_P1_19 x)"
  and x_r2: "tc (x_P2_0 x) \<Longrightarrow> x_c2 x \<Longrightarrow> tc (x_b x)"
  and x_P2_0: "tc (x_P2_1 x) \<Longrightarrow> tc (x_P2_0 x)"
  and x_P2_1: "tc (x_P2_2 x) \<Longrightarrow> tc (x_P2_1 x)"
  and x_P2_2: "tc (x_P2_3 x) \<Longrightarrow> tc (x_P2_2 x)"
  and x_P2_3: "tc (x_P2_4 x) \<Longrightarrow> tc (x_P2_3 x)"
  and x_P2_4: "tc (x_P2_5 x) \<Longrightarrow> tc (x_P2_4 x)"
  and x_P2_5: "tc (x_P2_6 x) \<Longrightarrow> tc (x_P2_5 x)"
  and x_P2_6: "tc (x_P2_7 x) \<Longrightarrow> tc (x_P2_6 x)"
  and x_P2_7: "tc (x_P2_8 x) \<Longrightarrow> tc (x_P2_7 x)"
  and x_P2_8: "tc (x_P2_9 x) \<Longrightarrow> tc (x_P2_8 x)"
  and x_P2_9: "tc (x_P2_10 x) \<Longrightarrow> tc (x_P2_9 x)"
  and x_P2_10: "tc (x_P2_11 x) \<Longrightarrow> tc (x_P2_10 x)"
  and x_P2_11: "tc (x_P2_12 x) \<Longrightarrow> tc (x_P2_11 x)"
  and x_P2_12: "tc (x_P2_13 x) \<Longrightarrow> tc (x_P2_12 x)"
  and x_P2_13: "tc (x_P2_14 x) \<Longrightarrow> tc (x_P2_13 x)"
  and x_P2_14: "tc (x_P2_15 x) \<Longrightarrow> tc (x_P2_14 x)"
  and x_P2_15: "tc (x_P2_16 x) \<Longrightarrow> tc (x_P2_15 x)"
  and x_P2_16: "tc (x_P2_17 x) \<Longrightarrow> tc (x_P2_16 x)"
  and x_P2_17: "tc (x_P2_18 x) \<Longrightarrow> tc (x_P2_17 x)"
  and x_P2_18: "tc (x_P2_19 x) \<Longrightarrow> tc (x_P2_18 x)"
  and x_P2_19: "tc (x_P2_20 x) \<Longrightarrow> tc (x_P2_19 x)"
  and x_r3: "tc (x_P3_0 x) \<Longrightarrow> x_c3 x \<Longrightarrow> tc (x_b x)"
  and x_P3_0: "tc (x_P3_1 x) \<Longrightarrow> tc (x_P3_0 x)"
  and x_P3_1: "tc (x_P3_2 x) \<Longrightarrow> tc (x_P3_1 x)"
  and x_P3_2: "tc (x_P3_3 x) \<Longrightarrow> tc (x_P3_2 x)"
  and x_P3_3: "tc (x_P3_4 x) \<Longrightarrow> tc (x_P3_3 x)"
  and x_P3_4: "tc (x_P3_5 x) \<Longrightarrow> tc (x_P3_4 x)"
  and x_P3_5: "tc (x_P3_6 x) \<Longrightarrow> tc (x_P3_5 x)"
  and x_P3_6: "tc (x_P3_7 x) \<Longrightarrow> tc (x_P3_6 x)"
  and x_P3_7: "tc (x_P3_8 x) \<Longrightarrow> tc (x_P3_7 x)"
  and x_P3_8: "tc (x_P3_9 x) \<Longrightarrow> tc (x_P3_8 x)"
  and x_P3_9: "tc (x_P3_10 x) \<Longrightarrow> tc (x_P3_9 x)"
  and x_P3_10: "tc (x_P3_11 x) \<Longrightarrow> tc (x_P3_10 x)"
  and x_P3_11: "tc (x_P3_12 x) \<Longrightarrow> tc (x_P3_11 x)"
  and x_P3_12: "tc (x_P3_13 x) \<Longrightarrow> tc (x_P3_12 x)"
  and x_P3_13: "tc (x_P3_14 x) \<Longrightarrow> tc (x_P3_13 x)"
  and x_P3_14: "tc (x_P3_15 x) \<Longrightarrow> tc (x_P3_14 x)"
  and x_P3_15: "tc (x_P3_16 x) \<Longrightarrow> tc (x_P3_15 x)"
  and x_P3_16: "tc (x_P3_17 x) \<Longrightarrow> tc (x_P3_16 x)"
  and x_P3_17: "tc (x_P3_18 x) \<Longrightarrow> tc (x_P3_17 x)"
  and x_P3_18: "tc (x_P3_19 x) \<Longrightarrow> tc (x_P3_18 x)"
  and x_P3_19: "tc (x_P3_20 x) \<Longrightarrow> tc (x_P3_19 x)"
  and x_r4: "tc (x_P4_0 x) \<Longrightarrow> x_c4 x \<Longrightarrow> tc (x_b x)"
  and x_P4_0: "tc (x_P4_1 x) \<Longrightarrow> tc (x_P4_0 x)"
  and x_P4_1: "tc (x_P4_2 x) \<Longrightarrow> tc (x_P4_1 x)"
  and x_P4_2: "tc (x_P4_3 x) \<Longrightarrow> tc (x_P4_2 x)"
  and x_P4_3: "tc (x_P4_4 x) \<Longrightarrow> tc (x_P4_3 x)"
  and x_P4_4: "tc (x_P4_5 x) \<Longrightarrow> tc (x_P4_4 x)"
  and x_P4_5: "tc (x_P4_6 x) \<Longrightarrow> tc (x_P4_5 x)"
  and x_P4_6: "tc (x_P4_7 x) \<Longrightarrow> tc (x_P4_6 x)"
  and x_P4_7: "tc (x_P4_8 x) \<Longrightarrow> tc (x_P4_7 x)"
  and x_P4_8: "tc (x_P4_9 x) \<Longrightarrow> tc (x_P4_8 x)"
  and x_P4_9: "tc (x_P4_10 x) \<Longrightarrow> tc (x_P4_9 x)"
  and x_P4_10: "tc (x_P4_11 x) \<Longrightarrow> tc (x_P4_10 x)"
  and x_P4_11: "tc (x_P4_12 x) \<Longrightarrow> tc (x_P4_11 x)"
  and x_P4_12: "tc (x_P4_13 x) \<Longrightarrow> tc (x_P4_12 x)"
  and x_P4_13: "tc (x_P4_14 x) \<Longrightarrow> tc (x_P4_13 x)"
  and x_P4_14: "tc (x_P4_15 x) \<Longrightarrow> tc (x_P4_14 x)"
  and x_P4_15: "tc (x_P4_16 x) \<Longrightarrow> tc (x_P4_15 x)"
  and x_P4_16: "tc (x_P4_17 x) \<Longrightarrow> tc (x_P4_16 x)"
  and x_P4_17: "tc (x_P4_18 x) \<Longrightarrow> tc (x_P4_17 x)"
  and x_P4_18: "tc (x_P4_19 x) \<Longrightarrow> tc (x_P4_18 x)"
  and x_P4_19: "tc (x_P4_20 x) \<Longrightarrow> tc (x_P4_19 x)"
  and x_r5: "tc (x_P5_0 x) \<Longrightarrow> x_c5 x \<Longrightarrow> tc (x_b x)"
  and x_P5_0: "tc (x_P5_1 x) \<Longrightarrow> tc (x_P5_0 x)"
  and x_P5_1: "tc (x_P5_2 x) \<Longrightarrow> tc (x_P5_1 x)"
  and x_P5_2: "tc (x_P5_3 x) \<Longrightarrow> tc (x_P5_2 x)"
  and x_P5_3: "tc (x_P5_4 x) \<Longrightarrow> tc (x_P5_3 x)"
  and x_P5_4: "tc (x_P5_5 x) \<Longrightarrow> tc (x_P5_4 x)"
  and x_P5_5: "tc (x_P5_6 x) \<Longrightarrow> tc (x_P5_5 x)"
  and x_P5_6: "tc (x_P5_7 x) \<Longrightarrow> tc (x_P5_6 x)"
  and x_P5_7: "tc (x_P5_8 x) \<Longrightarrow> tc (x_P5_7 x)"
  and x_P5_8: "tc (x_P5_9 x) \<Longrightarrow> tc (x_P5_8 x)"
  and x_P5_9: "tc (x_P5_10 x) \<Longrightarrow> tc (x_P5_9 x)"
  and x_P5_10: "tc (x_P5_11 x) \<Longrightarrow> tc (x_P5_10 x)"
  and x_P5_11: "tc (x_P5_12 x) \<Longrightarrow> tc (x_P5_11 x)"
  and x_P5_12: "tc (x_P5_13 x) \<Longrightarrow> tc (x_P5_12 x)"
  and x_P5_13: "tc (x_P5_14 x) \<Longrightarrow> tc (x_P5_13 x)"
  and x_P5_14: "tc (x_P5_15 x) \<Longrightarrow> tc (x_P5_14 x)"
  and x_P5_15: "tc (x_P5_16 x) \<Longrightarrow> tc (x_P5_15 x)"
  and x_P5_16: "tc (x_P5_17 x) \<Longrightarrow> tc (x_P5_16 x)"
  and x_P5_17: "tc (x_P5_18 x) \<Longrightarrow> tc (x_P5_17 x)"
  and x_P5_18: "tc (x_P5_19 x) \<Longrightarrow> tc (x_P5_18 x)"
  and x_P5_19: "tc (x_P5_20 x) \<Longrightarrow> tc (x_P5_19 x)"
  and x_c_0: "tc (x_D0 x) \<Longrightarrow> tc (x_c x)"
  and x_D0: "tc (x_D1 x) \<Longrightarrow> tc (x_D0 x)"
  and x_D1: "tc (x_D2 x) \<Longrightarrow> tc (x_D1 x)"
  and x_D2: "tc (x_D3 x) \<Longrightarrow> tc (x_D2 x)"
  and x_D3: "tc (x_D4 x) \<Longrightarrow> tc (x_D3 x)"
  and x_D4: "tc (x_D5 x) \<Longrightarrow> tc (x_D4 x)"
  and x_D5: "tc (x_D6 x) \<Longrightarrow> tc (x_D5 x)"
  and x_D6: "tc (x_D7 x) \<Longrightarrow> tc (x_D6 x)"
  and x_D7: "tc (x_D8 x) \<Longrightarrow> tc (x_D7 x)"
  and x_D8: "tc (x_D9 x) \<Longrightarrow> tc (x_D8 x)"
  and x_D9: "tc (x_D10 x) \<Longrightarrow> tc (x_D9 x)"
  and x_D10: "tc (x_D11 x) \<Longrightarrow> tc (x_D10 x)"
  and x_D11: "tc (x_D12 x) \<Longrightarrow> tc (x_D11 x)"
  and x_D12: "tc (x_D13 x) \<Longrightarrow> tc (x_D12 x)"
  and x_D13: "tc (x_D14 x) \<Longrightarrow> tc (x_D13 x)"
  and x_D14: "tc (x_D15 x) \<Longrightarrow> tc (x_D14 x)"
  and x_D15: "tc (x_D16 x) \<Longrightarrow> tc (x_D15 x)"
  and x_D16: "tc (x_D17 x) \<Longrightarrow> tc (x_D16 x)"
  and x_D17: "tc (x_D18 x) \<Longrightarrow> tc (x_D17 x)"
  and x_D18: "tc (x_D19 x) \<Longrightarrow> tc (x_D18 x)"
  and x_D19: "tc (x_D20 x) \<Longrightarrow> tc (x_D19 x)"
  and x_D20: "tc (x_D21 x) \<Longrightarrow> tc (x_D20 x)"
  and x_D21: "tc (x_D22 x) \<Longrightarrow> tc (x_D21 x)"
  and x_D22: "tc (x_D23 x) \<Longrightarrow> tc (x_D22 x)"
  and x_D23: "tc (x_D24 x) \<Longrightarrow> tc (x_D23 x)"
  and x_D24: "tc (x_D25 x) \<Longrightarrow> tc (x_D24 x)"
  and x_D25: "tc (x_D26 x) \<Longrightarrow> tc (x_D25 x)"
  and x_D26: "tc (x_D27 x) \<Longrightarrow> tc (x_D26 x)"
  and x_D27: "tc (x_D28 x) \<Longrightarrow> tc (x_D27 x)"
  and x_D28: "tc (x_D29 x) \<Longrightarrow> tc (x_D28 x)"
  and x_D29: "tc (x_D30 x) \<Longrightarrow> tc (x_D29 x)"

declare x_crI [concept_intro!]

declare x_r1 [concept_intro!]

declare x_P1_0 [concept_intro!]

declare x_P1_1 [concept_intro!]

declare x_P1_2 [concept_intro!]

declare x_P1_3 [concept_intro!]

declare x_P1_4 [concept_intro!]

declare x_P1_5 [concept_intro!]

declare x_P1_6 [concept_intro!]

declare x_P1_7 [concept_intro!]

declare x_P1_8 [concept_intro!]

declare x_P1_9 [concept_intro!]

declare x_P1_10 [concept_intro!]

declare x_P1_11 [concept_intro!]

declare x_P1_12 [concept_intro!]

declare x_P1_13 [concept_intro!]

declare x_P1_14 [concept_intro!]

declare x_P1_15 [concept_intro!]

declare x_P1_16 [concept_intro!]

declare x_P1_17 [concept_intro!]

declare x_P1_18 [concept_intro!]

declare x_P1_19 [concept_intro!]

declare x_r2 [concept_intro!]

declare x_P2_0 [concept_intro!]

declare x_P2_1 [concept_intro!]

declare x_P2_2 [concept_intro!]

declare x_P2_3 [concept_intro!]

declare x_P2_4 [concept_intro!]

declare x_P2_5 [concept_intro!]

declare x_P2_6 [concept_intro!]

declare x_P2_7 [concept_intro!]

declare x_P2_8 [concept_intro!]

declare x_P2_9 [concept_intro!]

declare x_P2_10 [concept_intro!]

declare x_P2_11 [concept_intro!]

declare x_P2_12 [concept_intro!]

declare x_P2_13 [concept_intro!]

declare x_P2_14 [concept_intro!]

declare x_P2_15 [concept_intro!]

declare x_P2_16 [concept_intro!]

declare x_P2_17 [concept_intro!]

declare x_P2_18 [concept_intro!]

declare x_P2_19 [concept_intro!]

declare x_r3 [concept_intro!]

declare x_P3_0 [concept_intro!]

declare x_P3_1 [concept_intro!]

declare x_P3_2 [concept_intro!]

declare x_P3_3 [concept_intro!]

declare x_P3_4 [concept_intro!]

declare x_P3_5 [concept_intro!]

declare x_P3_6 [concept_intro!]

declare x_P3_7 [concept_intro!]

declare x_P3_8 [concept_intro!]

declare x_P3_9 [concept_intro!]

declare x_P3_10 [concept_intro!]

declare x_P3_11 [concept_intro!]

declare x_P3_12 [concept_intro!]

declare x_P3_13 [concept_intro!]

declare x_P3_14 [concept_intro!]

declare x_P3_15 [concept_intro!]

declare x_P3_16 [concept_intro!]

declare x_P3_17 [concept_intro!]

declare x_P3_18 [concept_intro!]

declare x_P3_19 [concept_intro!]

declare x_r4 [concept_intro!]

declare x_P4_0 [concept_intro!]

declare x_P4_1 [concept_intro!]

declare x_P4_2 [concept_intro!]

declare x_P4_3 [concept_intro!]

declare x_P4_4 [concept_intro!]

declare x_P4_5 [concept_intro!]

declare x_P4_6 [concept_intro!]

declare x_P4_7 [concept_intro!]

declare x_P4_8 [concept_intro!]

declare x_P4_9 [concept_intro!]

declare x_P4_10 [concept_intro!]

declare x_P4_11 [concept_intro!]

declare x_P4_12 [concept_intro!]

declare x_P4_13 [concept_intro!]

declare x_P4_14 [concept_intro!]

declare x_P4_15 [concept_intro!]

declare x_P4_16 [concept_intro!]

declare x_P4_17 [concept_intro!]

declare x_P4_18 [concept_intro!]

declare x_P4_19 [concept_intro!]

declare x_r5 [concept_intro!]

declare x_P5_0 [concept_intro!]

declare x_P5_1 [concept_intro!]

declare x_P5_2 [concept_intro!]

declare x_P5_3 [concept_intro!]

declare x_P5_4 [concept_intro!]

declare x_P5_5 [concept_intro!]

declare x_P5_6 [concept_intro!]

declare x_P5_7 [concept_intro!]

declare x_P5_8 [concept_intro!]

declare x_P5_9 [concept_intro!]

declare x_P5_10 [concept_intro!]

declare x_P5_11 [concept_intro!]

declare x_P5_12 [concept_intro!]

declare x_P5_13 [concept_intro!]

declare x_P5_14 [concept_intro!]

declare x_P5_15 [concept_intro!]

declare x_P5_16 [concept_intro!]

declare x_P5_17 [concept_intro!]

declare x_P5_18 [concept_intro!]

declare x_P5_19 [concept_intro!]

declare x_c_0 [concept_intro!]

declare x_D0 [concept_intro!]

declare x_D1 [concept_intro!]

declare x_D2 [concept_intro!]

declare x_D3 [concept_intro!]

declare x_D4 [concept_intro!]

declare x_D5 [concept_intro!]

declare x_D6 [concept_intro!]

declare x_D7 [concept_intro!]

declare x_D8 [concept_intro!]

declare x_D9 [concept_intro!]

declare x_D10 [concept_intro!]

declare x_D11 [concept_intro!]

declare x_D12 [concept_intro!]

declare x_D13 [concept_intro!]

declare x_D14 [concept_intro!]

declare x_D15 [concept_intro!]

declare x_D16 [concept_intro!]

declare x_D17 [concept_intro!]

declare x_D18 [concept_intro!]

declare x_D19 [concept_intro!]

declare x_D20 [concept_intro!]

declare x_D21 [concept_intro!]

declare x_D22 [concept_intro!]

declare x_D23 [concept_intro!]

declare x_D24 [concept_intro!]

declare x_D25 [concept_intro!]

declare x_D26 [concept_intro!]

declare x_D27 [concept_intro!]

declare x_D28 [concept_intro!]

declare x_D29 [concept_intro!]

axiomatization di_a :: "'a tc \<Rightarrow> 'a tc"
  and di_b :: "'a tc \<Rightarrow> 'a tc"
  and di_c :: "'a tc \<Rightarrow> 'a tc"
  and di_d :: "'a tc \<Rightarrow> 'a tc"
  and di_e :: "'a tc \<Rightarrow> 'a tc"
  and di_dd :: "'a tc \<Rightarrow> 'a tc"
  and di_ee :: "'a tc \<Rightarrow> 'a tc"
  and di_cc :: "'a tc \<Rightarrow> 'a tc"
  and di_D :: "'a tc \<Rightarrow> 'a tc"
  and di_u :: "'a tc \<Rightarrow> 'a tc"
  and di_uu :: "'a tc \<Rightarrow> 'a tc"
  and di_X :: "'a tc \<Rightarrow> 'a tc"
  and di_XX :: "'a tc \<Rightarrow> 'a tc"
  and di_L1 :: "'a tc \<Rightarrow> bool"
  and di_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  di_crI: "tc (di_b x) \<Longrightarrow> tc (di_c x) \<Longrightarrow> tc (di_a x)"
  and di_ringI: "tc (di_d x) \<Longrightarrow> tc (di_e x) \<Longrightarrow> di_L1 x \<Longrightarrow> di_L2 x \<Longrightarrow> tc (di_b x)"
  and di_d_r: "tc (di_dd x) \<Longrightarrow> tc (di_d x)"
  and di_e_r: "tc (di_ee x) \<Longrightarrow> tc (di_e x)"
  and di_c_r: "tc (di_cc x) \<Longrightarrow> tc (di_c x)"
  and di_dI: "tc (di_a x) \<Longrightarrow> tc (di_u x) \<Longrightarrow> tc (di_D x)"
  and di_u_r: "tc (di_uu x) \<Longrightarrow> tc (di_u x)"
  and di_crX: "tc (di_X x) \<Longrightarrow> tc (di_a x)"
  and di_X_r: "tc (di_XX x) \<Longrightarrow> tc (di_X x)"

declare di_crI [concept_intro!]

declare di_ringI [concept_intro!]

declare di_d_r [concept_intro!]

declare di_e_r [concept_intro!]

declare di_c_r [concept_intro!]

declare di_dI [concept_intro!]

declare di_u_r [concept_intro!]

declare di_crX [concept_intro!]

declare di_X_r [concept_intro!]

axiomatization f1_a :: "'a tc \<Rightarrow> 'a tc"
  and f1_b :: "'a tc \<Rightarrow> 'a tc"
  and f1_c :: "'a tc \<Rightarrow> 'a tc"
  and f1_d :: "'a tc \<Rightarrow> 'a tc"
  and f1_e :: "'a tc \<Rightarrow> 'a tc"
  and f1_dd :: "'a tc \<Rightarrow> 'a tc"
  and f1_ee :: "'a tc \<Rightarrow> 'a tc"
  and f1_cc :: "'a tc \<Rightarrow> 'a tc"
  and f1_r :: "'a tc \<Rightarrow> 'a tc"
  and f1_L1 :: "'a tc \<Rightarrow> bool"
  and f1_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  f1_crI: "tc (f1_b x) \<Longrightarrow> tc (f1_c x) \<Longrightarrow> tc (f1_a x)"
  and f1_ringI: "tc (f1_d x) \<Longrightarrow> tc (f1_e x) \<Longrightarrow> f1_L1 x \<Longrightarrow> f1_L2 x \<Longrightarrow> tc (f1_b x)"
  and f1_d_r: "tc (f1_dd x) \<Longrightarrow> tc (f1_d x)"
  and f1_e_r: "tc (f1_ee x) \<Longrightarrow> tc (f1_e x)"
  and f1_r2: "tc (f1_r x) \<Longrightarrow> tc (f1_b x)"
  and f1_v: "tc (f1_b x) \<Longrightarrow> tc (f1_r x)"
  and f1_w: "tc (f1_r x) \<Longrightarrow> tc (f1_c x)"

declare f1_crI [concept_intro!]

declare f1_ringI [concept_intro!]

declare f1_d_r [concept_intro!]

declare f1_e_r [concept_intro!]

declare f1_r2 [concept_intro!]

declare f1_v [concept_intro]

declare f1_w [concept_intro!]

axiomatization f2_a :: "'a tc \<Rightarrow> 'a tc"
  and f2_b :: "'a tc \<Rightarrow> 'a tc"
  and f2_c :: "'a tc \<Rightarrow> 'a tc"
  and f2_d :: "'a tc \<Rightarrow> 'a tc"
  and f2_e :: "'a tc \<Rightarrow> 'a tc"
  and f2_dd :: "'a tc \<Rightarrow> 'a tc"
  and f2_ee :: "'a tc \<Rightarrow> 'a tc"
  and f2_cc :: "'a tc \<Rightarrow> 'a tc"
  and f2_r :: "'a tc \<Rightarrow> 'a tc"
  and f2_rr :: "'a tc \<Rightarrow> 'a tc"
  and f2_w :: "'a tc \<Rightarrow> 'a tc"
  and f2_ww :: "'a tc \<Rightarrow> 'a tc"
  and f2_r1 :: "'a tc \<Rightarrow> 'a tc"
  and f2_r2c :: "'a tc \<Rightarrow> 'a tc"
  and f2_L1 :: "'a tc \<Rightarrow> bool"
  and f2_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  f2_crI: "tc (f2_b x) \<Longrightarrow> tc (f2_c x) \<Longrightarrow> tc (f2_a x)"
  and f2_ringI: "tc (f2_d x) \<Longrightarrow> tc (f2_e x) \<Longrightarrow> f2_L1 x \<Longrightarrow> f2_L2 x \<Longrightarrow> tc (f2_b x)"
  and f2_d_r: "tc (f2_dd x) \<Longrightarrow> tc (f2_d x)"
  and f2_e_r: "tc (f2_ee x) \<Longrightarrow> tc (f2_e x)"
  and f2_c_r: "tc (f2_cc x) \<Longrightarrow> tc (f2_c x)"
  and f2_r2: "tc (f2_r x) \<Longrightarrow> tc (f2_b x)"
  and f2_r_r: "tc (f2_r1 x) \<Longrightarrow> tc (f2_r x)"
  and f2_r1_r: "tc (f2_r2c x) \<Longrightarrow> tc (f2_r1 x)"
  and f2_r2c_r: "tc (f2_rr x) \<Longrightarrow> tc (f2_r2c x)"
  and f2_crI2: "tc (f2_b x) \<Longrightarrow> tc (f2_w x) \<Longrightarrow> tc (f2_a x)"
  and f2_w_r: "tc (f2_ww x) \<Longrightarrow> tc (f2_w x)"

declare f2_crI [concept_intro!]

declare f2_ringI [concept_intro!]

declare f2_d_r [concept_intro!]

declare f2_e_r [concept_intro!]

declare f2_c_r [concept_intro!]

declare f2_r2 [concept_intro!]

declare f2_r_r [concept_intro!]

declare f2_r1_r [concept_intro!]

declare f2_r2c_r [concept_intro!]

declare f2_crI2 [concept_intro!]

declare f2_w_r [concept_intro!]

axiomatization sd_a :: "'a tc \<Rightarrow> 'a tc"
  and sd_b :: "'a tc \<Rightarrow> 'a tc"
  and sd_c :: "'a tc \<Rightarrow> 'a tc"
  and sd_d :: "'a tc \<Rightarrow> 'a tc"
  and sd_e :: "'a tc \<Rightarrow> 'a tc"
  and sd_dd :: "'a tc \<Rightarrow> 'a tc"
  and sd_ee :: "'a tc \<Rightarrow> 'a tc"
  and sd_cc :: "'a tc \<Rightarrow> 'a tc"
  and sd_k :: "'a tc \<Rightarrow> 'a tc"
  and sd_L1 :: "'a tc \<Rightarrow> bool"
  and sd_L2 :: "'a tc \<Rightarrow> bool"
  and sd_M :: "'a tc \<Rightarrow> bool"

axiomatization where
  sd_crI: "tc (sd_b x) \<Longrightarrow> tc (sd_c x) \<Longrightarrow> tc (sd_a x)"
  and sd_ringI: "tc (sd_d x) \<Longrightarrow> tc (sd_e x) \<Longrightarrow> sd_L1 x \<Longrightarrow> sd_L2 x \<Longrightarrow> tc (sd_b x)"
  and sd_d_r: "tc (sd_dd x) \<Longrightarrow> sd_M x \<Longrightarrow> tc (sd_d x)"
  and sd_e_r: "tc (sd_ee x) \<Longrightarrow> sd_M x \<Longrightarrow> tc (sd_e x)"
  and sd_u: "tc (sd_b x) \<Longrightarrow> tc (sd_k x)"
  and sd_k_c: "tc (sd_k x) \<Longrightarrow> tc (sd_c x)"

declare sd_crI [concept_intro!]

declare sd_ringI [concept_intro!]

declare sd_d_r [concept_intro!]

declare sd_e_r [concept_intro!]

declare sd_u [concept_intro]

declare sd_k_c [concept_intro!]

axiomatization rq1os_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq1os_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq1os_rqI: "tc S \<Longrightarrow> rq1os_id I S \<Longrightarrow> tc (rq1os_rq S I)"

declare rq1os_rqI [concept_intro!]

axiomatization rq1of_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq1of_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq1of_rqI: "tc S \<Longrightarrow> rq1of_id I S \<Longrightarrow> tc (rq1of_rq S I)"

declare rq1of_rqI [concept_intro!]

axiomatization rq1is_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq1is_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq1is_rqI: "tc S \<Longrightarrow> rq1is_id I S \<Longrightarrow> tc (rq1is_rq S I)"

declare rq1is_rqI [concept_intro!]

axiomatization rq1if_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq1if_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq1if_rqI: "tc S \<Longrightarrow> rq1if_id I S \<Longrightarrow> tc (rq1if_rq S I)"

declare rq1if_rqI [concept_intro!]

axiomatization rq3os_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq3os_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq3os_rqI: "tc S \<Longrightarrow> rq3os_id I S \<Longrightarrow> tc (rq3os_rq S I)"

declare rq3os_rqI [concept_intro!]

axiomatization rq3of_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq3of_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq3of_rqI: "tc S \<Longrightarrow> rq3of_id I S \<Longrightarrow> tc (rq3of_rq S I)"

declare rq3of_rqI [concept_intro!]

axiomatization rq3is_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq3is_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq3is_rqI: "tc S \<Longrightarrow> rq3is_id I S \<Longrightarrow> tc (rq3is_rq S I)"

declare rq3is_rqI [concept_intro!]

axiomatization rq3if_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq3if_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq3if_rqI: "tc S \<Longrightarrow> rq3if_id I S \<Longrightarrow> tc (rq3if_rq S I)"

declare rq3if_rqI [concept_intro!]

axiomatization rq10os_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq10os_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq10os_rqI: "tc S \<Longrightarrow> rq10os_id I S \<Longrightarrow> tc (rq10os_rq S I)"

declare rq10os_rqI [concept_intro!]

axiomatization rq10of_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq10of_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq10of_rqI: "tc S \<Longrightarrow> rq10of_id I S \<Longrightarrow> tc (rq10of_rq S I)"

declare rq10of_rqI [concept_intro!]

axiomatization rq10is_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq10is_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq10is_rqI: "tc S \<Longrightarrow> rq10is_id I S \<Longrightarrow> tc (rq10is_rq S I)"

declare rq10is_rqI [concept_intro!]

axiomatization rq10if_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq10if_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq10if_rqI: "tc S \<Longrightarrow> rq10if_id I S \<Longrightarrow> tc (rq10if_rq S I)"

declare rq10if_rqI [concept_intro!]

axiomatization rq30os_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq30os_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq30os_rqI: "tc S \<Longrightarrow> rq30os_id I S \<Longrightarrow> tc (rq30os_rq S I)"

declare rq30os_rqI [concept_intro!]

axiomatization rq30of_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq30of_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq30of_rqI: "tc S \<Longrightarrow> rq30of_id I S \<Longrightarrow> tc (rq30of_rq S I)"

declare rq30of_rqI [concept_intro!]

axiomatization rq30is_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq30is_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq30is_rqI: "tc S \<Longrightarrow> rq30is_id I S \<Longrightarrow> tc (rq30is_rq S I)"

declare rq30is_rqI [concept_intro!]

axiomatization rq30if_rq :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a tc"
  and rq30if_id :: "'a \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  rq30if_rqI: "tc S \<Longrightarrow> rq30if_id I S \<Longrightarrow> tc (rq30if_rq S I)"

declare rq30if_rqI [concept_intro!]

axiomatization o1_a :: "'a tc \<Rightarrow> 'a tc"
  and o1_b :: "'a tc \<Rightarrow> 'a tc"
  and o1_c :: "'a tc \<Rightarrow> 'a tc"
  and o1_d :: "'a tc \<Rightarrow> 'a tc"
  and o1_e :: "'a tc \<Rightarrow> 'a tc"
  and o1_dd :: "'a tc \<Rightarrow> 'a tc"
  and o1_ee :: "'a tc \<Rightarrow> 'a tc"
  and o1_cc :: "'a tc \<Rightarrow> 'a tc"
  and o1_o :: "'a tc \<Rightarrow> 'a tc"
  and o1_w :: "'a tc \<Rightarrow> 'a tc"
  and o1_ww :: "'a tc \<Rightarrow> 'a tc"
  and o1_D0 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D1 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D2 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D3 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D4 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D5 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D6 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D7 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D8 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D9 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D10 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D11 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D12 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D13 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D14 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D15 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D16 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D17 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D18 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D19 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D20 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D21 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D22 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D23 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D24 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D25 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D26 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D27 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D28 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D29 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D30 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D31 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D32 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D33 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D34 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D35 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D36 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D37 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D38 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D39 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D40 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D41 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D42 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D43 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D44 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D45 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D46 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D47 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D48 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D49 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D50 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D51 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D52 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D53 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D54 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D55 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D56 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D57 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D58 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D59 :: "'a tc \<Rightarrow> 'a tc"
  and o1_D60 :: "'a tc \<Rightarrow> 'a tc"
  and o1_L1 :: "'a tc \<Rightarrow> bool"
  and o1_L2 :: "'a tc \<Rightarrow> bool"
  and o1_Z :: "'a tc \<Rightarrow> bool"

axiomatization where
  o1_crI: "tc (o1_b x) \<Longrightarrow> tc (o1_c x) \<Longrightarrow> tc (o1_a x)"
  and o1_ringI: "tc (o1_d x) \<Longrightarrow> tc (o1_e x) \<Longrightarrow> o1_L1 x \<Longrightarrow> o1_L2 x \<Longrightarrow> tc (o1_b x)"
  and o1_d_r: "tc (o1_dd x) \<Longrightarrow> tc (o1_d x)"
  and o1_e_r: "tc (o1_ee x) \<Longrightarrow> tc (o1_e x)"
  and o1_z: "o1_Z x \<Longrightarrow> tc (o1_o x)"
  and o1_za: "tc (o1_a x) \<Longrightarrow> o1_Z x"
  and o1_zw: "tc (o1_w x) \<Longrightarrow> o1_Z x"
  and o1_w_r: "tc (o1_ww x) \<Longrightarrow> tc (o1_w x)"
  and o1_c_0: "tc (o1_D0 x) \<Longrightarrow> tc (o1_c x)"
  and o1_D0: "tc (o1_D1 x) \<Longrightarrow> tc (o1_D0 x)"
  and o1_D1: "tc (o1_D2 x) \<Longrightarrow> tc (o1_D1 x)"
  and o1_D2: "tc (o1_D3 x) \<Longrightarrow> tc (o1_D2 x)"
  and o1_D3: "tc (o1_D4 x) \<Longrightarrow> tc (o1_D3 x)"
  and o1_D4: "tc (o1_D5 x) \<Longrightarrow> tc (o1_D4 x)"
  and o1_D5: "tc (o1_D6 x) \<Longrightarrow> tc (o1_D5 x)"
  and o1_D6: "tc (o1_D7 x) \<Longrightarrow> tc (o1_D6 x)"
  and o1_D7: "tc (o1_D8 x) \<Longrightarrow> tc (o1_D7 x)"
  and o1_D8: "tc (o1_D9 x) \<Longrightarrow> tc (o1_D8 x)"
  and o1_D9: "tc (o1_D10 x) \<Longrightarrow> tc (o1_D9 x)"
  and o1_D10: "tc (o1_D11 x) \<Longrightarrow> tc (o1_D10 x)"
  and o1_D11: "tc (o1_D12 x) \<Longrightarrow> tc (o1_D11 x)"
  and o1_D12: "tc (o1_D13 x) \<Longrightarrow> tc (o1_D12 x)"
  and o1_D13: "tc (o1_D14 x) \<Longrightarrow> tc (o1_D13 x)"
  and o1_D14: "tc (o1_D15 x) \<Longrightarrow> tc (o1_D14 x)"
  and o1_D15: "tc (o1_D16 x) \<Longrightarrow> tc (o1_D15 x)"
  and o1_D16: "tc (o1_D17 x) \<Longrightarrow> tc (o1_D16 x)"
  and o1_D17: "tc (o1_D18 x) \<Longrightarrow> tc (o1_D17 x)"
  and o1_D18: "tc (o1_D19 x) \<Longrightarrow> tc (o1_D18 x)"
  and o1_D19: "tc (o1_D20 x) \<Longrightarrow> tc (o1_D19 x)"
  and o1_D20: "tc (o1_D21 x) \<Longrightarrow> tc (o1_D20 x)"
  and o1_D21: "tc (o1_D22 x) \<Longrightarrow> tc (o1_D21 x)"
  and o1_D22: "tc (o1_D23 x) \<Longrightarrow> tc (o1_D22 x)"
  and o1_D23: "tc (o1_D24 x) \<Longrightarrow> tc (o1_D23 x)"
  and o1_D24: "tc (o1_D25 x) \<Longrightarrow> tc (o1_D24 x)"
  and o1_D25: "tc (o1_D26 x) \<Longrightarrow> tc (o1_D25 x)"
  and o1_D26: "tc (o1_D27 x) \<Longrightarrow> tc (o1_D26 x)"
  and o1_D27: "tc (o1_D28 x) \<Longrightarrow> tc (o1_D27 x)"
  and o1_D28: "tc (o1_D29 x) \<Longrightarrow> tc (o1_D28 x)"
  and o1_D29: "tc (o1_D30 x) \<Longrightarrow> tc (o1_D29 x)"
  and o1_D30: "tc (o1_D31 x) \<Longrightarrow> tc (o1_D30 x)"
  and o1_D31: "tc (o1_D32 x) \<Longrightarrow> tc (o1_D31 x)"
  and o1_D32: "tc (o1_D33 x) \<Longrightarrow> tc (o1_D32 x)"
  and o1_D33: "tc (o1_D34 x) \<Longrightarrow> tc (o1_D33 x)"
  and o1_D34: "tc (o1_D35 x) \<Longrightarrow> tc (o1_D34 x)"
  and o1_D35: "tc (o1_D36 x) \<Longrightarrow> tc (o1_D35 x)"
  and o1_D36: "tc (o1_D37 x) \<Longrightarrow> tc (o1_D36 x)"
  and o1_D37: "tc (o1_D38 x) \<Longrightarrow> tc (o1_D37 x)"
  and o1_D38: "tc (o1_D39 x) \<Longrightarrow> tc (o1_D38 x)"
  and o1_D39: "tc (o1_D40 x) \<Longrightarrow> tc (o1_D39 x)"
  and o1_D40: "tc (o1_D41 x) \<Longrightarrow> tc (o1_D40 x)"
  and o1_D41: "tc (o1_D42 x) \<Longrightarrow> tc (o1_D41 x)"
  and o1_D42: "tc (o1_D43 x) \<Longrightarrow> tc (o1_D42 x)"
  and o1_D43: "tc (o1_D44 x) \<Longrightarrow> tc (o1_D43 x)"
  and o1_D44: "tc (o1_D45 x) \<Longrightarrow> tc (o1_D44 x)"
  and o1_D45: "tc (o1_D46 x) \<Longrightarrow> tc (o1_D45 x)"
  and o1_D46: "tc (o1_D47 x) \<Longrightarrow> tc (o1_D46 x)"
  and o1_D47: "tc (o1_D48 x) \<Longrightarrow> tc (o1_D47 x)"
  and o1_D48: "tc (o1_D49 x) \<Longrightarrow> tc (o1_D48 x)"
  and o1_D49: "tc (o1_D50 x) \<Longrightarrow> tc (o1_D49 x)"
  and o1_D50: "tc (o1_D51 x) \<Longrightarrow> tc (o1_D50 x)"
  and o1_D51: "tc (o1_D52 x) \<Longrightarrow> tc (o1_D51 x)"
  and o1_D52: "tc (o1_D53 x) \<Longrightarrow> tc (o1_D52 x)"
  and o1_D53: "tc (o1_D54 x) \<Longrightarrow> tc (o1_D53 x)"
  and o1_D54: "tc (o1_D55 x) \<Longrightarrow> tc (o1_D54 x)"
  and o1_D55: "tc (o1_D56 x) \<Longrightarrow> tc (o1_D55 x)"
  and o1_D56: "tc (o1_D57 x) \<Longrightarrow> tc (o1_D56 x)"
  and o1_D57: "tc (o1_D58 x) \<Longrightarrow> tc (o1_D57 x)"
  and o1_D58: "tc (o1_D59 x) \<Longrightarrow> tc (o1_D58 x)"
  and o1_D59: "tc (o1_D60 x) \<Longrightarrow> tc (o1_D59 x)"

declare o1_crI [concept_intro!]

declare o1_ringI [concept_intro!]

declare o1_d_r [concept_intro!]

declare o1_e_r [concept_intro!]

declare o1_z [concept_intro!]

declare o1_za [simp]

declare o1_zw [simp]

declare o1_w_r [concept_intro!]

declare o1_c_0 [concept_intro!]

declare o1_D0 [concept_intro!]

declare o1_D1 [concept_intro!]

declare o1_D2 [concept_intro!]

declare o1_D3 [concept_intro!]

declare o1_D4 [concept_intro!]

declare o1_D5 [concept_intro!]

declare o1_D6 [concept_intro!]

declare o1_D7 [concept_intro!]

declare o1_D8 [concept_intro!]

declare o1_D9 [concept_intro!]

declare o1_D10 [concept_intro!]

declare o1_D11 [concept_intro!]

declare o1_D12 [concept_intro!]

declare o1_D13 [concept_intro!]

declare o1_D14 [concept_intro!]

declare o1_D15 [concept_intro!]

declare o1_D16 [concept_intro!]

declare o1_D17 [concept_intro!]

declare o1_D18 [concept_intro!]

declare o1_D19 [concept_intro!]

declare o1_D20 [concept_intro!]

declare o1_D21 [concept_intro!]

declare o1_D22 [concept_intro!]

declare o1_D23 [concept_intro!]

declare o1_D24 [concept_intro!]

declare o1_D25 [concept_intro!]

declare o1_D26 [concept_intro!]

declare o1_D27 [concept_intro!]

declare o1_D28 [concept_intro!]

declare o1_D29 [concept_intro!]

declare o1_D30 [concept_intro!]

declare o1_D31 [concept_intro!]

declare o1_D32 [concept_intro!]

declare o1_D33 [concept_intro!]

declare o1_D34 [concept_intro!]

declare o1_D35 [concept_intro!]

declare o1_D36 [concept_intro!]

declare o1_D37 [concept_intro!]

declare o1_D38 [concept_intro!]

declare o1_D39 [concept_intro!]

declare o1_D40 [concept_intro!]

declare o1_D41 [concept_intro!]

declare o1_D42 [concept_intro!]

declare o1_D43 [concept_intro!]

declare o1_D44 [concept_intro!]

declare o1_D45 [concept_intro!]

declare o1_D46 [concept_intro!]

declare o1_D47 [concept_intro!]

declare o1_D48 [concept_intro!]

declare o1_D49 [concept_intro!]

declare o1_D50 [concept_intro!]

declare o1_D51 [concept_intro!]

declare o1_D52 [concept_intro!]

declare o1_D53 [concept_intro!]

declare o1_D54 [concept_intro!]

declare o1_D55 [concept_intro!]

declare o1_D56 [concept_intro!]

declare o1_D57 [concept_intro!]

declare o1_D58 [concept_intro!]

declare o1_D59 [concept_intro!]

axiomatization fj_f :: "'a tc \<Rightarrow> 'a tc"
  and fj_L :: "'a tc \<Rightarrow> 'a tc"
  and fj_R :: "'a tc \<Rightarrow> 'a tc"
  and fj_mon :: "'a tc \<Rightarrow> 'a tc"
  and fj_s1c :: "'a tc \<Rightarrow> bool"
  and fj_s2c :: "'a tc \<Rightarrow> bool"
  and fj_p :: "'a tc \<Rightarrow> bool"
  and fj_q :: "'a tc \<Rightarrow> bool"

axiomatization where
  fj_s1: "fj_s1c a \<Longrightarrow> tc (fj_f (fj_L a)) \<Longrightarrow> tc (fj_f a)"
  and fj_s2: "fj_s2c a \<Longrightarrow> tc (fj_f (fj_R a)) \<Longrightarrow> tc (fj_f a)"
  and fj_qf: "tc (fj_f x) \<Longrightarrow> fj_q x"
  and fj_qp: "fj_p x \<Longrightarrow> fj_q x"
  and fj_mq: "fj_q a \<Longrightarrow> tc (fj_mon a)"

declare fj_s1 [concept_intro]

declare fj_s2 [concept_intro]

declare fj_qf [simp]

declare fj_qp [simp]

declare fj_mq [concept_intro!]

axiomatization a13_a :: "'a tc \<Rightarrow> 'a tc"
  and a13_b :: "'a tc \<Rightarrow> 'a tc"
  and a13_c :: "'a tc \<Rightarrow> 'a tc"
  and a13_d :: "'a tc \<Rightarrow> 'a tc"
  and a13_e :: "'a tc \<Rightarrow> 'a tc"
  and a13_dd :: "'a tc \<Rightarrow> 'a tc"
  and a13_ee :: "'a tc \<Rightarrow> 'a tc"
  and a13_cc :: "'a tc \<Rightarrow> 'a tc"
  and a13_r :: "'a tc \<Rightarrow> 'a tc"
  and a13_L1 :: "'a tc \<Rightarrow> bool"
  and a13_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  a13_crI: "tc (a13_b x) \<Longrightarrow> tc (a13_c x) \<Longrightarrow> tc (a13_a x)"
  and a13_ringI: "tc (a13_d x) \<Longrightarrow> tc (a13_e x) \<Longrightarrow> a13_L1 x \<Longrightarrow> a13_L2 x \<Longrightarrow> tc (a13_b x)"
  and a13_d_r: "tc (a13_dd x) \<Longrightarrow> tc (a13_d x)"
  and a13_e_r: "tc (a13_ee x) \<Longrightarrow> tc (a13_e x)"
  and a13_r2: "tc (a13_r x) \<Longrightarrow> tc (a13_b x)"
  and a13_v: "tc (a13_b x) \<Longrightarrow> tc (a13_r x)"
  and a13_w: "tc (a13_r x) \<Longrightarrow> tc (a13_c x)"

declare a13_crI [concept_intro!]

declare a13_ringI [concept_intro!]

declare a13_d_r [concept_intro!]

declare a13_e_r [concept_intro!]

declare a13_r2 [concept_intro!]

declare a13_v [concept_intro]

declare a13_w [concept_intro!]

axiomatization jr_a :: "'a tc \<Rightarrow> 'a tc"
  and jr_b :: "'a tc \<Rightarrow> 'a tc"
  and jr_c :: "'a tc \<Rightarrow> 'a tc"
  and jr_d :: "'a tc \<Rightarrow> 'a tc"
  and jr_e :: "'a tc \<Rightarrow> 'a tc"
  and jr_dd :: "'a tc \<Rightarrow> 'a tc"
  and jr_ee :: "'a tc \<Rightarrow> 'a tc"
  and jr_cc :: "'a tc \<Rightarrow> 'a tc"
  and jr_h :: "'a tc \<Rightarrow> 'a tc"
  and jr_r :: "'a tc \<Rightarrow> 'a tc"
  and jr_rr :: "'a tc \<Rightarrow> 'a tc"
  and jr_r1 :: "'a tc \<Rightarrow> 'a tc"
  and jr_r2c :: "'a tc \<Rightarrow> 'a tc"
  and jr_k1 :: "'a tc \<Rightarrow> 'a tc"
  and jr_k2 :: "'a tc \<Rightarrow> 'a tc"
  and jr_k3 :: "'a tc \<Rightarrow> 'a tc"
  and jr_k4 :: "'a tc \<Rightarrow> 'a tc"
  and jr_s1 :: "'a tc \<Rightarrow> 'a tc"
  and jr_s2 :: "'a tc \<Rightarrow> 'a tc"
  and jr_s3 :: "'a tc \<Rightarrow> 'a tc"
  and jr_s4 :: "'a tc \<Rightarrow> 'a tc"
  and jr_s5 :: "'a tc \<Rightarrow> 'a tc"
  and jr_s6 :: "'a tc \<Rightarrow> 'a tc"
  and jr_L1 :: "'a tc \<Rightarrow> bool"
  and jr_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  jr_ringI: "tc (jr_d x) \<Longrightarrow> tc (jr_e x) \<Longrightarrow> jr_L1 x \<Longrightarrow> jr_L2 x \<Longrightarrow> tc (jr_b x)"
  and jr_r2: "tc (jr_r x) \<Longrightarrow> tc (jr_b x)"
  and jr_r_r: "tc (jr_rr x) \<Longrightarrow> tc (jr_r x)"
  and jr_hI: "tc (jr_k1 x) \<Longrightarrow> tc (jr_h x)"
  and jr_hJ: "tc (jr_s1 x) \<Longrightarrow> tc (jr_h x)"
  and jr_k1: "tc (jr_k2 x) \<Longrightarrow> tc (jr_k1 x)"
  and jr_k2: "tc (jr_k3 x) \<Longrightarrow> tc (jr_k2 x)"
  and jr_k3: "tc (jr_k4 x) \<Longrightarrow> tc (jr_k3 x)"
  and jr_k4: "tc (jr_b x) \<Longrightarrow> tc (jr_k4 x)"
  and jr_s1: "tc (jr_s2 x) \<Longrightarrow> tc (jr_s1 x)"
  and jr_s2: "tc (jr_s3 x) \<Longrightarrow> tc (jr_s2 x)"
  and jr_s3: "tc (jr_s4 x) \<Longrightarrow> tc (jr_s3 x)"
  and jr_s4: "tc (jr_s5 x) \<Longrightarrow> tc (jr_s4 x)"
  and jr_s5: "tc (jr_s6 x) \<Longrightarrow> tc (jr_s5 x)"
  and jr_s6: "tc (jr_b x) \<Longrightarrow> tc (jr_s6 x)"

declare jr_ringI [concept_intro!]

declare jr_r2 [concept_intro!]

declare jr_r_r [concept_intro!]

declare jr_hI [concept_intro!]

declare jr_hJ [concept_intro!]

declare jr_k1 [concept_intro]

declare jr_k2 [concept_intro]

declare jr_k3 [concept_intro]

declare jr_k4 [concept_intro]

declare jr_s1 [concept_intro!]

declare jr_s2 [concept_intro!]

declare jr_s3 [concept_intro!]

declare jr_s4 [concept_intro!]

declare jr_s5 [concept_intro!]

declare jr_s6 [concept_intro!]

axiomatization val_x :: "'a tc \<Rightarrow> 'a tc"
  and val_y :: "'a tc \<Rightarrow> 'a tc"
  and val_yy :: "'a tc \<Rightarrow> 'a tc"
  and val_v :: "'a tc \<Rightarrow> 'b \<Rightarrow> bool"

axiomatization where
  val_r: "val_v x k \<Longrightarrow> tc (val_y x) \<Longrightarrow> tc (val_x x)"
  and val_y_r: "tc (val_yy x) \<Longrightarrow> tc (val_y x)"

declare val_r [concept_intro!]

declare val_y_r [concept_intro!]


axiomatization mm_g :: "'a tc \<Rightarrow> 'a tc"
  and mm_a :: "'a tc \<Rightarrow> 'a tc"
  and mm_b :: "'a tc \<Rightarrow> 'a tc"
  and mm_c :: "'a tc \<Rightarrow> 'a tc"
  and mm_d :: "'a tc \<Rightarrow> 'a tc"
  and mm_e :: "'a tc \<Rightarrow> 'a tc"
  and mm_L1 :: "'a tc \<Rightarrow> bool"
  and mm_L2 :: "'a tc \<Rightarrow> bool"
  and mm_Q :: "'a tc \<Rightarrow> bool"
  and mm_QQ :: "'a tc \<Rightarrow> bool"
  and mm_cp :: "'a tc \<Rightarrow> bool"
  and mm_t :: "nat tc"

axiomatization where
  mm_rG: "mm_Q x \<Longrightarrow> tc (mm_g x)"
  and mm_ringI: "tc (mm_d x) \<Longrightarrow> tc (mm_e x) \<Longrightarrow> mm_L1 x \<Longrightarrow> mm_L2 x \<Longrightarrow> tc (mm_b x)"
  and mm_qa: "tc (mm_a x) \<Longrightarrow> mm_Q x"
  and mm_qq: "mm_QQ x \<Longrightarrow> mm_Q x"
  and mm_qt: "mm_QQ mm_t"
  and mm_lg: "tc (mm_g x) \<Longrightarrow> mm_L1 x"
  and mm_e_ax: "tc (mm_e x)"
  and mm_d_ax: "tc (mm_d x)"
  and mm_c_ax: "tc (mm_c x)"
  and mm_crI': "tc (mm_b x) \<Longrightarrow> tc (mm_c x) \<Longrightarrow> mm_cp x \<Longrightarrow> tc (mm_a x)"

declare mm_rG [concept_intro!]

declare mm_ringI [concept_intro!]

declare mm_qa [simp]

declare mm_qq [simp]

declare mm_qt [simp]

declare mm_lg [simp]

declare mm_e_ax [concept_intro!]

declare mm_d_ax [concept_intro!]

declare mm_c_ax [concept_intro!]

declare mm_crI' [concept_intro!]

axiomatization mc_g :: "'a tc \<Rightarrow> 'a tc"
  and mc_a :: "'a tc \<Rightarrow> 'a tc"
  and mc_b :: "'a tc \<Rightarrow> 'a tc"
  and mc_c :: "'a tc \<Rightarrow> 'a tc"
  and mc_d :: "'a tc \<Rightarrow> 'a tc"
  and mc_e :: "'a tc \<Rightarrow> 'a tc"
  and mc_L1 :: "'a tc \<Rightarrow> bool"
  and mc_L2 :: "'a tc \<Rightarrow> bool"
  and mc_Q :: "'a tc \<Rightarrow> bool"
  and mc_QQ :: "'a tc \<Rightarrow> bool"
  and mc_cp :: "'a tc \<Rightarrow> bool"
  and mc_t :: "nat tc"

axiomatization where
  mc_rG: "mc_Q x \<Longrightarrow> tc (mc_g x)"
  and mc_ringI: "tc (mc_d x) \<Longrightarrow> tc (mc_e x) \<Longrightarrow> mc_L1 x \<Longrightarrow> mc_L2 x \<Longrightarrow> tc (mc_b x)"
  and mc_qa: "tc (mc_a x) \<Longrightarrow> mc_Q x"
  and mc_qq: "mc_QQ x \<Longrightarrow> mc_Q x"
  and mc_qt: "mc_QQ mc_t"
  and mc_lg: "tc (mc_g x) \<Longrightarrow> mc_L1 x"
  and mc_e_ax: "tc (mc_e x)"
  and mc_d_ax: "tc (mc_d x)"
  and mc_c_ax: "tc (mc_c x)"
  and mc_crI': "tc (mc_b x) \<Longrightarrow> tc (mc_c x) \<Longrightarrow> mc_cp x \<Longrightarrow> tc (mc_a x)"

declare mc_rG [concept_intro!]

declare mc_ringI [concept_intro!]

declare mc_qa [simp]

declare mc_qq [simp]

declare mc_qt [simp]

declare mc_lg [simp]

declare mc_e_ax [concept_intro!]

declare mc_d_ax [concept_intro!]

declare mc_c_ax [concept_intro!]

declare mc_crI' [concept_intro!]

axiomatization v16_g :: "'a tc \<Rightarrow> 'a tc"
  and v16_a :: "'a tc \<Rightarrow> 'a tc"
  and v16_b :: "'a tc \<Rightarrow> 'a tc"
  and v16_c :: "'a tc \<Rightarrow> 'a tc"
  and v16_d :: "'a tc \<Rightarrow> 'a tc"
  and v16_e :: "'a tc \<Rightarrow> 'a tc"
  and v16_L1 :: "'a tc \<Rightarrow> bool"
  and v16_L2 :: "'a tc \<Rightarrow> bool"
  and v16_Q :: "'a tc \<Rightarrow> bool"
  and v16_QQ :: "'a tc \<Rightarrow> bool"
  and v16_cp :: "'a tc \<Rightarrow> bool"
  and v16_t :: "nat tc"

axiomatization where
  v16_rG: "v16_Q x \<Longrightarrow> tc (v16_g x)"
  and v16_ringI: "tc (v16_d x) \<Longrightarrow> tc (v16_e x) \<Longrightarrow> v16_L1 x \<Longrightarrow> v16_L2 x \<Longrightarrow> tc (v16_b x)"
  and v16_qa: "tc (v16_a x) \<Longrightarrow> v16_Q x"
  and v16_qq: "v16_QQ x \<Longrightarrow> v16_Q x"
  and v16_qt: "v16_QQ v16_t"
  and v16_lg: "tc (v16_g x) \<Longrightarrow> v16_L1 x"
  and v16_e_ax: "tc (v16_e x)"
  and v16_d_ax: "tc (v16_d x)"
  and v16_crI: "tc (v16_b x) \<Longrightarrow> tc (v16_c x) \<Longrightarrow> tc (v16_a x)"

declare v16_rG [concept_intro!]

declare v16_ringI [concept_intro!]

declare v16_qa [simp]

declare v16_qq [simp]

declare v16_qt [simp]

declare v16_lg [simp]

declare v16_e_ax [concept_intro!]

declare v16_d_ax [concept_intro!]

declare v16_crI [concept_intro!]

axiomatization jr5_g :: "'a tc \<Rightarrow> 'a tc"
  and jr5_a :: "'a tc \<Rightarrow> 'a tc"
  and jr5_b :: "'a tc \<Rightarrow> 'a tc"
  and jr5_c :: "'a tc \<Rightarrow> 'a tc"
  and jr5_d :: "'a tc \<Rightarrow> 'a tc"
  and jr5_e :: "'a tc \<Rightarrow> 'a tc"
  and jr5_L1 :: "'a tc \<Rightarrow> bool"
  and jr5_L2 :: "'a tc \<Rightarrow> bool"
  and jr5_Q :: "'a tc \<Rightarrow> bool"
  and jr5_QQ :: "'a tc \<Rightarrow> bool"
  and jr5_cp :: "'a tc \<Rightarrow> bool"
  and jr5_t :: "nat tc"

axiomatization where
  jr5_ringI: "tc (jr5_d x) \<Longrightarrow> tc (jr5_e x) \<Longrightarrow> jr5_L1 x \<Longrightarrow> jr5_L2 x \<Longrightarrow> tc (jr5_b x)"
  and jr5_qa: "tc (jr5_a x) \<Longrightarrow> jr5_Q x"
  and jr5_qq: "jr5_QQ x \<Longrightarrow> jr5_Q x"
  and jr5_qt: "jr5_QQ jr5_t"
  and jr5_e_ax: "tc (jr5_e x)"
  and jr5_c_ax: "tc (jr5_c x)"
  and jr5_crI': "tc (jr5_b x) \<Longrightarrow> tc (jr5_c x) \<Longrightarrow> jr5_cp x \<Longrightarrow> tc (jr5_a x)"
  and jr5_rD: "jr5_Q x \<Longrightarrow> tc (jr5_d x)"

declare jr5_ringI [concept_intro!]

declare jr5_qa [simp]

declare jr5_qq [simp]

declare jr5_qt [simp]

declare jr5_e_ax [concept_intro!]

declare jr5_c_ax [concept_intro!]

declare jr5_crI' [concept_intro!]

declare jr5_rD [concept_intro!]

axiomatization f6_g :: "'a tc \<Rightarrow> 'a tc"
  and f6_a :: "'a tc \<Rightarrow> 'a tc"
  and f6_b :: "'a tc \<Rightarrow> 'a tc"
  and f6_c :: "'a tc \<Rightarrow> 'a tc"
  and f6_d :: "'a tc \<Rightarrow> 'a tc"
  and f6_e :: "'a tc \<Rightarrow> 'a tc"
  and f6_L1 :: "'a tc \<Rightarrow> bool"
  and f6_L2 :: "'a tc \<Rightarrow> bool"
  and f6_Q :: "'a tc \<Rightarrow> bool"
  and f6_QQ :: "'a tc \<Rightarrow> bool"
  and f6_cp :: "'a tc \<Rightarrow> bool"
  and f6_t :: "nat tc"

axiomatization where
  f6_ringI: "tc (f6_d x) \<Longrightarrow> tc (f6_e x) \<Longrightarrow> f6_L1 x \<Longrightarrow> f6_L2 x \<Longrightarrow> tc (f6_b x)"
  and f6_qa: "tc (f6_a x) \<Longrightarrow> f6_Q x"
  and f6_qq: "f6_QQ x \<Longrightarrow> f6_Q x"
  and f6_qt: "f6_QQ f6_t"
  and f6_d_ax: "tc (f6_d x)"
  and f6_c_ax: "tc (f6_c x)"
  and f6_crI': "tc (f6_b x) \<Longrightarrow> tc (f6_c x) \<Longrightarrow> f6_cp x \<Longrightarrow> tc (f6_a x)"
  and f6_crI: "tc (f6_b x) \<Longrightarrow> tc (f6_c x) \<Longrightarrow> tc (f6_a x)"
  and f6_rD: "f6_Q x \<Longrightarrow> tc (f6_e x)"

declare f6_ringI [concept_intro!]

declare f6_qa [simp]

declare f6_qq [simp]

declare f6_qt [simp]

declare f6_d_ax [concept_intro!]

declare f6_c_ax [concept_intro!]

declare f6_crI' [concept_intro!]

declare f6_crI [concept_intro!]

declare f6_rD [concept_intro!]

axiomatization jr5c_g :: "'a tc \<Rightarrow> 'a tc"
  and jr5c_a :: "'a tc \<Rightarrow> 'a tc"
  and jr5c_b :: "'a tc \<Rightarrow> 'a tc"
  and jr5c_c :: "'a tc \<Rightarrow> 'a tc"
  and jr5c_d :: "'a tc \<Rightarrow> 'a tc"
  and jr5c_e :: "'a tc \<Rightarrow> 'a tc"
  and jr5c_L1 :: "'a tc \<Rightarrow> bool"
  and jr5c_L2 :: "'a tc \<Rightarrow> bool"
  and jr5c_Q :: "'a tc \<Rightarrow> bool"
  and jr5c_QQ :: "'a tc \<Rightarrow> bool"
  and jr5c_cp :: "'a tc \<Rightarrow> bool"
  and jr5c_t :: "nat tc"

axiomatization where
  jr5c_ringI: "tc (jr5c_d x) \<Longrightarrow> tc (jr5c_e x) \<Longrightarrow> jr5c_L1 x \<Longrightarrow> jr5c_L2 x \<Longrightarrow> tc (jr5c_b x)"
  and jr5c_qa: "tc (jr5c_a x) \<Longrightarrow> jr5c_Q x"
  and jr5c_qq: "jr5c_QQ x \<Longrightarrow> jr5c_Q x"
  and jr5c_qt: "jr5c_QQ jr5c_t"
  and jr5c_e_ax: "tc (jr5c_e x)"
  and jr5c_c_ax: "tc (jr5c_c x)"
  and jr5c_crI': "tc (jr5c_b x) \<Longrightarrow> tc (jr5c_c x) \<Longrightarrow> jr5c_cp x \<Longrightarrow> tc (jr5c_a x)"
  and jr5c_rD: "jr5c_Q x \<Longrightarrow> tc (jr5c_d x)"

declare jr5c_ringI [concept_intro!]

declare jr5c_qa [simp]

declare jr5c_qq [simp]

declare jr5c_qt [simp]

declare jr5c_e_ax [concept_intro!]

declare jr5c_c_ax [concept_intro!]

declare jr5c_crI' [concept_intro!]

declare jr5c_rD [concept_intro!]

axiomatization c1_T :: "'a tc \<Rightarrow> 'a tc"
  and c1_p :: "'a tc \<Rightarrow> 'a tc"
  and c1_w :: "'a tc \<Rightarrow> 'a tc"
  and c1_o :: "'a tc \<Rightarrow> 'a tc"
  and c1_b :: "'a tc \<Rightarrow> 'a tc"
  and c1_k :: "'a tc \<Rightarrow> 'a tc"
  and c1_a :: "'a tc \<Rightarrow> 'a tc"
  and c1_a1 :: "'a tc \<Rightarrow> 'a tc"
  and c1_v :: "'a tc \<Rightarrow> 'a tc"
  and c1_r :: "'a tc \<Rightarrow> 'a tc"
  and c1_v1 :: "'a tc \<Rightarrow> 'a tc"
  and c1_w1 :: "'a tc \<Rightarrow> 'a tc"
  and c1_w2 :: "'a tc \<Rightarrow> 'a tc"
  and c1_w3 :: "'a tc \<Rightarrow> 'a tc"
  and c1_w4 :: "'a tc \<Rightarrow> 'a tc"
  and c1_k1 :: "'a tc \<Rightarrow> 'a tc"
  and c1_k2 :: "'a tc \<Rightarrow> 'a tc"
  and c1_k3 :: "'a tc \<Rightarrow> 'a tc"
  and c1_k4 :: "'a tc \<Rightarrow> 'a tc"
  and c1_k5 :: "'a tc \<Rightarrow> 'a tc"
  and c1_k6 :: "'a tc \<Rightarrow> 'a tc"
  and c1_k7 :: "'a tc \<Rightarrow> 'a tc"
  and c1_k8 :: "'a tc \<Rightarrow> 'a tc"
  and c1_k9 :: "'a tc \<Rightarrow> 'a tc"
  and c1_C :: "'a tc \<Rightarrow> bool"

axiomatization where
  c1_tK: "tc (c1_p x) \<Longrightarrow> tc (c1_w x) \<Longrightarrow> tc (c1_T x)"
  and c1_tJ: "tc (c1_o x) \<Longrightarrow> tc (c1_b x) \<Longrightarrow> tc (c1_k x) \<Longrightarrow> tc (c1_T x)"
  and c1_o2: "tc (c1_a x) \<Longrightarrow> tc (c1_o x)"
  and c1_o1: "tc (c1_b x) \<Longrightarrow> tc (c1_o x)"
  and c1_z0: "tc (c1_a1 x) \<Longrightarrow> tc (c1_a x)"
  and c1_b1: "tc (c1_p x) \<Longrightarrow> tc (c1_b x)"
  and c1_b2: "tc (c1_v x) \<Longrightarrow> tc (c1_b x)"
  and c1_pR: "tc (c1_r x) \<Longrightarrow> tc (c1_p x)"
  and c1_rI: "c1_C x \<Longrightarrow> tc (c1_r x)"
  and c1_v_r: "tc (c1_v1 x) \<Longrightarrow> tc (c1_v x)"
  and c1_w_r: "tc (c1_w1 x) \<Longrightarrow> tc (c1_w x)"
  and c1_w1_r: "tc (c1_w2 x) \<Longrightarrow> tc (c1_w1 x)"
  and c1_w2_r: "tc (c1_w3 x) \<Longrightarrow> tc (c1_w2 x)"
  and c1_w3_r: "tc (c1_w4 x) \<Longrightarrow> tc (c1_w3 x)"
  and c1_k_r: "tc (c1_k1 x) \<Longrightarrow> tc (c1_k x)"
  and c1_k1_r: "tc (c1_k2 x) \<Longrightarrow> tc (c1_k1 x)"
  and c1_k2_r: "tc (c1_k3 x) \<Longrightarrow> tc (c1_k2 x)"
  and c1_k3_r: "tc (c1_k4 x) \<Longrightarrow> tc (c1_k3 x)"
  and c1_k4_r: "tc (c1_k5 x) \<Longrightarrow> tc (c1_k4 x)"
  and c1_k5_r: "tc (c1_k6 x) \<Longrightarrow> tc (c1_k5 x)"
  and c1_k6_r: "tc (c1_k7 x) \<Longrightarrow> tc (c1_k6 x)"
  and c1_k7_r: "tc (c1_k8 x) \<Longrightarrow> tc (c1_k7 x)"
  and c1_k8_r: "tc (c1_k9 x) \<Longrightarrow> tc (c1_k8 x)"

declare c1_tK [concept_intro!]

declare c1_tJ [concept_intro!]

declare c1_o2 [concept_intro!]

declare c1_o1 [concept_intro!]

declare c1_z0 [concept_intro!]

declare c1_b1 [concept_intro!]

declare c1_b2 [concept_intro!]

declare c1_pR [concept_intro!]

declare c1_rI [concept_intro!]

declare c1_v_r [concept_intro!]

declare c1_w_r [concept_intro!]

declare c1_w1_r [concept_intro!]

declare c1_w2_r [concept_intro!]

declare c1_w3_r [concept_intro!]

declare c1_k_r [concept_intro!]

declare c1_k1_r [concept_intro!]

declare c1_k2_r [concept_intro!]

declare c1_k3_r [concept_intro!]

declare c1_k4_r [concept_intro!]

declare c1_k5_r [concept_intro!]

declare c1_k6_r [concept_intro!]

declare c1_k7_r [concept_intro!]

declare c1_k8_r [concept_intro!]

axiomatization c7_T :: "'a tc \<Rightarrow> 'a tc"
  and c7_p :: "'a tc \<Rightarrow> 'a tc"
  and c7_w :: "'a tc \<Rightarrow> 'a tc"
  and c7_o :: "'a tc \<Rightarrow> 'a tc"
  and c7_b :: "'a tc \<Rightarrow> 'a tc"
  and c7_k :: "'a tc \<Rightarrow> 'a tc"
  and c7_a :: "'a tc \<Rightarrow> 'a tc"
  and c7_a1 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v :: "'a tc \<Rightarrow> 'a tc"
  and c7_r :: "'a tc \<Rightarrow> 'a tc"
  and c7_n :: "'a tc \<Rightarrow> 'a tc"
  and c7_v1 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v2 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v3 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v4 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v5 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v6 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v7 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v8 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v9 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v10 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v11 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v12 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v13 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v14 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v15 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v16 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v17 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v18 :: "'a tc \<Rightarrow> 'a tc"
  and c7_v19 :: "'a tc \<Rightarrow> 'a tc"
  and c7_w1 :: "'a tc \<Rightarrow> 'a tc"
  and c7_w2 :: "'a tc \<Rightarrow> 'a tc"
  and c7_w3 :: "'a tc \<Rightarrow> 'a tc"
  and c7_w4 :: "'a tc \<Rightarrow> 'a tc"
  and c7_k1 :: "'a tc \<Rightarrow> 'a tc"
  and c7_k2 :: "'a tc \<Rightarrow> 'a tc"
  and c7_k3 :: "'a tc \<Rightarrow> 'a tc"
  and c7_k4 :: "'a tc \<Rightarrow> 'a tc"
  and c7_k5 :: "'a tc \<Rightarrow> 'a tc"
  and c7_k6 :: "'a tc \<Rightarrow> 'a tc"
  and c7_k7 :: "'a tc \<Rightarrow> 'a tc"
  and c7_k8 :: "'a tc \<Rightarrow> 'a tc"
  and c7_k9 :: "'a tc \<Rightarrow> 'a tc"
  and c7_n1 :: "'a tc \<Rightarrow> 'a tc"
  and c7_n2 :: "'a tc \<Rightarrow> 'a tc"
  and c7_n3 :: "'a tc \<Rightarrow> 'a tc"
  and c7_n4 :: "'a tc \<Rightarrow> 'a tc"
  and c7_n5 :: "'a tc \<Rightarrow> 'a tc"
  and c7_n6 :: "'a tc \<Rightarrow> 'a tc"
  and c7_n7 :: "'a tc \<Rightarrow> 'a tc"
  and c7_n8 :: "'a tc \<Rightarrow> 'a tc"
  and c7_n9 :: "'a tc \<Rightarrow> 'a tc"
  and c7_n10 :: "'a tc \<Rightarrow> 'a tc"
  and c7_n11 :: "'a tc \<Rightarrow> 'a tc"
  and c7_C :: "'a tc \<Rightarrow> bool"

axiomatization where
  c7_tK: "tc (c7_p x) \<Longrightarrow> tc (c7_w x) \<Longrightarrow> tc (c7_T x)"
  and c7_tJ: "tc (c7_o x) \<Longrightarrow> tc (c7_b x) \<Longrightarrow> tc (c7_k x) \<Longrightarrow> tc (c7_T x)"
  and c7_tL: "tc (c7_n x) \<Longrightarrow> tc (c7_k1 x) \<Longrightarrow> tc (c7_T x)"
  and c7_o2: "tc (c7_a x) \<Longrightarrow> tc (c7_o x)"
  and c7_o1: "tc (c7_b x) \<Longrightarrow> tc (c7_o x)"
  and c7_z0: "tc (c7_a1 x) \<Longrightarrow> tc (c7_a x)"
  and c7_b1: "tc (c7_p x) \<Longrightarrow> tc (c7_b x)"
  and c7_b2: "tc (c7_v x) \<Longrightarrow> tc (c7_b x)"
  and c7_pR: "tc (c7_r x) \<Longrightarrow> tc (c7_p x)"
  and c7_rI: "c7_C x \<Longrightarrow> tc (c7_r x)"
  and c7_v_r: "tc (c7_v1 x) \<Longrightarrow> tc (c7_v x)"
  and c7_v1_r: "tc (c7_v2 x) \<Longrightarrow> tc (c7_v1 x)"
  and c7_v2_r: "tc (c7_v3 x) \<Longrightarrow> tc (c7_v2 x)"
  and c7_v3_r: "tc (c7_v4 x) \<Longrightarrow> tc (c7_v3 x)"
  and c7_v4_r: "tc (c7_v5 x) \<Longrightarrow> tc (c7_v4 x)"
  and c7_v5_r: "tc (c7_v6 x) \<Longrightarrow> tc (c7_v5 x)"
  and c7_v6_r: "tc (c7_v7 x) \<Longrightarrow> tc (c7_v6 x)"
  and c7_v7_r: "tc (c7_v8 x) \<Longrightarrow> tc (c7_v7 x)"
  and c7_v8_r: "tc (c7_v9 x) \<Longrightarrow> tc (c7_v8 x)"
  and c7_v9_r: "tc (c7_v10 x) \<Longrightarrow> tc (c7_v9 x)"
  and c7_v10_r: "tc (c7_v11 x) \<Longrightarrow> tc (c7_v10 x)"
  and c7_v11_r: "tc (c7_v12 x) \<Longrightarrow> tc (c7_v11 x)"
  and c7_v12_r: "tc (c7_v13 x) \<Longrightarrow> tc (c7_v12 x)"
  and c7_v13_r: "tc (c7_v14 x) \<Longrightarrow> tc (c7_v13 x)"
  and c7_v14_r: "tc (c7_v15 x) \<Longrightarrow> tc (c7_v14 x)"
  and c7_v15_r: "tc (c7_v16 x) \<Longrightarrow> tc (c7_v15 x)"
  and c7_v16_r: "tc (c7_v17 x) \<Longrightarrow> tc (c7_v16 x)"
  and c7_v17_r: "tc (c7_v18 x) \<Longrightarrow> tc (c7_v17 x)"
  and c7_v18_r: "tc (c7_v19 x) \<Longrightarrow> tc (c7_v18 x)"
  and c7_w_r: "tc (c7_w1 x) \<Longrightarrow> tc (c7_w x)"
  and c7_w1_r: "tc (c7_w2 x) \<Longrightarrow> tc (c7_w1 x)"
  and c7_w2_r: "tc (c7_w3 x) \<Longrightarrow> tc (c7_w2 x)"
  and c7_w3_r: "tc (c7_w4 x) \<Longrightarrow> tc (c7_w3 x)"
  and c7_k_r: "tc (c7_k1 x) \<Longrightarrow> tc (c7_k x)"
  and c7_k1_r: "tc (c7_k2 x) \<Longrightarrow> tc (c7_k1 x)"
  and c7_k2_r: "tc (c7_k3 x) \<Longrightarrow> tc (c7_k2 x)"
  and c7_k3_r: "tc (c7_k4 x) \<Longrightarrow> tc (c7_k3 x)"
  and c7_k4_r: "tc (c7_k5 x) \<Longrightarrow> tc (c7_k4 x)"
  and c7_k5_r: "tc (c7_k6 x) \<Longrightarrow> tc (c7_k5 x)"
  and c7_k6_r: "tc (c7_k7 x) \<Longrightarrow> tc (c7_k6 x)"
  and c7_k7_r: "tc (c7_k8 x) \<Longrightarrow> tc (c7_k7 x)"
  and c7_k8_r: "tc (c7_k9 x) \<Longrightarrow> tc (c7_k8 x)"
  and c7_n_r: "tc (c7_n1 x) \<Longrightarrow> tc (c7_n x)"
  and c7_n1_r: "tc (c7_n2 x) \<Longrightarrow> tc (c7_n1 x)"
  and c7_n2_r: "tc (c7_n3 x) \<Longrightarrow> tc (c7_n2 x)"
  and c7_n3_r: "tc (c7_n4 x) \<Longrightarrow> tc (c7_n3 x)"
  and c7_n4_r: "tc (c7_n5 x) \<Longrightarrow> tc (c7_n4 x)"
  and c7_n5_r: "tc (c7_n6 x) \<Longrightarrow> tc (c7_n5 x)"
  and c7_n6_r: "tc (c7_n7 x) \<Longrightarrow> tc (c7_n6 x)"
  and c7_n7_r: "tc (c7_n8 x) \<Longrightarrow> tc (c7_n7 x)"
  and c7_n8_r: "tc (c7_n9 x) \<Longrightarrow> tc (c7_n8 x)"
  and c7_n9_r: "tc (c7_n10 x) \<Longrightarrow> tc (c7_n9 x)"
  and c7_n10_r: "tc (c7_n11 x) \<Longrightarrow> tc (c7_n10 x)"

declare c7_tK [concept_intro!]

declare c7_tJ [concept_intro!]

declare c7_tL [concept_intro!]

declare c7_o2 [concept_intro!]

declare c7_o1 [concept_intro!]

declare c7_z0 [concept_intro!]

declare c7_b1 [concept_intro!]

declare c7_b2 [concept_intro!]

declare c7_pR [concept_intro!]

declare c7_rI [concept_intro!]

declare c7_v_r [concept_intro!]

declare c7_v1_r [concept_intro!]

declare c7_v2_r [concept_intro!]

declare c7_v3_r [concept_intro!]

declare c7_v4_r [concept_intro!]

declare c7_v5_r [concept_intro!]

declare c7_v6_r [concept_intro!]

declare c7_v7_r [concept_intro!]

declare c7_v8_r [concept_intro!]

declare c7_v9_r [concept_intro!]

declare c7_v10_r [concept_intro!]

declare c7_v11_r [concept_intro!]

declare c7_v12_r [concept_intro!]

declare c7_v13_r [concept_intro!]

declare c7_v14_r [concept_intro!]

declare c7_v15_r [concept_intro!]

declare c7_v16_r [concept_intro!]

declare c7_v17_r [concept_intro!]

declare c7_v18_r [concept_intro!]

declare c7_w_r [concept_intro!]

declare c7_w1_r [concept_intro!]

declare c7_w2_r [concept_intro!]

declare c7_w3_r [concept_intro!]

declare c7_k_r [concept_intro!]

declare c7_k1_r [concept_intro!]

declare c7_k2_r [concept_intro!]

declare c7_k3_r [concept_intro!]

declare c7_k4_r [concept_intro!]

declare c7_k5_r [concept_intro!]

declare c7_k6_r [concept_intro!]

declare c7_k7_r [concept_intro!]

declare c7_k8_r [concept_intro!]

declare c7_n_r [concept_intro!]

declare c7_n1_r [concept_intro!]

declare c7_n2_r [concept_intro!]

declare c7_n3_r [concept_intro!]

declare c7_n4_r [concept_intro!]

declare c7_n5_r [concept_intro!]

declare c7_n6_r [concept_intro!]

declare c7_n7_r [concept_intro!]

declare c7_n8_r [concept_intro!]

declare c7_n9_r [concept_intro!]

declare c7_n10_r [concept_intro!]

axiomatization c5_T :: "'a tc \<Rightarrow> 'a tc"
  and c5_p :: "'a tc \<Rightarrow> 'a tc"
  and c5_w :: "'a tc \<Rightarrow> 'a tc"
  and c5_o :: "'a tc \<Rightarrow> 'a tc"
  and c5_b :: "'a tc \<Rightarrow> 'a tc"
  and c5_k :: "'a tc \<Rightarrow> 'a tc"
  and c5_a :: "'a tc \<Rightarrow> 'a tc"
  and c5_a1 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v :: "'a tc \<Rightarrow> 'a tc"
  and c5_r :: "'a tc \<Rightarrow> 'a tc"
  and c5_v1 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v2 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v3 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v4 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v5 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v6 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v7 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v8 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v9 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v10 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v11 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v12 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v13 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v14 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v15 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v16 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v17 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v18 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v19 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v20 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v21 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v22 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v23 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v24 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v25 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v26 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v27 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v28 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v29 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v30 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v31 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v32 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v33 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v34 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v35 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v36 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v37 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v38 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v39 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v40 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v41 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v42 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v43 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v44 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v45 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v46 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v47 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v48 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v49 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v50 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v51 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v52 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v53 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v54 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v55 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v56 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v57 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v58 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v59 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v60 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v61 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v62 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v63 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v64 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v65 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v66 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v67 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v68 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v69 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v70 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v71 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v72 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v73 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v74 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v75 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v76 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v77 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v78 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v79 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v80 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v81 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v82 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v83 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v84 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v85 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v86 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v87 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v88 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v89 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v90 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v91 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v92 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v93 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v94 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v95 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v96 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v97 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v98 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v99 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v100 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v101 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v102 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v103 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v104 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v105 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v106 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v107 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v108 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v109 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v110 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v111 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v112 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v113 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v114 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v115 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v116 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v117 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v118 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v119 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v120 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v121 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v122 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v123 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v124 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v125 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v126 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v127 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v128 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v129 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v130 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v131 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v132 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v133 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v134 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v135 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v136 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v137 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v138 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v139 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v140 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v141 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v142 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v143 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v144 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v145 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v146 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v147 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v148 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v149 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v150 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v151 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v152 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v153 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v154 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v155 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v156 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v157 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v158 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v159 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v160 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v161 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v162 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v163 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v164 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v165 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v166 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v167 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v168 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v169 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v170 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v171 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v172 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v173 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v174 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v175 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v176 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v177 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v178 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v179 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v180 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v181 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v182 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v183 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v184 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v185 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v186 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v187 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v188 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v189 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v190 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v191 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v192 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v193 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v194 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v195 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v196 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v197 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v198 :: "'a tc \<Rightarrow> 'a tc"
  and c5_v199 :: "'a tc \<Rightarrow> 'a tc"
  and c5_w1 :: "'a tc \<Rightarrow> 'a tc"
  and c5_w2 :: "'a tc \<Rightarrow> 'a tc"
  and c5_w3 :: "'a tc \<Rightarrow> 'a tc"
  and c5_w4 :: "'a tc \<Rightarrow> 'a tc"
  and c5_k1 :: "'a tc \<Rightarrow> 'a tc"
  and c5_k2 :: "'a tc \<Rightarrow> 'a tc"
  and c5_k3 :: "'a tc \<Rightarrow> 'a tc"
  and c5_k4 :: "'a tc \<Rightarrow> 'a tc"
  and c5_k5 :: "'a tc \<Rightarrow> 'a tc"
  and c5_k6 :: "'a tc \<Rightarrow> 'a tc"
  and c5_k7 :: "'a tc \<Rightarrow> 'a tc"
  and c5_k8 :: "'a tc \<Rightarrow> 'a tc"
  and c5_k9 :: "'a tc \<Rightarrow> 'a tc"
  and c5_C :: "'a tc \<Rightarrow> bool"

axiomatization where
  c5_tK: "tc (c5_p x) \<Longrightarrow> tc (c5_w x) \<Longrightarrow> tc (c5_T x)"
  and c5_tJ: "tc (c5_o x) \<Longrightarrow> tc (c5_b x) \<Longrightarrow> tc (c5_k x) \<Longrightarrow> tc (c5_T x)"
  and c5_o2: "tc (c5_a x) \<Longrightarrow> tc (c5_o x)"
  and c5_o1: "tc (c5_b x) \<Longrightarrow> tc (c5_o x)"
  and c5_z0: "tc (c5_a1 x) \<Longrightarrow> tc (c5_a x)"
  and c5_b1: "tc (c5_p x) \<Longrightarrow> tc (c5_b x)"
  and c5_b2: "tc (c5_v x) \<Longrightarrow> tc (c5_b x)"
  and c5_pR: "tc (c5_r x) \<Longrightarrow> tc (c5_p x)"
  and c5_rI: "c5_C x \<Longrightarrow> tc (c5_r x)"
  and c5_v_r: "tc (c5_v1 x) \<Longrightarrow> tc (c5_v x)"
  and c5_v1_r: "tc (c5_v2 x) \<Longrightarrow> tc (c5_v1 x)"
  and c5_v2_r: "tc (c5_v3 x) \<Longrightarrow> tc (c5_v2 x)"
  and c5_v3_r: "tc (c5_v4 x) \<Longrightarrow> tc (c5_v3 x)"
  and c5_v4_r: "tc (c5_v5 x) \<Longrightarrow> tc (c5_v4 x)"
  and c5_v5_r: "tc (c5_v6 x) \<Longrightarrow> tc (c5_v5 x)"
  and c5_v6_r: "tc (c5_v7 x) \<Longrightarrow> tc (c5_v6 x)"
  and c5_v7_r: "tc (c5_v8 x) \<Longrightarrow> tc (c5_v7 x)"
  and c5_v8_r: "tc (c5_v9 x) \<Longrightarrow> tc (c5_v8 x)"
  and c5_v9_r: "tc (c5_v10 x) \<Longrightarrow> tc (c5_v9 x)"
  and c5_v10_r: "tc (c5_v11 x) \<Longrightarrow> tc (c5_v10 x)"
  and c5_v11_r: "tc (c5_v12 x) \<Longrightarrow> tc (c5_v11 x)"
  and c5_v12_r: "tc (c5_v13 x) \<Longrightarrow> tc (c5_v12 x)"
  and c5_v13_r: "tc (c5_v14 x) \<Longrightarrow> tc (c5_v13 x)"
  and c5_v14_r: "tc (c5_v15 x) \<Longrightarrow> tc (c5_v14 x)"
  and c5_v15_r: "tc (c5_v16 x) \<Longrightarrow> tc (c5_v15 x)"
  and c5_v16_r: "tc (c5_v17 x) \<Longrightarrow> tc (c5_v16 x)"
  and c5_v17_r: "tc (c5_v18 x) \<Longrightarrow> tc (c5_v17 x)"
  and c5_v18_r: "tc (c5_v19 x) \<Longrightarrow> tc (c5_v18 x)"
  and c5_v19_r: "tc (c5_v20 x) \<Longrightarrow> tc (c5_v19 x)"
  and c5_v20_r: "tc (c5_v21 x) \<Longrightarrow> tc (c5_v20 x)"
  and c5_v21_r: "tc (c5_v22 x) \<Longrightarrow> tc (c5_v21 x)"
  and c5_v22_r: "tc (c5_v23 x) \<Longrightarrow> tc (c5_v22 x)"
  and c5_v23_r: "tc (c5_v24 x) \<Longrightarrow> tc (c5_v23 x)"
  and c5_v24_r: "tc (c5_v25 x) \<Longrightarrow> tc (c5_v24 x)"
  and c5_v25_r: "tc (c5_v26 x) \<Longrightarrow> tc (c5_v25 x)"
  and c5_v26_r: "tc (c5_v27 x) \<Longrightarrow> tc (c5_v26 x)"
  and c5_v27_r: "tc (c5_v28 x) \<Longrightarrow> tc (c5_v27 x)"
  and c5_v28_r: "tc (c5_v29 x) \<Longrightarrow> tc (c5_v28 x)"
  and c5_v29_r: "tc (c5_v30 x) \<Longrightarrow> tc (c5_v29 x)"
  and c5_v30_r: "tc (c5_v31 x) \<Longrightarrow> tc (c5_v30 x)"
  and c5_v31_r: "tc (c5_v32 x) \<Longrightarrow> tc (c5_v31 x)"
  and c5_v32_r: "tc (c5_v33 x) \<Longrightarrow> tc (c5_v32 x)"
  and c5_v33_r: "tc (c5_v34 x) \<Longrightarrow> tc (c5_v33 x)"
  and c5_v34_r: "tc (c5_v35 x) \<Longrightarrow> tc (c5_v34 x)"
  and c5_v35_r: "tc (c5_v36 x) \<Longrightarrow> tc (c5_v35 x)"
  and c5_v36_r: "tc (c5_v37 x) \<Longrightarrow> tc (c5_v36 x)"
  and c5_v37_r: "tc (c5_v38 x) \<Longrightarrow> tc (c5_v37 x)"
  and c5_v38_r: "tc (c5_v39 x) \<Longrightarrow> tc (c5_v38 x)"
  and c5_v39_r: "tc (c5_v40 x) \<Longrightarrow> tc (c5_v39 x)"
  and c5_v40_r: "tc (c5_v41 x) \<Longrightarrow> tc (c5_v40 x)"
  and c5_v41_r: "tc (c5_v42 x) \<Longrightarrow> tc (c5_v41 x)"
  and c5_v42_r: "tc (c5_v43 x) \<Longrightarrow> tc (c5_v42 x)"
  and c5_v43_r: "tc (c5_v44 x) \<Longrightarrow> tc (c5_v43 x)"
  and c5_v44_r: "tc (c5_v45 x) \<Longrightarrow> tc (c5_v44 x)"
  and c5_v45_r: "tc (c5_v46 x) \<Longrightarrow> tc (c5_v45 x)"
  and c5_v46_r: "tc (c5_v47 x) \<Longrightarrow> tc (c5_v46 x)"
  and c5_v47_r: "tc (c5_v48 x) \<Longrightarrow> tc (c5_v47 x)"
  and c5_v48_r: "tc (c5_v49 x) \<Longrightarrow> tc (c5_v48 x)"
  and c5_v49_r: "tc (c5_v50 x) \<Longrightarrow> tc (c5_v49 x)"
  and c5_v50_r: "tc (c5_v51 x) \<Longrightarrow> tc (c5_v50 x)"
  and c5_v51_r: "tc (c5_v52 x) \<Longrightarrow> tc (c5_v51 x)"
  and c5_v52_r: "tc (c5_v53 x) \<Longrightarrow> tc (c5_v52 x)"
  and c5_v53_r: "tc (c5_v54 x) \<Longrightarrow> tc (c5_v53 x)"
  and c5_v54_r: "tc (c5_v55 x) \<Longrightarrow> tc (c5_v54 x)"
  and c5_v55_r: "tc (c5_v56 x) \<Longrightarrow> tc (c5_v55 x)"
  and c5_v56_r: "tc (c5_v57 x) \<Longrightarrow> tc (c5_v56 x)"
  and c5_v57_r: "tc (c5_v58 x) \<Longrightarrow> tc (c5_v57 x)"
  and c5_v58_r: "tc (c5_v59 x) \<Longrightarrow> tc (c5_v58 x)"
  and c5_v59_r: "tc (c5_v60 x) \<Longrightarrow> tc (c5_v59 x)"
  and c5_v60_r: "tc (c5_v61 x) \<Longrightarrow> tc (c5_v60 x)"
  and c5_v61_r: "tc (c5_v62 x) \<Longrightarrow> tc (c5_v61 x)"
  and c5_v62_r: "tc (c5_v63 x) \<Longrightarrow> tc (c5_v62 x)"
  and c5_v63_r: "tc (c5_v64 x) \<Longrightarrow> tc (c5_v63 x)"
  and c5_v64_r: "tc (c5_v65 x) \<Longrightarrow> tc (c5_v64 x)"
  and c5_v65_r: "tc (c5_v66 x) \<Longrightarrow> tc (c5_v65 x)"
  and c5_v66_r: "tc (c5_v67 x) \<Longrightarrow> tc (c5_v66 x)"
  and c5_v67_r: "tc (c5_v68 x) \<Longrightarrow> tc (c5_v67 x)"
  and c5_v68_r: "tc (c5_v69 x) \<Longrightarrow> tc (c5_v68 x)"
  and c5_v69_r: "tc (c5_v70 x) \<Longrightarrow> tc (c5_v69 x)"
  and c5_v70_r: "tc (c5_v71 x) \<Longrightarrow> tc (c5_v70 x)"
  and c5_v71_r: "tc (c5_v72 x) \<Longrightarrow> tc (c5_v71 x)"
  and c5_v72_r: "tc (c5_v73 x) \<Longrightarrow> tc (c5_v72 x)"
  and c5_v73_r: "tc (c5_v74 x) \<Longrightarrow> tc (c5_v73 x)"
  and c5_v74_r: "tc (c5_v75 x) \<Longrightarrow> tc (c5_v74 x)"
  and c5_v75_r: "tc (c5_v76 x) \<Longrightarrow> tc (c5_v75 x)"
  and c5_v76_r: "tc (c5_v77 x) \<Longrightarrow> tc (c5_v76 x)"
  and c5_v77_r: "tc (c5_v78 x) \<Longrightarrow> tc (c5_v77 x)"
  and c5_v78_r: "tc (c5_v79 x) \<Longrightarrow> tc (c5_v78 x)"
  and c5_v79_r: "tc (c5_v80 x) \<Longrightarrow> tc (c5_v79 x)"
  and c5_v80_r: "tc (c5_v81 x) \<Longrightarrow> tc (c5_v80 x)"
  and c5_v81_r: "tc (c5_v82 x) \<Longrightarrow> tc (c5_v81 x)"
  and c5_v82_r: "tc (c5_v83 x) \<Longrightarrow> tc (c5_v82 x)"
  and c5_v83_r: "tc (c5_v84 x) \<Longrightarrow> tc (c5_v83 x)"
  and c5_v84_r: "tc (c5_v85 x) \<Longrightarrow> tc (c5_v84 x)"
  and c5_v85_r: "tc (c5_v86 x) \<Longrightarrow> tc (c5_v85 x)"
  and c5_v86_r: "tc (c5_v87 x) \<Longrightarrow> tc (c5_v86 x)"
  and c5_v87_r: "tc (c5_v88 x) \<Longrightarrow> tc (c5_v87 x)"
  and c5_v88_r: "tc (c5_v89 x) \<Longrightarrow> tc (c5_v88 x)"
  and c5_v89_r: "tc (c5_v90 x) \<Longrightarrow> tc (c5_v89 x)"
  and c5_v90_r: "tc (c5_v91 x) \<Longrightarrow> tc (c5_v90 x)"
  and c5_v91_r: "tc (c5_v92 x) \<Longrightarrow> tc (c5_v91 x)"
  and c5_v92_r: "tc (c5_v93 x) \<Longrightarrow> tc (c5_v92 x)"
  and c5_v93_r: "tc (c5_v94 x) \<Longrightarrow> tc (c5_v93 x)"
  and c5_v94_r: "tc (c5_v95 x) \<Longrightarrow> tc (c5_v94 x)"
  and c5_v95_r: "tc (c5_v96 x) \<Longrightarrow> tc (c5_v95 x)"
  and c5_v96_r: "tc (c5_v97 x) \<Longrightarrow> tc (c5_v96 x)"
  and c5_v97_r: "tc (c5_v98 x) \<Longrightarrow> tc (c5_v97 x)"
  and c5_v98_r: "tc (c5_v99 x) \<Longrightarrow> tc (c5_v98 x)"
  and c5_v99_r: "tc (c5_v100 x) \<Longrightarrow> tc (c5_v99 x)"
  and c5_v100_r: "tc (c5_v101 x) \<Longrightarrow> tc (c5_v100 x)"
  and c5_v101_r: "tc (c5_v102 x) \<Longrightarrow> tc (c5_v101 x)"
  and c5_v102_r: "tc (c5_v103 x) \<Longrightarrow> tc (c5_v102 x)"
  and c5_v103_r: "tc (c5_v104 x) \<Longrightarrow> tc (c5_v103 x)"
  and c5_v104_r: "tc (c5_v105 x) \<Longrightarrow> tc (c5_v104 x)"
  and c5_v105_r: "tc (c5_v106 x) \<Longrightarrow> tc (c5_v105 x)"
  and c5_v106_r: "tc (c5_v107 x) \<Longrightarrow> tc (c5_v106 x)"
  and c5_v107_r: "tc (c5_v108 x) \<Longrightarrow> tc (c5_v107 x)"
  and c5_v108_r: "tc (c5_v109 x) \<Longrightarrow> tc (c5_v108 x)"
  and c5_v109_r: "tc (c5_v110 x) \<Longrightarrow> tc (c5_v109 x)"
  and c5_v110_r: "tc (c5_v111 x) \<Longrightarrow> tc (c5_v110 x)"
  and c5_v111_r: "tc (c5_v112 x) \<Longrightarrow> tc (c5_v111 x)"
  and c5_v112_r: "tc (c5_v113 x) \<Longrightarrow> tc (c5_v112 x)"
  and c5_v113_r: "tc (c5_v114 x) \<Longrightarrow> tc (c5_v113 x)"
  and c5_v114_r: "tc (c5_v115 x) \<Longrightarrow> tc (c5_v114 x)"
  and c5_v115_r: "tc (c5_v116 x) \<Longrightarrow> tc (c5_v115 x)"
  and c5_v116_r: "tc (c5_v117 x) \<Longrightarrow> tc (c5_v116 x)"
  and c5_v117_r: "tc (c5_v118 x) \<Longrightarrow> tc (c5_v117 x)"
  and c5_v118_r: "tc (c5_v119 x) \<Longrightarrow> tc (c5_v118 x)"
  and c5_v119_r: "tc (c5_v120 x) \<Longrightarrow> tc (c5_v119 x)"
  and c5_v120_r: "tc (c5_v121 x) \<Longrightarrow> tc (c5_v120 x)"
  and c5_v121_r: "tc (c5_v122 x) \<Longrightarrow> tc (c5_v121 x)"
  and c5_v122_r: "tc (c5_v123 x) \<Longrightarrow> tc (c5_v122 x)"
  and c5_v123_r: "tc (c5_v124 x) \<Longrightarrow> tc (c5_v123 x)"
  and c5_v124_r: "tc (c5_v125 x) \<Longrightarrow> tc (c5_v124 x)"
  and c5_v125_r: "tc (c5_v126 x) \<Longrightarrow> tc (c5_v125 x)"
  and c5_v126_r: "tc (c5_v127 x) \<Longrightarrow> tc (c5_v126 x)"
  and c5_v127_r: "tc (c5_v128 x) \<Longrightarrow> tc (c5_v127 x)"
  and c5_v128_r: "tc (c5_v129 x) \<Longrightarrow> tc (c5_v128 x)"
  and c5_v129_r: "tc (c5_v130 x) \<Longrightarrow> tc (c5_v129 x)"
  and c5_v130_r: "tc (c5_v131 x) \<Longrightarrow> tc (c5_v130 x)"
  and c5_v131_r: "tc (c5_v132 x) \<Longrightarrow> tc (c5_v131 x)"
  and c5_v132_r: "tc (c5_v133 x) \<Longrightarrow> tc (c5_v132 x)"
  and c5_v133_r: "tc (c5_v134 x) \<Longrightarrow> tc (c5_v133 x)"
  and c5_v134_r: "tc (c5_v135 x) \<Longrightarrow> tc (c5_v134 x)"
  and c5_v135_r: "tc (c5_v136 x) \<Longrightarrow> tc (c5_v135 x)"
  and c5_v136_r: "tc (c5_v137 x) \<Longrightarrow> tc (c5_v136 x)"
  and c5_v137_r: "tc (c5_v138 x) \<Longrightarrow> tc (c5_v137 x)"
  and c5_v138_r: "tc (c5_v139 x) \<Longrightarrow> tc (c5_v138 x)"
  and c5_v139_r: "tc (c5_v140 x) \<Longrightarrow> tc (c5_v139 x)"
  and c5_v140_r: "tc (c5_v141 x) \<Longrightarrow> tc (c5_v140 x)"
  and c5_v141_r: "tc (c5_v142 x) \<Longrightarrow> tc (c5_v141 x)"
  and c5_v142_r: "tc (c5_v143 x) \<Longrightarrow> tc (c5_v142 x)"
  and c5_v143_r: "tc (c5_v144 x) \<Longrightarrow> tc (c5_v143 x)"
  and c5_v144_r: "tc (c5_v145 x) \<Longrightarrow> tc (c5_v144 x)"
  and c5_v145_r: "tc (c5_v146 x) \<Longrightarrow> tc (c5_v145 x)"
  and c5_v146_r: "tc (c5_v147 x) \<Longrightarrow> tc (c5_v146 x)"
  and c5_v147_r: "tc (c5_v148 x) \<Longrightarrow> tc (c5_v147 x)"
  and c5_v148_r: "tc (c5_v149 x) \<Longrightarrow> tc (c5_v148 x)"
  and c5_v149_r: "tc (c5_v150 x) \<Longrightarrow> tc (c5_v149 x)"
  and c5_v150_r: "tc (c5_v151 x) \<Longrightarrow> tc (c5_v150 x)"
  and c5_v151_r: "tc (c5_v152 x) \<Longrightarrow> tc (c5_v151 x)"
  and c5_v152_r: "tc (c5_v153 x) \<Longrightarrow> tc (c5_v152 x)"
  and c5_v153_r: "tc (c5_v154 x) \<Longrightarrow> tc (c5_v153 x)"
  and c5_v154_r: "tc (c5_v155 x) \<Longrightarrow> tc (c5_v154 x)"
  and c5_v155_r: "tc (c5_v156 x) \<Longrightarrow> tc (c5_v155 x)"
  and c5_v156_r: "tc (c5_v157 x) \<Longrightarrow> tc (c5_v156 x)"
  and c5_v157_r: "tc (c5_v158 x) \<Longrightarrow> tc (c5_v157 x)"
  and c5_v158_r: "tc (c5_v159 x) \<Longrightarrow> tc (c5_v158 x)"
  and c5_v159_r: "tc (c5_v160 x) \<Longrightarrow> tc (c5_v159 x)"
  and c5_v160_r: "tc (c5_v161 x) \<Longrightarrow> tc (c5_v160 x)"
  and c5_v161_r: "tc (c5_v162 x) \<Longrightarrow> tc (c5_v161 x)"
  and c5_v162_r: "tc (c5_v163 x) \<Longrightarrow> tc (c5_v162 x)"
  and c5_v163_r: "tc (c5_v164 x) \<Longrightarrow> tc (c5_v163 x)"
  and c5_v164_r: "tc (c5_v165 x) \<Longrightarrow> tc (c5_v164 x)"
  and c5_v165_r: "tc (c5_v166 x) \<Longrightarrow> tc (c5_v165 x)"
  and c5_v166_r: "tc (c5_v167 x) \<Longrightarrow> tc (c5_v166 x)"
  and c5_v167_r: "tc (c5_v168 x) \<Longrightarrow> tc (c5_v167 x)"
  and c5_v168_r: "tc (c5_v169 x) \<Longrightarrow> tc (c5_v168 x)"
  and c5_v169_r: "tc (c5_v170 x) \<Longrightarrow> tc (c5_v169 x)"
  and c5_v170_r: "tc (c5_v171 x) \<Longrightarrow> tc (c5_v170 x)"
  and c5_v171_r: "tc (c5_v172 x) \<Longrightarrow> tc (c5_v171 x)"
  and c5_v172_r: "tc (c5_v173 x) \<Longrightarrow> tc (c5_v172 x)"
  and c5_v173_r: "tc (c5_v174 x) \<Longrightarrow> tc (c5_v173 x)"
  and c5_v174_r: "tc (c5_v175 x) \<Longrightarrow> tc (c5_v174 x)"
  and c5_v175_r: "tc (c5_v176 x) \<Longrightarrow> tc (c5_v175 x)"
  and c5_v176_r: "tc (c5_v177 x) \<Longrightarrow> tc (c5_v176 x)"
  and c5_v177_r: "tc (c5_v178 x) \<Longrightarrow> tc (c5_v177 x)"
  and c5_v178_r: "tc (c5_v179 x) \<Longrightarrow> tc (c5_v178 x)"
  and c5_v179_r: "tc (c5_v180 x) \<Longrightarrow> tc (c5_v179 x)"
  and c5_v180_r: "tc (c5_v181 x) \<Longrightarrow> tc (c5_v180 x)"
  and c5_v181_r: "tc (c5_v182 x) \<Longrightarrow> tc (c5_v181 x)"
  and c5_v182_r: "tc (c5_v183 x) \<Longrightarrow> tc (c5_v182 x)"
  and c5_v183_r: "tc (c5_v184 x) \<Longrightarrow> tc (c5_v183 x)"
  and c5_v184_r: "tc (c5_v185 x) \<Longrightarrow> tc (c5_v184 x)"
  and c5_v185_r: "tc (c5_v186 x) \<Longrightarrow> tc (c5_v185 x)"
  and c5_v186_r: "tc (c5_v187 x) \<Longrightarrow> tc (c5_v186 x)"
  and c5_v187_r: "tc (c5_v188 x) \<Longrightarrow> tc (c5_v187 x)"
  and c5_v188_r: "tc (c5_v189 x) \<Longrightarrow> tc (c5_v188 x)"
  and c5_v189_r: "tc (c5_v190 x) \<Longrightarrow> tc (c5_v189 x)"
  and c5_v190_r: "tc (c5_v191 x) \<Longrightarrow> tc (c5_v190 x)"
  and c5_v191_r: "tc (c5_v192 x) \<Longrightarrow> tc (c5_v191 x)"
  and c5_v192_r: "tc (c5_v193 x) \<Longrightarrow> tc (c5_v192 x)"
  and c5_v193_r: "tc (c5_v194 x) \<Longrightarrow> tc (c5_v193 x)"
  and c5_v194_r: "tc (c5_v195 x) \<Longrightarrow> tc (c5_v194 x)"
  and c5_v195_r: "tc (c5_v196 x) \<Longrightarrow> tc (c5_v195 x)"
  and c5_v196_r: "tc (c5_v197 x) \<Longrightarrow> tc (c5_v196 x)"
  and c5_v197_r: "tc (c5_v198 x) \<Longrightarrow> tc (c5_v197 x)"
  and c5_v198_r: "tc (c5_v199 x) \<Longrightarrow> tc (c5_v198 x)"
  and c5_w_r: "tc (c5_w1 x) \<Longrightarrow> tc (c5_w x)"
  and c5_w1_r: "tc (c5_w2 x) \<Longrightarrow> tc (c5_w1 x)"
  and c5_w2_r: "tc (c5_w3 x) \<Longrightarrow> tc (c5_w2 x)"
  and c5_w3_r: "tc (c5_w4 x) \<Longrightarrow> tc (c5_w3 x)"
  and c5_k_r: "tc (c5_k1 x) \<Longrightarrow> tc (c5_k x)"
  and c5_k1_r: "tc (c5_k2 x) \<Longrightarrow> tc (c5_k1 x)"
  and c5_k2_r: "tc (c5_k3 x) \<Longrightarrow> tc (c5_k2 x)"
  and c5_k3_r: "tc (c5_k4 x) \<Longrightarrow> tc (c5_k3 x)"
  and c5_k4_r: "tc (c5_k5 x) \<Longrightarrow> tc (c5_k4 x)"
  and c5_k5_r: "tc (c5_k6 x) \<Longrightarrow> tc (c5_k5 x)"
  and c5_k6_r: "tc (c5_k7 x) \<Longrightarrow> tc (c5_k6 x)"
  and c5_k7_r: "tc (c5_k8 x) \<Longrightarrow> tc (c5_k7 x)"
  and c5_k8_r: "tc (c5_k9 x) \<Longrightarrow> tc (c5_k8 x)"

declare c5_tK [concept_intro!]

declare c5_tJ [concept_intro!]

declare c5_o2 [concept_intro!]

declare c5_o1 [concept_intro!]

declare c5_z0 [concept_intro!]

declare c5_b1 [concept_intro!]

declare c5_b2 [concept_intro!]

declare c5_pR [concept_intro!]

declare c5_rI [concept_intro!]

declare c5_v_r [concept_intro!]

declare c5_v1_r [concept_intro!]

declare c5_v2_r [concept_intro!]

declare c5_v3_r [concept_intro!]

declare c5_v4_r [concept_intro!]

declare c5_v5_r [concept_intro!]

declare c5_v6_r [concept_intro!]

declare c5_v7_r [concept_intro!]

declare c5_v8_r [concept_intro!]

declare c5_v9_r [concept_intro!]

declare c5_v10_r [concept_intro!]

declare c5_v11_r [concept_intro!]

declare c5_v12_r [concept_intro!]

declare c5_v13_r [concept_intro!]

declare c5_v14_r [concept_intro!]

declare c5_v15_r [concept_intro!]

declare c5_v16_r [concept_intro!]

declare c5_v17_r [concept_intro!]

declare c5_v18_r [concept_intro!]

declare c5_v19_r [concept_intro!]

declare c5_v20_r [concept_intro!]

declare c5_v21_r [concept_intro!]

declare c5_v22_r [concept_intro!]

declare c5_v23_r [concept_intro!]

declare c5_v24_r [concept_intro!]

declare c5_v25_r [concept_intro!]

declare c5_v26_r [concept_intro!]

declare c5_v27_r [concept_intro!]

declare c5_v28_r [concept_intro!]

declare c5_v29_r [concept_intro!]

declare c5_v30_r [concept_intro!]

declare c5_v31_r [concept_intro!]

declare c5_v32_r [concept_intro!]

declare c5_v33_r [concept_intro!]

declare c5_v34_r [concept_intro!]

declare c5_v35_r [concept_intro!]

declare c5_v36_r [concept_intro!]

declare c5_v37_r [concept_intro!]

declare c5_v38_r [concept_intro!]

declare c5_v39_r [concept_intro!]

declare c5_v40_r [concept_intro!]

declare c5_v41_r [concept_intro!]

declare c5_v42_r [concept_intro!]

declare c5_v43_r [concept_intro!]

declare c5_v44_r [concept_intro!]

declare c5_v45_r [concept_intro!]

declare c5_v46_r [concept_intro!]

declare c5_v47_r [concept_intro!]

declare c5_v48_r [concept_intro!]

declare c5_v49_r [concept_intro!]

declare c5_v50_r [concept_intro!]

declare c5_v51_r [concept_intro!]

declare c5_v52_r [concept_intro!]

declare c5_v53_r [concept_intro!]

declare c5_v54_r [concept_intro!]

declare c5_v55_r [concept_intro!]

declare c5_v56_r [concept_intro!]

declare c5_v57_r [concept_intro!]

declare c5_v58_r [concept_intro!]

declare c5_v59_r [concept_intro!]

declare c5_v60_r [concept_intro!]

declare c5_v61_r [concept_intro!]

declare c5_v62_r [concept_intro!]

declare c5_v63_r [concept_intro!]

declare c5_v64_r [concept_intro!]

declare c5_v65_r [concept_intro!]

declare c5_v66_r [concept_intro!]

declare c5_v67_r [concept_intro!]

declare c5_v68_r [concept_intro!]

declare c5_v69_r [concept_intro!]

declare c5_v70_r [concept_intro!]

declare c5_v71_r [concept_intro!]

declare c5_v72_r [concept_intro!]

declare c5_v73_r [concept_intro!]

declare c5_v74_r [concept_intro!]

declare c5_v75_r [concept_intro!]

declare c5_v76_r [concept_intro!]

declare c5_v77_r [concept_intro!]

declare c5_v78_r [concept_intro!]

declare c5_v79_r [concept_intro!]

declare c5_v80_r [concept_intro!]

declare c5_v81_r [concept_intro!]

declare c5_v82_r [concept_intro!]

declare c5_v83_r [concept_intro!]

declare c5_v84_r [concept_intro!]

declare c5_v85_r [concept_intro!]

declare c5_v86_r [concept_intro!]

declare c5_v87_r [concept_intro!]

declare c5_v88_r [concept_intro!]

declare c5_v89_r [concept_intro!]

declare c5_v90_r [concept_intro!]

declare c5_v91_r [concept_intro!]

declare c5_v92_r [concept_intro!]

declare c5_v93_r [concept_intro!]

declare c5_v94_r [concept_intro!]

declare c5_v95_r [concept_intro!]

declare c5_v96_r [concept_intro!]

declare c5_v97_r [concept_intro!]

declare c5_v98_r [concept_intro!]

declare c5_v99_r [concept_intro!]

declare c5_v100_r [concept_intro!]

declare c5_v101_r [concept_intro!]

declare c5_v102_r [concept_intro!]

declare c5_v103_r [concept_intro!]

declare c5_v104_r [concept_intro!]

declare c5_v105_r [concept_intro!]

declare c5_v106_r [concept_intro!]

declare c5_v107_r [concept_intro!]

declare c5_v108_r [concept_intro!]

declare c5_v109_r [concept_intro!]

declare c5_v110_r [concept_intro!]

declare c5_v111_r [concept_intro!]

declare c5_v112_r [concept_intro!]

declare c5_v113_r [concept_intro!]

declare c5_v114_r [concept_intro!]

declare c5_v115_r [concept_intro!]

declare c5_v116_r [concept_intro!]

declare c5_v117_r [concept_intro!]

declare c5_v118_r [concept_intro!]

declare c5_v119_r [concept_intro!]

declare c5_v120_r [concept_intro!]

declare c5_v121_r [concept_intro!]

declare c5_v122_r [concept_intro!]

declare c5_v123_r [concept_intro!]

declare c5_v124_r [concept_intro!]

declare c5_v125_r [concept_intro!]

declare c5_v126_r [concept_intro!]

declare c5_v127_r [concept_intro!]

declare c5_v128_r [concept_intro!]

declare c5_v129_r [concept_intro!]

declare c5_v130_r [concept_intro!]

declare c5_v131_r [concept_intro!]

declare c5_v132_r [concept_intro!]

declare c5_v133_r [concept_intro!]

declare c5_v134_r [concept_intro!]

declare c5_v135_r [concept_intro!]

declare c5_v136_r [concept_intro!]

declare c5_v137_r [concept_intro!]

declare c5_v138_r [concept_intro!]

declare c5_v139_r [concept_intro!]

declare c5_v140_r [concept_intro!]

declare c5_v141_r [concept_intro!]

declare c5_v142_r [concept_intro!]

declare c5_v143_r [concept_intro!]

declare c5_v144_r [concept_intro!]

declare c5_v145_r [concept_intro!]

declare c5_v146_r [concept_intro!]

declare c5_v147_r [concept_intro!]

declare c5_v148_r [concept_intro!]

declare c5_v149_r [concept_intro!]

declare c5_v150_r [concept_intro!]

declare c5_v151_r [concept_intro!]

declare c5_v152_r [concept_intro!]

declare c5_v153_r [concept_intro!]

declare c5_v154_r [concept_intro!]

declare c5_v155_r [concept_intro!]

declare c5_v156_r [concept_intro!]

declare c5_v157_r [concept_intro!]

declare c5_v158_r [concept_intro!]

declare c5_v159_r [concept_intro!]

declare c5_v160_r [concept_intro!]

declare c5_v161_r [concept_intro!]

declare c5_v162_r [concept_intro!]

declare c5_v163_r [concept_intro!]

declare c5_v164_r [concept_intro!]

declare c5_v165_r [concept_intro!]

declare c5_v166_r [concept_intro!]

declare c5_v167_r [concept_intro!]

declare c5_v168_r [concept_intro!]

declare c5_v169_r [concept_intro!]

declare c5_v170_r [concept_intro!]

declare c5_v171_r [concept_intro!]

declare c5_v172_r [concept_intro!]

declare c5_v173_r [concept_intro!]

declare c5_v174_r [concept_intro!]

declare c5_v175_r [concept_intro!]

declare c5_v176_r [concept_intro!]

declare c5_v177_r [concept_intro!]

declare c5_v178_r [concept_intro!]

declare c5_v179_r [concept_intro!]

declare c5_v180_r [concept_intro!]

declare c5_v181_r [concept_intro!]

declare c5_v182_r [concept_intro!]

declare c5_v183_r [concept_intro!]

declare c5_v184_r [concept_intro!]

declare c5_v185_r [concept_intro!]

declare c5_v186_r [concept_intro!]

declare c5_v187_r [concept_intro!]

declare c5_v188_r [concept_intro!]

declare c5_v189_r [concept_intro!]

declare c5_v190_r [concept_intro!]

declare c5_v191_r [concept_intro!]

declare c5_v192_r [concept_intro!]

declare c5_v193_r [concept_intro!]

declare c5_v194_r [concept_intro!]

declare c5_v195_r [concept_intro!]

declare c5_v196_r [concept_intro!]

declare c5_v197_r [concept_intro!]

declare c5_v198_r [concept_intro!]

declare c5_w_r [concept_intro!]

declare c5_w1_r [concept_intro!]

declare c5_w2_r [concept_intro!]

declare c5_w3_r [concept_intro!]

declare c5_k_r [concept_intro!]

declare c5_k1_r [concept_intro!]

declare c5_k2_r [concept_intro!]

declare c5_k3_r [concept_intro!]

declare c5_k4_r [concept_intro!]

declare c5_k5_r [concept_intro!]

declare c5_k6_r [concept_intro!]

declare c5_k7_r [concept_intro!]

declare c5_k8_r [concept_intro!]

axiomatization c2_T :: "'a tc \<Rightarrow> 'a tc"
  and c2_q :: "'a tc \<Rightarrow> 'a tc"
  and c2_d :: "'a tc \<Rightarrow> 'a tc"
  and c2_y :: "'a tc \<Rightarrow> 'a tc"
  and c2_s :: "'a tc \<Rightarrow> 'a tc"
  and c2_d1 :: "'a tc \<Rightarrow> 'a tc"
  and c2_d2 :: "'a tc \<Rightarrow> 'a tc"
  and c2_y1 :: "'a tc \<Rightarrow> 'a tc"
  and c2_y2 :: "'a tc \<Rightarrow> 'a tc"
  and c2_y3 :: "'a tc \<Rightarrow> 'a tc"
  and c2_C :: "'a tc \<Rightarrow> bool"

axiomatization where
  c2_tX: "tc (c2_q x) \<Longrightarrow> tc (c2_d x) \<Longrightarrow> tc (c2_T x)"
  and c2_tY: "tc (c2_y x) \<Longrightarrow> tc (c2_d x) \<Longrightarrow> tc (c2_T x)"
  and c2_tZ: "tc (c2_s x) \<Longrightarrow> tc (c2_T x)"
  and c2_sR: "tc (c2_q x) \<Longrightarrow> tc (c2_s x)"
  and c2_qR: "c2_C x \<Longrightarrow> tc (c2_q x)"
  and c2_d_r: "tc (c2_d1 x) \<Longrightarrow> tc (c2_d x)"
  and c2_d1_r: "tc (c2_d2 x) \<Longrightarrow> tc (c2_d1 x)"
  and c2_y_r: "tc (c2_y1 x) \<Longrightarrow> tc (c2_y x)"
  and c2_y1_r: "tc (c2_y2 x) \<Longrightarrow> tc (c2_y1 x)"
  and c2_y2_r: "tc (c2_y3 x) \<Longrightarrow> tc (c2_y2 x)"

declare c2_tX [concept_intro!]

declare c2_tY [concept_intro!]

declare c2_tZ [concept_intro!]

declare c2_sR [concept_intro!]

declare c2_qR [concept_intro!]

declare c2_d_r [concept_intro!]

declare c2_d1_r [concept_intro!]

declare c2_y_r [concept_intro!]

declare c2_y1_r [concept_intro!]

declare c2_y2_r [concept_intro!]

axiomatization c6_T :: "'a tc \<Rightarrow> 'a tc"
  and c6_q :: "'a tc \<Rightarrow> 'a tc"
  and c6_d :: "'a tc \<Rightarrow> 'a tc"
  and c6_y :: "'a tc \<Rightarrow> 'a tc"
  and c6_s :: "'a tc \<Rightarrow> 'a tc"
  and c6_m :: "'a tc \<Rightarrow> 'a tc"
  and c6_d1 :: "'a tc \<Rightarrow> 'a tc"
  and c6_d2 :: "'a tc \<Rightarrow> 'a tc"
  and c6_d3 :: "'a tc \<Rightarrow> 'a tc"
  and c6_y1 :: "'a tc \<Rightarrow> 'a tc"
  and c6_y2 :: "'a tc \<Rightarrow> 'a tc"
  and c6_C :: "'a tc \<Rightarrow> bool"

axiomatization where
  c6_tX: "tc (c6_q x) \<Longrightarrow> tc (c6_m x) \<Longrightarrow> tc (c6_T x)"
  and c6_tY: "tc (c6_y x) \<Longrightarrow> tc (c6_d x) \<Longrightarrow> tc (c6_T x)"
  and c6_tZ: "tc (c6_s x) \<Longrightarrow> tc (c6_T x)"
  and c6_sR: "tc (c6_q x) \<Longrightarrow> tc (c6_s x)"
  and c6_qR: "c6_C x \<Longrightarrow> tc (c6_q x)"
  and c6_mR: "tc (c6_d x) \<Longrightarrow> tc (c6_m x)"
  and c6_d_r: "tc (c6_d1 x) \<Longrightarrow> tc (c6_d x)"
  and c6_d1_r: "tc (c6_d2 x) \<Longrightarrow> tc (c6_d1 x)"
  and c6_d2_r: "tc (c6_d3 x) \<Longrightarrow> tc (c6_d2 x)"
  and c6_y_r: "tc (c6_y1 x) \<Longrightarrow> tc (c6_y x)"
  and c6_y1_r: "tc (c6_y2 x) \<Longrightarrow> tc (c6_y1 x)"

declare c6_tX [concept_intro!]

declare c6_tY [concept_intro!]

declare c6_tZ [concept_intro!]

declare c6_sR [concept_intro!]

declare c6_qR [concept_intro!]

declare c6_mR [concept_intro!]

declare c6_d_r [concept_intro!]

declare c6_d1_r [concept_intro!]

declare c6_d2_r [concept_intro!]

declare c6_y_r [concept_intro!]

declare c6_y1_r [concept_intro!]

axiomatization c3_a :: "'a tc \<Rightarrow> 'a tc"
  and c3_b :: "'a tc \<Rightarrow> 'a tc"
  and c3_c :: "'a tc \<Rightarrow> 'a tc"
  and c3_d :: "'a tc \<Rightarrow> 'a tc"
  and c3_e :: "'a tc \<Rightarrow> 'a tc"
  and c3_dd :: "'a tc \<Rightarrow> 'a tc"
  and c3_ee :: "'a tc \<Rightarrow> 'a tc"
  and c3_cc :: "'a tc \<Rightarrow> 'a tc"
  and c3_D :: "'a tc \<Rightarrow> 'a tc"
  and c3_w :: "'a tc \<Rightarrow> 'a tc"
  and c3_D1 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D2 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D3 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D4 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D5 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D6 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D7 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D8 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D9 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D10 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D11 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D12 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D13 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D14 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D15 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D16 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D17 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D18 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D19 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D20 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D21 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D22 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D23 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D24 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D25 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D26 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D27 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D28 :: "'a tc \<Rightarrow> 'a tc"
  and c3_D29 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w1 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w2 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w3 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w4 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w5 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w6 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w7 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w8 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w9 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w10 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w11 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w12 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w13 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w14 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w15 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w16 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w17 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w18 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w19 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w20 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w21 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w22 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w23 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w24 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w25 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w26 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w27 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w28 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w29 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w30 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w31 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w32 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w33 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w34 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w35 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w36 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w37 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w38 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w39 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w40 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w41 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w42 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w43 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w44 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w45 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w46 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w47 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w48 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w49 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w50 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w51 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w52 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w53 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w54 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w55 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w56 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w57 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w58 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w59 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w60 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w61 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w62 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w63 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w64 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w65 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w66 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w67 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w68 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w69 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w70 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w71 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w72 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w73 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w74 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w75 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w76 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w77 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w78 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w79 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w80 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w81 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w82 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w83 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w84 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w85 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w86 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w87 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w88 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w89 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w90 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w91 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w92 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w93 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w94 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w95 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w96 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w97 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w98 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w99 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w100 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w101 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w102 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w103 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w104 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w105 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w106 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w107 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w108 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w109 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w110 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w111 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w112 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w113 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w114 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w115 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w116 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w117 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w118 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w119 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w120 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w121 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w122 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w123 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w124 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w125 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w126 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w127 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w128 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w129 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w130 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w131 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w132 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w133 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w134 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w135 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w136 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w137 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w138 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w139 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w140 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w141 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w142 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w143 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w144 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w145 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w146 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w147 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w148 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w149 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w150 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w151 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w152 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w153 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w154 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w155 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w156 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w157 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w158 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w159 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w160 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w161 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w162 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w163 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w164 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w165 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w166 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w167 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w168 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w169 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w170 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w171 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w172 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w173 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w174 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w175 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w176 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w177 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w178 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w179 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w180 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w181 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w182 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w183 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w184 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w185 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w186 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w187 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w188 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w189 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w190 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w191 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w192 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w193 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w194 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w195 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w196 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w197 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w198 :: "'a tc \<Rightarrow> 'a tc"
  and c3_w199 :: "'a tc \<Rightarrow> 'a tc"
  and c3_L1 :: "'a tc \<Rightarrow> bool"
  and c3_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  c3_crI: "tc (c3_b x) \<Longrightarrow> tc (c3_c x) \<Longrightarrow> tc (c3_a x)"
  and c3_ringI: "tc (c3_d x) \<Longrightarrow> tc (c3_e x) \<Longrightarrow> c3_L1 x \<Longrightarrow> c3_L2 x \<Longrightarrow> tc (c3_b x)"
  and c3_d_r: "tc (c3_dd x) \<Longrightarrow> tc (c3_d x)"
  and c3_e_r: "tc (c3_ee x) \<Longrightarrow> tc (c3_e x)"
  and c3_c_0: "tc (c3_D x) \<Longrightarrow> tc (c3_c x)"
  and c3_crI2: "tc (c3_b x) \<Longrightarrow> tc (c3_w x) \<Longrightarrow> tc (c3_a x)"
  and c3_D_r: "tc (c3_D1 x) \<Longrightarrow> tc (c3_D x)"
  and c3_D1_r: "tc (c3_D2 x) \<Longrightarrow> tc (c3_D1 x)"
  and c3_D2_r: "tc (c3_D3 x) \<Longrightarrow> tc (c3_D2 x)"
  and c3_D3_r: "tc (c3_D4 x) \<Longrightarrow> tc (c3_D3 x)"
  and c3_D4_r: "tc (c3_D5 x) \<Longrightarrow> tc (c3_D4 x)"
  and c3_D5_r: "tc (c3_D6 x) \<Longrightarrow> tc (c3_D5 x)"
  and c3_D6_r: "tc (c3_D7 x) \<Longrightarrow> tc (c3_D6 x)"
  and c3_D7_r: "tc (c3_D8 x) \<Longrightarrow> tc (c3_D7 x)"
  and c3_D8_r: "tc (c3_D9 x) \<Longrightarrow> tc (c3_D8 x)"
  and c3_D9_r: "tc (c3_D10 x) \<Longrightarrow> tc (c3_D9 x)"
  and c3_D10_r: "tc (c3_D11 x) \<Longrightarrow> tc (c3_D10 x)"
  and c3_D11_r: "tc (c3_D12 x) \<Longrightarrow> tc (c3_D11 x)"
  and c3_D12_r: "tc (c3_D13 x) \<Longrightarrow> tc (c3_D12 x)"
  and c3_D13_r: "tc (c3_D14 x) \<Longrightarrow> tc (c3_D13 x)"
  and c3_D14_r: "tc (c3_D15 x) \<Longrightarrow> tc (c3_D14 x)"
  and c3_D15_r: "tc (c3_D16 x) \<Longrightarrow> tc (c3_D15 x)"
  and c3_D16_r: "tc (c3_D17 x) \<Longrightarrow> tc (c3_D16 x)"
  and c3_D17_r: "tc (c3_D18 x) \<Longrightarrow> tc (c3_D17 x)"
  and c3_D18_r: "tc (c3_D19 x) \<Longrightarrow> tc (c3_D18 x)"
  and c3_D19_r: "tc (c3_D20 x) \<Longrightarrow> tc (c3_D19 x)"
  and c3_D20_r: "tc (c3_D21 x) \<Longrightarrow> tc (c3_D20 x)"
  and c3_D21_r: "tc (c3_D22 x) \<Longrightarrow> tc (c3_D21 x)"
  and c3_D22_r: "tc (c3_D23 x) \<Longrightarrow> tc (c3_D22 x)"
  and c3_D23_r: "tc (c3_D24 x) \<Longrightarrow> tc (c3_D23 x)"
  and c3_D24_r: "tc (c3_D25 x) \<Longrightarrow> tc (c3_D24 x)"
  and c3_D25_r: "tc (c3_D26 x) \<Longrightarrow> tc (c3_D25 x)"
  and c3_D26_r: "tc (c3_D27 x) \<Longrightarrow> tc (c3_D26 x)"
  and c3_D27_r: "tc (c3_D28 x) \<Longrightarrow> tc (c3_D27 x)"
  and c3_D28_r: "tc (c3_D29 x) \<Longrightarrow> tc (c3_D28 x)"
  and c3_w_r: "tc (c3_w1 x) \<Longrightarrow> tc (c3_w x)"
  and c3_w1_r: "tc (c3_w2 x) \<Longrightarrow> tc (c3_w1 x)"
  and c3_w2_r: "tc (c3_w3 x) \<Longrightarrow> tc (c3_w2 x)"
  and c3_w3_r: "tc (c3_w4 x) \<Longrightarrow> tc (c3_w3 x)"
  and c3_w4_r: "tc (c3_w5 x) \<Longrightarrow> tc (c3_w4 x)"
  and c3_w5_r: "tc (c3_w6 x) \<Longrightarrow> tc (c3_w5 x)"
  and c3_w6_r: "tc (c3_w7 x) \<Longrightarrow> tc (c3_w6 x)"
  and c3_w7_r: "tc (c3_w8 x) \<Longrightarrow> tc (c3_w7 x)"
  and c3_w8_r: "tc (c3_w9 x) \<Longrightarrow> tc (c3_w8 x)"
  and c3_w9_r: "tc (c3_w10 x) \<Longrightarrow> tc (c3_w9 x)"
  and c3_w10_r: "tc (c3_w11 x) \<Longrightarrow> tc (c3_w10 x)"
  and c3_w11_r: "tc (c3_w12 x) \<Longrightarrow> tc (c3_w11 x)"
  and c3_w12_r: "tc (c3_w13 x) \<Longrightarrow> tc (c3_w12 x)"
  and c3_w13_r: "tc (c3_w14 x) \<Longrightarrow> tc (c3_w13 x)"
  and c3_w14_r: "tc (c3_w15 x) \<Longrightarrow> tc (c3_w14 x)"
  and c3_w15_r: "tc (c3_w16 x) \<Longrightarrow> tc (c3_w15 x)"
  and c3_w16_r: "tc (c3_w17 x) \<Longrightarrow> tc (c3_w16 x)"
  and c3_w17_r: "tc (c3_w18 x) \<Longrightarrow> tc (c3_w17 x)"
  and c3_w18_r: "tc (c3_w19 x) \<Longrightarrow> tc (c3_w18 x)"
  and c3_w19_r: "tc (c3_w20 x) \<Longrightarrow> tc (c3_w19 x)"
  and c3_w20_r: "tc (c3_w21 x) \<Longrightarrow> tc (c3_w20 x)"
  and c3_w21_r: "tc (c3_w22 x) \<Longrightarrow> tc (c3_w21 x)"
  and c3_w22_r: "tc (c3_w23 x) \<Longrightarrow> tc (c3_w22 x)"
  and c3_w23_r: "tc (c3_w24 x) \<Longrightarrow> tc (c3_w23 x)"
  and c3_w24_r: "tc (c3_w25 x) \<Longrightarrow> tc (c3_w24 x)"
  and c3_w25_r: "tc (c3_w26 x) \<Longrightarrow> tc (c3_w25 x)"
  and c3_w26_r: "tc (c3_w27 x) \<Longrightarrow> tc (c3_w26 x)"
  and c3_w27_r: "tc (c3_w28 x) \<Longrightarrow> tc (c3_w27 x)"
  and c3_w28_r: "tc (c3_w29 x) \<Longrightarrow> tc (c3_w28 x)"
  and c3_w29_r: "tc (c3_w30 x) \<Longrightarrow> tc (c3_w29 x)"
  and c3_w30_r: "tc (c3_w31 x) \<Longrightarrow> tc (c3_w30 x)"
  and c3_w31_r: "tc (c3_w32 x) \<Longrightarrow> tc (c3_w31 x)"
  and c3_w32_r: "tc (c3_w33 x) \<Longrightarrow> tc (c3_w32 x)"
  and c3_w33_r: "tc (c3_w34 x) \<Longrightarrow> tc (c3_w33 x)"
  and c3_w34_r: "tc (c3_w35 x) \<Longrightarrow> tc (c3_w34 x)"
  and c3_w35_r: "tc (c3_w36 x) \<Longrightarrow> tc (c3_w35 x)"
  and c3_w36_r: "tc (c3_w37 x) \<Longrightarrow> tc (c3_w36 x)"
  and c3_w37_r: "tc (c3_w38 x) \<Longrightarrow> tc (c3_w37 x)"
  and c3_w38_r: "tc (c3_w39 x) \<Longrightarrow> tc (c3_w38 x)"
  and c3_w39_r: "tc (c3_w40 x) \<Longrightarrow> tc (c3_w39 x)"
  and c3_w40_r: "tc (c3_w41 x) \<Longrightarrow> tc (c3_w40 x)"
  and c3_w41_r: "tc (c3_w42 x) \<Longrightarrow> tc (c3_w41 x)"
  and c3_w42_r: "tc (c3_w43 x) \<Longrightarrow> tc (c3_w42 x)"
  and c3_w43_r: "tc (c3_w44 x) \<Longrightarrow> tc (c3_w43 x)"
  and c3_w44_r: "tc (c3_w45 x) \<Longrightarrow> tc (c3_w44 x)"
  and c3_w45_r: "tc (c3_w46 x) \<Longrightarrow> tc (c3_w45 x)"
  and c3_w46_r: "tc (c3_w47 x) \<Longrightarrow> tc (c3_w46 x)"
  and c3_w47_r: "tc (c3_w48 x) \<Longrightarrow> tc (c3_w47 x)"
  and c3_w48_r: "tc (c3_w49 x) \<Longrightarrow> tc (c3_w48 x)"
  and c3_w49_r: "tc (c3_w50 x) \<Longrightarrow> tc (c3_w49 x)"
  and c3_w50_r: "tc (c3_w51 x) \<Longrightarrow> tc (c3_w50 x)"
  and c3_w51_r: "tc (c3_w52 x) \<Longrightarrow> tc (c3_w51 x)"
  and c3_w52_r: "tc (c3_w53 x) \<Longrightarrow> tc (c3_w52 x)"
  and c3_w53_r: "tc (c3_w54 x) \<Longrightarrow> tc (c3_w53 x)"
  and c3_w54_r: "tc (c3_w55 x) \<Longrightarrow> tc (c3_w54 x)"
  and c3_w55_r: "tc (c3_w56 x) \<Longrightarrow> tc (c3_w55 x)"
  and c3_w56_r: "tc (c3_w57 x) \<Longrightarrow> tc (c3_w56 x)"
  and c3_w57_r: "tc (c3_w58 x) \<Longrightarrow> tc (c3_w57 x)"
  and c3_w58_r: "tc (c3_w59 x) \<Longrightarrow> tc (c3_w58 x)"
  and c3_w59_r: "tc (c3_w60 x) \<Longrightarrow> tc (c3_w59 x)"
  and c3_w60_r: "tc (c3_w61 x) \<Longrightarrow> tc (c3_w60 x)"
  and c3_w61_r: "tc (c3_w62 x) \<Longrightarrow> tc (c3_w61 x)"
  and c3_w62_r: "tc (c3_w63 x) \<Longrightarrow> tc (c3_w62 x)"
  and c3_w63_r: "tc (c3_w64 x) \<Longrightarrow> tc (c3_w63 x)"
  and c3_w64_r: "tc (c3_w65 x) \<Longrightarrow> tc (c3_w64 x)"
  and c3_w65_r: "tc (c3_w66 x) \<Longrightarrow> tc (c3_w65 x)"
  and c3_w66_r: "tc (c3_w67 x) \<Longrightarrow> tc (c3_w66 x)"
  and c3_w67_r: "tc (c3_w68 x) \<Longrightarrow> tc (c3_w67 x)"
  and c3_w68_r: "tc (c3_w69 x) \<Longrightarrow> tc (c3_w68 x)"
  and c3_w69_r: "tc (c3_w70 x) \<Longrightarrow> tc (c3_w69 x)"
  and c3_w70_r: "tc (c3_w71 x) \<Longrightarrow> tc (c3_w70 x)"
  and c3_w71_r: "tc (c3_w72 x) \<Longrightarrow> tc (c3_w71 x)"
  and c3_w72_r: "tc (c3_w73 x) \<Longrightarrow> tc (c3_w72 x)"
  and c3_w73_r: "tc (c3_w74 x) \<Longrightarrow> tc (c3_w73 x)"
  and c3_w74_r: "tc (c3_w75 x) \<Longrightarrow> tc (c3_w74 x)"
  and c3_w75_r: "tc (c3_w76 x) \<Longrightarrow> tc (c3_w75 x)"
  and c3_w76_r: "tc (c3_w77 x) \<Longrightarrow> tc (c3_w76 x)"
  and c3_w77_r: "tc (c3_w78 x) \<Longrightarrow> tc (c3_w77 x)"
  and c3_w78_r: "tc (c3_w79 x) \<Longrightarrow> tc (c3_w78 x)"
  and c3_w79_r: "tc (c3_w80 x) \<Longrightarrow> tc (c3_w79 x)"
  and c3_w80_r: "tc (c3_w81 x) \<Longrightarrow> tc (c3_w80 x)"
  and c3_w81_r: "tc (c3_w82 x) \<Longrightarrow> tc (c3_w81 x)"
  and c3_w82_r: "tc (c3_w83 x) \<Longrightarrow> tc (c3_w82 x)"
  and c3_w83_r: "tc (c3_w84 x) \<Longrightarrow> tc (c3_w83 x)"
  and c3_w84_r: "tc (c3_w85 x) \<Longrightarrow> tc (c3_w84 x)"
  and c3_w85_r: "tc (c3_w86 x) \<Longrightarrow> tc (c3_w85 x)"
  and c3_w86_r: "tc (c3_w87 x) \<Longrightarrow> tc (c3_w86 x)"
  and c3_w87_r: "tc (c3_w88 x) \<Longrightarrow> tc (c3_w87 x)"
  and c3_w88_r: "tc (c3_w89 x) \<Longrightarrow> tc (c3_w88 x)"
  and c3_w89_r: "tc (c3_w90 x) \<Longrightarrow> tc (c3_w89 x)"
  and c3_w90_r: "tc (c3_w91 x) \<Longrightarrow> tc (c3_w90 x)"
  and c3_w91_r: "tc (c3_w92 x) \<Longrightarrow> tc (c3_w91 x)"
  and c3_w92_r: "tc (c3_w93 x) \<Longrightarrow> tc (c3_w92 x)"
  and c3_w93_r: "tc (c3_w94 x) \<Longrightarrow> tc (c3_w93 x)"
  and c3_w94_r: "tc (c3_w95 x) \<Longrightarrow> tc (c3_w94 x)"
  and c3_w95_r: "tc (c3_w96 x) \<Longrightarrow> tc (c3_w95 x)"
  and c3_w96_r: "tc (c3_w97 x) \<Longrightarrow> tc (c3_w96 x)"
  and c3_w97_r: "tc (c3_w98 x) \<Longrightarrow> tc (c3_w97 x)"
  and c3_w98_r: "tc (c3_w99 x) \<Longrightarrow> tc (c3_w98 x)"
  and c3_w99_r: "tc (c3_w100 x) \<Longrightarrow> tc (c3_w99 x)"
  and c3_w100_r: "tc (c3_w101 x) \<Longrightarrow> tc (c3_w100 x)"
  and c3_w101_r: "tc (c3_w102 x) \<Longrightarrow> tc (c3_w101 x)"
  and c3_w102_r: "tc (c3_w103 x) \<Longrightarrow> tc (c3_w102 x)"
  and c3_w103_r: "tc (c3_w104 x) \<Longrightarrow> tc (c3_w103 x)"
  and c3_w104_r: "tc (c3_w105 x) \<Longrightarrow> tc (c3_w104 x)"
  and c3_w105_r: "tc (c3_w106 x) \<Longrightarrow> tc (c3_w105 x)"
  and c3_w106_r: "tc (c3_w107 x) \<Longrightarrow> tc (c3_w106 x)"
  and c3_w107_r: "tc (c3_w108 x) \<Longrightarrow> tc (c3_w107 x)"
  and c3_w108_r: "tc (c3_w109 x) \<Longrightarrow> tc (c3_w108 x)"
  and c3_w109_r: "tc (c3_w110 x) \<Longrightarrow> tc (c3_w109 x)"
  and c3_w110_r: "tc (c3_w111 x) \<Longrightarrow> tc (c3_w110 x)"
  and c3_w111_r: "tc (c3_w112 x) \<Longrightarrow> tc (c3_w111 x)"
  and c3_w112_r: "tc (c3_w113 x) \<Longrightarrow> tc (c3_w112 x)"
  and c3_w113_r: "tc (c3_w114 x) \<Longrightarrow> tc (c3_w113 x)"
  and c3_w114_r: "tc (c3_w115 x) \<Longrightarrow> tc (c3_w114 x)"
  and c3_w115_r: "tc (c3_w116 x) \<Longrightarrow> tc (c3_w115 x)"
  and c3_w116_r: "tc (c3_w117 x) \<Longrightarrow> tc (c3_w116 x)"
  and c3_w117_r: "tc (c3_w118 x) \<Longrightarrow> tc (c3_w117 x)"
  and c3_w118_r: "tc (c3_w119 x) \<Longrightarrow> tc (c3_w118 x)"
  and c3_w119_r: "tc (c3_w120 x) \<Longrightarrow> tc (c3_w119 x)"
  and c3_w120_r: "tc (c3_w121 x) \<Longrightarrow> tc (c3_w120 x)"
  and c3_w121_r: "tc (c3_w122 x) \<Longrightarrow> tc (c3_w121 x)"
  and c3_w122_r: "tc (c3_w123 x) \<Longrightarrow> tc (c3_w122 x)"
  and c3_w123_r: "tc (c3_w124 x) \<Longrightarrow> tc (c3_w123 x)"
  and c3_w124_r: "tc (c3_w125 x) \<Longrightarrow> tc (c3_w124 x)"
  and c3_w125_r: "tc (c3_w126 x) \<Longrightarrow> tc (c3_w125 x)"
  and c3_w126_r: "tc (c3_w127 x) \<Longrightarrow> tc (c3_w126 x)"
  and c3_w127_r: "tc (c3_w128 x) \<Longrightarrow> tc (c3_w127 x)"
  and c3_w128_r: "tc (c3_w129 x) \<Longrightarrow> tc (c3_w128 x)"
  and c3_w129_r: "tc (c3_w130 x) \<Longrightarrow> tc (c3_w129 x)"
  and c3_w130_r: "tc (c3_w131 x) \<Longrightarrow> tc (c3_w130 x)"
  and c3_w131_r: "tc (c3_w132 x) \<Longrightarrow> tc (c3_w131 x)"
  and c3_w132_r: "tc (c3_w133 x) \<Longrightarrow> tc (c3_w132 x)"
  and c3_w133_r: "tc (c3_w134 x) \<Longrightarrow> tc (c3_w133 x)"
  and c3_w134_r: "tc (c3_w135 x) \<Longrightarrow> tc (c3_w134 x)"
  and c3_w135_r: "tc (c3_w136 x) \<Longrightarrow> tc (c3_w135 x)"
  and c3_w136_r: "tc (c3_w137 x) \<Longrightarrow> tc (c3_w136 x)"
  and c3_w137_r: "tc (c3_w138 x) \<Longrightarrow> tc (c3_w137 x)"
  and c3_w138_r: "tc (c3_w139 x) \<Longrightarrow> tc (c3_w138 x)"
  and c3_w139_r: "tc (c3_w140 x) \<Longrightarrow> tc (c3_w139 x)"
  and c3_w140_r: "tc (c3_w141 x) \<Longrightarrow> tc (c3_w140 x)"
  and c3_w141_r: "tc (c3_w142 x) \<Longrightarrow> tc (c3_w141 x)"
  and c3_w142_r: "tc (c3_w143 x) \<Longrightarrow> tc (c3_w142 x)"
  and c3_w143_r: "tc (c3_w144 x) \<Longrightarrow> tc (c3_w143 x)"
  and c3_w144_r: "tc (c3_w145 x) \<Longrightarrow> tc (c3_w144 x)"
  and c3_w145_r: "tc (c3_w146 x) \<Longrightarrow> tc (c3_w145 x)"
  and c3_w146_r: "tc (c3_w147 x) \<Longrightarrow> tc (c3_w146 x)"
  and c3_w147_r: "tc (c3_w148 x) \<Longrightarrow> tc (c3_w147 x)"
  and c3_w148_r: "tc (c3_w149 x) \<Longrightarrow> tc (c3_w148 x)"
  and c3_w149_r: "tc (c3_w150 x) \<Longrightarrow> tc (c3_w149 x)"
  and c3_w150_r: "tc (c3_w151 x) \<Longrightarrow> tc (c3_w150 x)"
  and c3_w151_r: "tc (c3_w152 x) \<Longrightarrow> tc (c3_w151 x)"
  and c3_w152_r: "tc (c3_w153 x) \<Longrightarrow> tc (c3_w152 x)"
  and c3_w153_r: "tc (c3_w154 x) \<Longrightarrow> tc (c3_w153 x)"
  and c3_w154_r: "tc (c3_w155 x) \<Longrightarrow> tc (c3_w154 x)"
  and c3_w155_r: "tc (c3_w156 x) \<Longrightarrow> tc (c3_w155 x)"
  and c3_w156_r: "tc (c3_w157 x) \<Longrightarrow> tc (c3_w156 x)"
  and c3_w157_r: "tc (c3_w158 x) \<Longrightarrow> tc (c3_w157 x)"
  and c3_w158_r: "tc (c3_w159 x) \<Longrightarrow> tc (c3_w158 x)"
  and c3_w159_r: "tc (c3_w160 x) \<Longrightarrow> tc (c3_w159 x)"
  and c3_w160_r: "tc (c3_w161 x) \<Longrightarrow> tc (c3_w160 x)"
  and c3_w161_r: "tc (c3_w162 x) \<Longrightarrow> tc (c3_w161 x)"
  and c3_w162_r: "tc (c3_w163 x) \<Longrightarrow> tc (c3_w162 x)"
  and c3_w163_r: "tc (c3_w164 x) \<Longrightarrow> tc (c3_w163 x)"
  and c3_w164_r: "tc (c3_w165 x) \<Longrightarrow> tc (c3_w164 x)"
  and c3_w165_r: "tc (c3_w166 x) \<Longrightarrow> tc (c3_w165 x)"
  and c3_w166_r: "tc (c3_w167 x) \<Longrightarrow> tc (c3_w166 x)"
  and c3_w167_r: "tc (c3_w168 x) \<Longrightarrow> tc (c3_w167 x)"
  and c3_w168_r: "tc (c3_w169 x) \<Longrightarrow> tc (c3_w168 x)"
  and c3_w169_r: "tc (c3_w170 x) \<Longrightarrow> tc (c3_w169 x)"
  and c3_w170_r: "tc (c3_w171 x) \<Longrightarrow> tc (c3_w170 x)"
  and c3_w171_r: "tc (c3_w172 x) \<Longrightarrow> tc (c3_w171 x)"
  and c3_w172_r: "tc (c3_w173 x) \<Longrightarrow> tc (c3_w172 x)"
  and c3_w173_r: "tc (c3_w174 x) \<Longrightarrow> tc (c3_w173 x)"
  and c3_w174_r: "tc (c3_w175 x) \<Longrightarrow> tc (c3_w174 x)"
  and c3_w175_r: "tc (c3_w176 x) \<Longrightarrow> tc (c3_w175 x)"
  and c3_w176_r: "tc (c3_w177 x) \<Longrightarrow> tc (c3_w176 x)"
  and c3_w177_r: "tc (c3_w178 x) \<Longrightarrow> tc (c3_w177 x)"
  and c3_w178_r: "tc (c3_w179 x) \<Longrightarrow> tc (c3_w178 x)"
  and c3_w179_r: "tc (c3_w180 x) \<Longrightarrow> tc (c3_w179 x)"
  and c3_w180_r: "tc (c3_w181 x) \<Longrightarrow> tc (c3_w180 x)"
  and c3_w181_r: "tc (c3_w182 x) \<Longrightarrow> tc (c3_w181 x)"
  and c3_w182_r: "tc (c3_w183 x) \<Longrightarrow> tc (c3_w182 x)"
  and c3_w183_r: "tc (c3_w184 x) \<Longrightarrow> tc (c3_w183 x)"
  and c3_w184_r: "tc (c3_w185 x) \<Longrightarrow> tc (c3_w184 x)"
  and c3_w185_r: "tc (c3_w186 x) \<Longrightarrow> tc (c3_w185 x)"
  and c3_w186_r: "tc (c3_w187 x) \<Longrightarrow> tc (c3_w186 x)"
  and c3_w187_r: "tc (c3_w188 x) \<Longrightarrow> tc (c3_w187 x)"
  and c3_w188_r: "tc (c3_w189 x) \<Longrightarrow> tc (c3_w188 x)"
  and c3_w189_r: "tc (c3_w190 x) \<Longrightarrow> tc (c3_w189 x)"
  and c3_w190_r: "tc (c3_w191 x) \<Longrightarrow> tc (c3_w190 x)"
  and c3_w191_r: "tc (c3_w192 x) \<Longrightarrow> tc (c3_w191 x)"
  and c3_w192_r: "tc (c3_w193 x) \<Longrightarrow> tc (c3_w192 x)"
  and c3_w193_r: "tc (c3_w194 x) \<Longrightarrow> tc (c3_w193 x)"
  and c3_w194_r: "tc (c3_w195 x) \<Longrightarrow> tc (c3_w194 x)"
  and c3_w195_r: "tc (c3_w196 x) \<Longrightarrow> tc (c3_w195 x)"
  and c3_w196_r: "tc (c3_w197 x) \<Longrightarrow> tc (c3_w196 x)"
  and c3_w197_r: "tc (c3_w198 x) \<Longrightarrow> tc (c3_w197 x)"
  and c3_w198_r: "tc (c3_w199 x) \<Longrightarrow> tc (c3_w198 x)"

declare c3_crI [concept_intro!]

declare c3_ringI [concept_intro!]

declare c3_d_r [concept_intro!]

declare c3_e_r [concept_intro!]

declare c3_c_0 [concept_intro!]

declare c3_crI2 [concept_intro!]

declare c3_D_r [concept_intro!]

declare c3_D1_r [concept_intro!]

declare c3_D2_r [concept_intro!]

declare c3_D3_r [concept_intro!]

declare c3_D4_r [concept_intro!]

declare c3_D5_r [concept_intro!]

declare c3_D6_r [concept_intro!]

declare c3_D7_r [concept_intro!]

declare c3_D8_r [concept_intro!]

declare c3_D9_r [concept_intro!]

declare c3_D10_r [concept_intro!]

declare c3_D11_r [concept_intro!]

declare c3_D12_r [concept_intro!]

declare c3_D13_r [concept_intro!]

declare c3_D14_r [concept_intro!]

declare c3_D15_r [concept_intro!]

declare c3_D16_r [concept_intro!]

declare c3_D17_r [concept_intro!]

declare c3_D18_r [concept_intro!]

declare c3_D19_r [concept_intro!]

declare c3_D20_r [concept_intro!]

declare c3_D21_r [concept_intro!]

declare c3_D22_r [concept_intro!]

declare c3_D23_r [concept_intro!]

declare c3_D24_r [concept_intro!]

declare c3_D25_r [concept_intro!]

declare c3_D26_r [concept_intro!]

declare c3_D27_r [concept_intro!]

declare c3_D28_r [concept_intro!]

declare c3_w_r [concept_intro!]

declare c3_w1_r [concept_intro!]

declare c3_w2_r [concept_intro!]

declare c3_w3_r [concept_intro!]

declare c3_w4_r [concept_intro!]

declare c3_w5_r [concept_intro!]

declare c3_w6_r [concept_intro!]

declare c3_w7_r [concept_intro!]

declare c3_w8_r [concept_intro!]

declare c3_w9_r [concept_intro!]

declare c3_w10_r [concept_intro!]

declare c3_w11_r [concept_intro!]

declare c3_w12_r [concept_intro!]

declare c3_w13_r [concept_intro!]

declare c3_w14_r [concept_intro!]

declare c3_w15_r [concept_intro!]

declare c3_w16_r [concept_intro!]

declare c3_w17_r [concept_intro!]

declare c3_w18_r [concept_intro!]

declare c3_w19_r [concept_intro!]

declare c3_w20_r [concept_intro!]

declare c3_w21_r [concept_intro!]

declare c3_w22_r [concept_intro!]

declare c3_w23_r [concept_intro!]

declare c3_w24_r [concept_intro!]

declare c3_w25_r [concept_intro!]

declare c3_w26_r [concept_intro!]

declare c3_w27_r [concept_intro!]

declare c3_w28_r [concept_intro!]

declare c3_w29_r [concept_intro!]

declare c3_w30_r [concept_intro!]

declare c3_w31_r [concept_intro!]

declare c3_w32_r [concept_intro!]

declare c3_w33_r [concept_intro!]

declare c3_w34_r [concept_intro!]

declare c3_w35_r [concept_intro!]

declare c3_w36_r [concept_intro!]

declare c3_w37_r [concept_intro!]

declare c3_w38_r [concept_intro!]

declare c3_w39_r [concept_intro!]

declare c3_w40_r [concept_intro!]

declare c3_w41_r [concept_intro!]

declare c3_w42_r [concept_intro!]

declare c3_w43_r [concept_intro!]

declare c3_w44_r [concept_intro!]

declare c3_w45_r [concept_intro!]

declare c3_w46_r [concept_intro!]

declare c3_w47_r [concept_intro!]

declare c3_w48_r [concept_intro!]

declare c3_w49_r [concept_intro!]

declare c3_w50_r [concept_intro!]

declare c3_w51_r [concept_intro!]

declare c3_w52_r [concept_intro!]

declare c3_w53_r [concept_intro!]

declare c3_w54_r [concept_intro!]

declare c3_w55_r [concept_intro!]

declare c3_w56_r [concept_intro!]

declare c3_w57_r [concept_intro!]

declare c3_w58_r [concept_intro!]

declare c3_w59_r [concept_intro!]

declare c3_w60_r [concept_intro!]

declare c3_w61_r [concept_intro!]

declare c3_w62_r [concept_intro!]

declare c3_w63_r [concept_intro!]

declare c3_w64_r [concept_intro!]

declare c3_w65_r [concept_intro!]

declare c3_w66_r [concept_intro!]

declare c3_w67_r [concept_intro!]

declare c3_w68_r [concept_intro!]

declare c3_w69_r [concept_intro!]

declare c3_w70_r [concept_intro!]

declare c3_w71_r [concept_intro!]

declare c3_w72_r [concept_intro!]

declare c3_w73_r [concept_intro!]

declare c3_w74_r [concept_intro!]

declare c3_w75_r [concept_intro!]

declare c3_w76_r [concept_intro!]

declare c3_w77_r [concept_intro!]

declare c3_w78_r [concept_intro!]

declare c3_w79_r [concept_intro!]

declare c3_w80_r [concept_intro!]

declare c3_w81_r [concept_intro!]

declare c3_w82_r [concept_intro!]

declare c3_w83_r [concept_intro!]

declare c3_w84_r [concept_intro!]

declare c3_w85_r [concept_intro!]

declare c3_w86_r [concept_intro!]

declare c3_w87_r [concept_intro!]

declare c3_w88_r [concept_intro!]

declare c3_w89_r [concept_intro!]

declare c3_w90_r [concept_intro!]

declare c3_w91_r [concept_intro!]

declare c3_w92_r [concept_intro!]

declare c3_w93_r [concept_intro!]

declare c3_w94_r [concept_intro!]

declare c3_w95_r [concept_intro!]

declare c3_w96_r [concept_intro!]

declare c3_w97_r [concept_intro!]

declare c3_w98_r [concept_intro!]

declare c3_w99_r [concept_intro!]

declare c3_w100_r [concept_intro!]

declare c3_w101_r [concept_intro!]

declare c3_w102_r [concept_intro!]

declare c3_w103_r [concept_intro!]

declare c3_w104_r [concept_intro!]

declare c3_w105_r [concept_intro!]

declare c3_w106_r [concept_intro!]

declare c3_w107_r [concept_intro!]

declare c3_w108_r [concept_intro!]

declare c3_w109_r [concept_intro!]

declare c3_w110_r [concept_intro!]

declare c3_w111_r [concept_intro!]

declare c3_w112_r [concept_intro!]

declare c3_w113_r [concept_intro!]

declare c3_w114_r [concept_intro!]

declare c3_w115_r [concept_intro!]

declare c3_w116_r [concept_intro!]

declare c3_w117_r [concept_intro!]

declare c3_w118_r [concept_intro!]

declare c3_w119_r [concept_intro!]

declare c3_w120_r [concept_intro!]

declare c3_w121_r [concept_intro!]

declare c3_w122_r [concept_intro!]

declare c3_w123_r [concept_intro!]

declare c3_w124_r [concept_intro!]

declare c3_w125_r [concept_intro!]

declare c3_w126_r [concept_intro!]

declare c3_w127_r [concept_intro!]

declare c3_w128_r [concept_intro!]

declare c3_w129_r [concept_intro!]

declare c3_w130_r [concept_intro!]

declare c3_w131_r [concept_intro!]

declare c3_w132_r [concept_intro!]

declare c3_w133_r [concept_intro!]

declare c3_w134_r [concept_intro!]

declare c3_w135_r [concept_intro!]

declare c3_w136_r [concept_intro!]

declare c3_w137_r [concept_intro!]

declare c3_w138_r [concept_intro!]

declare c3_w139_r [concept_intro!]

declare c3_w140_r [concept_intro!]

declare c3_w141_r [concept_intro!]

declare c3_w142_r [concept_intro!]

declare c3_w143_r [concept_intro!]

declare c3_w144_r [concept_intro!]

declare c3_w145_r [concept_intro!]

declare c3_w146_r [concept_intro!]

declare c3_w147_r [concept_intro!]

declare c3_w148_r [concept_intro!]

declare c3_w149_r [concept_intro!]

declare c3_w150_r [concept_intro!]

declare c3_w151_r [concept_intro!]

declare c3_w152_r [concept_intro!]

declare c3_w153_r [concept_intro!]

declare c3_w154_r [concept_intro!]

declare c3_w155_r [concept_intro!]

declare c3_w156_r [concept_intro!]

declare c3_w157_r [concept_intro!]

declare c3_w158_r [concept_intro!]

declare c3_w159_r [concept_intro!]

declare c3_w160_r [concept_intro!]

declare c3_w161_r [concept_intro!]

declare c3_w162_r [concept_intro!]

declare c3_w163_r [concept_intro!]

declare c3_w164_r [concept_intro!]

declare c3_w165_r [concept_intro!]

declare c3_w166_r [concept_intro!]

declare c3_w167_r [concept_intro!]

declare c3_w168_r [concept_intro!]

declare c3_w169_r [concept_intro!]

declare c3_w170_r [concept_intro!]

declare c3_w171_r [concept_intro!]

declare c3_w172_r [concept_intro!]

declare c3_w173_r [concept_intro!]

declare c3_w174_r [concept_intro!]

declare c3_w175_r [concept_intro!]

declare c3_w176_r [concept_intro!]

declare c3_w177_r [concept_intro!]

declare c3_w178_r [concept_intro!]

declare c3_w179_r [concept_intro!]

declare c3_w180_r [concept_intro!]

declare c3_w181_r [concept_intro!]

declare c3_w182_r [concept_intro!]

declare c3_w183_r [concept_intro!]

declare c3_w184_r [concept_intro!]

declare c3_w185_r [concept_intro!]

declare c3_w186_r [concept_intro!]

declare c3_w187_r [concept_intro!]

declare c3_w188_r [concept_intro!]

declare c3_w189_r [concept_intro!]

declare c3_w190_r [concept_intro!]

declare c3_w191_r [concept_intro!]

declare c3_w192_r [concept_intro!]

declare c3_w193_r [concept_intro!]

declare c3_w194_r [concept_intro!]

declare c3_w195_r [concept_intro!]

declare c3_w196_r [concept_intro!]

declare c3_w197_r [concept_intro!]

declare c3_w198_r [concept_intro!]

axiomatization c4z_a :: "'a tc \<Rightarrow> 'a tc"
  and c4z_b :: "'a tc \<Rightarrow> 'a tc"
  and c4z_c :: "'a tc \<Rightarrow> 'a tc"
  and c4z_d :: "'a tc \<Rightarrow> 'a tc"
  and c4z_e :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r :: "'a tc \<Rightarrow> 'a tc"
  and c4z_w :: "'a tc \<Rightarrow> 'a tc"
  and c4z_d1 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_e1 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D1 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D2 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D3 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D4 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D5 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D6 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D7 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D8 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D9 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D10 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D11 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D12 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D13 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D14 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D15 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D16 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D17 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D18 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D19 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D20 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D21 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D22 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D23 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D24 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D25 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D26 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D27 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D28 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D29 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D30 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D31 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D32 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D33 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D34 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D35 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D36 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D37 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D38 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D39 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D40 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D41 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D42 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D43 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D44 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D45 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D46 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D47 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D48 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D49 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D50 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D51 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D52 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D53 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D54 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D55 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D56 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D57 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D58 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D59 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D60 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D61 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D62 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D63 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D64 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D65 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D66 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D67 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D68 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D69 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D70 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D71 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D72 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D73 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D74 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D75 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D76 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D77 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D78 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D79 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D80 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D81 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D82 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D83 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D84 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D85 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D86 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D87 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D88 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D89 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D90 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D91 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D92 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D93 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D94 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D95 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D96 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D97 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D98 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_D99 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r1 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r2 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r3 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r4 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r5 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r6 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r7 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r8 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r9 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r10 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r11 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r12 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r13 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r14 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r15 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r16 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r17 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r18 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r19 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r20 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r21 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r22 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r23 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r24 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r25 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r26 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r27 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r28 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r29 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r30 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r31 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r32 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r33 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r34 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r35 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r36 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r37 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r38 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r39 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r40 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r41 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r42 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r43 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r44 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r45 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r46 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r47 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r48 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r49 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r50 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r51 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r52 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r53 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r54 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r55 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r56 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r57 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r58 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r59 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r60 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r61 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r62 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r63 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r64 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r65 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r66 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r67 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r68 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r69 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r70 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r71 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r72 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r73 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r74 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r75 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r76 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r77 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r78 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_r79 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_w1 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_w2 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_w3 :: "'a tc \<Rightarrow> 'a tc"
  and c4z_o :: "'a tc \<Rightarrow> 'a tc"
  and c4z_y :: "'a tc \<Rightarrow> 'a tc"
  and c4z_L1 :: "'a tc \<Rightarrow> bool"
  and c4z_L2 :: "'a tc \<Rightarrow> bool"
  and c4z_Z :: "'a tc \<Rightarrow> bool"

axiomatization where
  c4z_crI: "tc (c4z_b x) \<Longrightarrow> tc (c4z_c x) \<Longrightarrow> tc (c4z_a x)"
  and c4z_ringI: "tc (c4z_d x) \<Longrightarrow> tc (c4z_e x) \<Longrightarrow> c4z_L1 x \<Longrightarrow> c4z_L2 x \<Longrightarrow> tc (c4z_b x)"
  and c4z_c_0: "tc (c4z_D x) \<Longrightarrow> tc (c4z_c x)"
  and c4z_r2: "tc (c4z_r x) \<Longrightarrow> tc (c4z_b x)"
  and c4z_crI2: "tc (c4z_b x) \<Longrightarrow> tc (c4z_w x) \<Longrightarrow> tc (c4z_a x)"
  and c4z_d_r: "tc (c4z_d1 x) \<Longrightarrow> tc (c4z_d x)"
  and c4z_d1_ax: "tc (c4z_d1 x)"
  and c4z_e_r: "tc (c4z_e1 x) \<Longrightarrow> tc (c4z_e x)"
  and c4z_e1_ax: "tc (c4z_e1 x)"
  and c4z_D_r: "tc (c4z_D1 x) \<Longrightarrow> tc (c4z_D x)"
  and c4z_D1_r: "tc (c4z_D2 x) \<Longrightarrow> tc (c4z_D1 x)"
  and c4z_D2_r: "tc (c4z_D3 x) \<Longrightarrow> tc (c4z_D2 x)"
  and c4z_D3_r: "tc (c4z_D4 x) \<Longrightarrow> tc (c4z_D3 x)"
  and c4z_D4_r: "tc (c4z_D5 x) \<Longrightarrow> tc (c4z_D4 x)"
  and c4z_D5_r: "tc (c4z_D6 x) \<Longrightarrow> tc (c4z_D5 x)"
  and c4z_D6_r: "tc (c4z_D7 x) \<Longrightarrow> tc (c4z_D6 x)"
  and c4z_D7_r: "tc (c4z_D8 x) \<Longrightarrow> tc (c4z_D7 x)"
  and c4z_D8_r: "tc (c4z_D9 x) \<Longrightarrow> tc (c4z_D8 x)"
  and c4z_D9_r: "tc (c4z_D10 x) \<Longrightarrow> tc (c4z_D9 x)"
  and c4z_D10_r: "tc (c4z_D11 x) \<Longrightarrow> tc (c4z_D10 x)"
  and c4z_D11_r: "tc (c4z_D12 x) \<Longrightarrow> tc (c4z_D11 x)"
  and c4z_D12_r: "tc (c4z_D13 x) \<Longrightarrow> tc (c4z_D12 x)"
  and c4z_D13_r: "tc (c4z_D14 x) \<Longrightarrow> tc (c4z_D13 x)"
  and c4z_D14_r: "tc (c4z_D15 x) \<Longrightarrow> tc (c4z_D14 x)"
  and c4z_D15_r: "tc (c4z_D16 x) \<Longrightarrow> tc (c4z_D15 x)"
  and c4z_D16_r: "tc (c4z_D17 x) \<Longrightarrow> tc (c4z_D16 x)"
  and c4z_D17_r: "tc (c4z_D18 x) \<Longrightarrow> tc (c4z_D17 x)"
  and c4z_D18_r: "tc (c4z_D19 x) \<Longrightarrow> tc (c4z_D18 x)"
  and c4z_D19_r: "tc (c4z_D20 x) \<Longrightarrow> tc (c4z_D19 x)"
  and c4z_D20_r: "tc (c4z_D21 x) \<Longrightarrow> tc (c4z_D20 x)"
  and c4z_D21_r: "tc (c4z_D22 x) \<Longrightarrow> tc (c4z_D21 x)"
  and c4z_D22_r: "tc (c4z_D23 x) \<Longrightarrow> tc (c4z_D22 x)"
  and c4z_D23_r: "tc (c4z_D24 x) \<Longrightarrow> tc (c4z_D23 x)"
  and c4z_D24_r: "tc (c4z_D25 x) \<Longrightarrow> tc (c4z_D24 x)"
  and c4z_D25_r: "tc (c4z_D26 x) \<Longrightarrow> tc (c4z_D25 x)"
  and c4z_D26_r: "tc (c4z_D27 x) \<Longrightarrow> tc (c4z_D26 x)"
  and c4z_D27_r: "tc (c4z_D28 x) \<Longrightarrow> tc (c4z_D27 x)"
  and c4z_D28_r: "tc (c4z_D29 x) \<Longrightarrow> tc (c4z_D28 x)"
  and c4z_D29_r: "tc (c4z_D30 x) \<Longrightarrow> tc (c4z_D29 x)"
  and c4z_D30_r: "tc (c4z_D31 x) \<Longrightarrow> tc (c4z_D30 x)"
  and c4z_D31_r: "tc (c4z_D32 x) \<Longrightarrow> tc (c4z_D31 x)"
  and c4z_D32_r: "tc (c4z_D33 x) \<Longrightarrow> tc (c4z_D32 x)"
  and c4z_D33_r: "tc (c4z_D34 x) \<Longrightarrow> tc (c4z_D33 x)"
  and c4z_D34_r: "tc (c4z_D35 x) \<Longrightarrow> tc (c4z_D34 x)"
  and c4z_D35_r: "tc (c4z_D36 x) \<Longrightarrow> tc (c4z_D35 x)"
  and c4z_D36_r: "tc (c4z_D37 x) \<Longrightarrow> tc (c4z_D36 x)"
  and c4z_D37_r: "tc (c4z_D38 x) \<Longrightarrow> tc (c4z_D37 x)"
  and c4z_D38_r: "tc (c4z_D39 x) \<Longrightarrow> tc (c4z_D38 x)"
  and c4z_D39_r: "tc (c4z_D40 x) \<Longrightarrow> tc (c4z_D39 x)"
  and c4z_D40_r: "tc (c4z_D41 x) \<Longrightarrow> tc (c4z_D40 x)"
  and c4z_D41_r: "tc (c4z_D42 x) \<Longrightarrow> tc (c4z_D41 x)"
  and c4z_D42_r: "tc (c4z_D43 x) \<Longrightarrow> tc (c4z_D42 x)"
  and c4z_D43_r: "tc (c4z_D44 x) \<Longrightarrow> tc (c4z_D43 x)"
  and c4z_D44_r: "tc (c4z_D45 x) \<Longrightarrow> tc (c4z_D44 x)"
  and c4z_D45_r: "tc (c4z_D46 x) \<Longrightarrow> tc (c4z_D45 x)"
  and c4z_D46_r: "tc (c4z_D47 x) \<Longrightarrow> tc (c4z_D46 x)"
  and c4z_D47_r: "tc (c4z_D48 x) \<Longrightarrow> tc (c4z_D47 x)"
  and c4z_D48_r: "tc (c4z_D49 x) \<Longrightarrow> tc (c4z_D48 x)"
  and c4z_D49_r: "tc (c4z_D50 x) \<Longrightarrow> tc (c4z_D49 x)"
  and c4z_D50_r: "tc (c4z_D51 x) \<Longrightarrow> tc (c4z_D50 x)"
  and c4z_D51_r: "tc (c4z_D52 x) \<Longrightarrow> tc (c4z_D51 x)"
  and c4z_D52_r: "tc (c4z_D53 x) \<Longrightarrow> tc (c4z_D52 x)"
  and c4z_D53_r: "tc (c4z_D54 x) \<Longrightarrow> tc (c4z_D53 x)"
  and c4z_D54_r: "tc (c4z_D55 x) \<Longrightarrow> tc (c4z_D54 x)"
  and c4z_D55_r: "tc (c4z_D56 x) \<Longrightarrow> tc (c4z_D55 x)"
  and c4z_D56_r: "tc (c4z_D57 x) \<Longrightarrow> tc (c4z_D56 x)"
  and c4z_D57_r: "tc (c4z_D58 x) \<Longrightarrow> tc (c4z_D57 x)"
  and c4z_D58_r: "tc (c4z_D59 x) \<Longrightarrow> tc (c4z_D58 x)"
  and c4z_D59_r: "tc (c4z_D60 x) \<Longrightarrow> tc (c4z_D59 x)"
  and c4z_D60_r: "tc (c4z_D61 x) \<Longrightarrow> tc (c4z_D60 x)"
  and c4z_D61_r: "tc (c4z_D62 x) \<Longrightarrow> tc (c4z_D61 x)"
  and c4z_D62_r: "tc (c4z_D63 x) \<Longrightarrow> tc (c4z_D62 x)"
  and c4z_D63_r: "tc (c4z_D64 x) \<Longrightarrow> tc (c4z_D63 x)"
  and c4z_D64_r: "tc (c4z_D65 x) \<Longrightarrow> tc (c4z_D64 x)"
  and c4z_D65_r: "tc (c4z_D66 x) \<Longrightarrow> tc (c4z_D65 x)"
  and c4z_D66_r: "tc (c4z_D67 x) \<Longrightarrow> tc (c4z_D66 x)"
  and c4z_D67_r: "tc (c4z_D68 x) \<Longrightarrow> tc (c4z_D67 x)"
  and c4z_D68_r: "tc (c4z_D69 x) \<Longrightarrow> tc (c4z_D68 x)"
  and c4z_D69_r: "tc (c4z_D70 x) \<Longrightarrow> tc (c4z_D69 x)"
  and c4z_D70_r: "tc (c4z_D71 x) \<Longrightarrow> tc (c4z_D70 x)"
  and c4z_D71_r: "tc (c4z_D72 x) \<Longrightarrow> tc (c4z_D71 x)"
  and c4z_D72_r: "tc (c4z_D73 x) \<Longrightarrow> tc (c4z_D72 x)"
  and c4z_D73_r: "tc (c4z_D74 x) \<Longrightarrow> tc (c4z_D73 x)"
  and c4z_D74_r: "tc (c4z_D75 x) \<Longrightarrow> tc (c4z_D74 x)"
  and c4z_D75_r: "tc (c4z_D76 x) \<Longrightarrow> tc (c4z_D75 x)"
  and c4z_D76_r: "tc (c4z_D77 x) \<Longrightarrow> tc (c4z_D76 x)"
  and c4z_D77_r: "tc (c4z_D78 x) \<Longrightarrow> tc (c4z_D77 x)"
  and c4z_D78_r: "tc (c4z_D79 x) \<Longrightarrow> tc (c4z_D78 x)"
  and c4z_D79_r: "tc (c4z_D80 x) \<Longrightarrow> tc (c4z_D79 x)"
  and c4z_D80_r: "tc (c4z_D81 x) \<Longrightarrow> tc (c4z_D80 x)"
  and c4z_D81_r: "tc (c4z_D82 x) \<Longrightarrow> tc (c4z_D81 x)"
  and c4z_D82_r: "tc (c4z_D83 x) \<Longrightarrow> tc (c4z_D82 x)"
  and c4z_D83_r: "tc (c4z_D84 x) \<Longrightarrow> tc (c4z_D83 x)"
  and c4z_D84_r: "tc (c4z_D85 x) \<Longrightarrow> tc (c4z_D84 x)"
  and c4z_D85_r: "tc (c4z_D86 x) \<Longrightarrow> tc (c4z_D85 x)"
  and c4z_D86_r: "tc (c4z_D87 x) \<Longrightarrow> tc (c4z_D86 x)"
  and c4z_D87_r: "tc (c4z_D88 x) \<Longrightarrow> tc (c4z_D87 x)"
  and c4z_D88_r: "tc (c4z_D89 x) \<Longrightarrow> tc (c4z_D88 x)"
  and c4z_D89_r: "tc (c4z_D90 x) \<Longrightarrow> tc (c4z_D89 x)"
  and c4z_D90_r: "tc (c4z_D91 x) \<Longrightarrow> tc (c4z_D90 x)"
  and c4z_D91_r: "tc (c4z_D92 x) \<Longrightarrow> tc (c4z_D91 x)"
  and c4z_D92_r: "tc (c4z_D93 x) \<Longrightarrow> tc (c4z_D92 x)"
  and c4z_D93_r: "tc (c4z_D94 x) \<Longrightarrow> tc (c4z_D93 x)"
  and c4z_D94_r: "tc (c4z_D95 x) \<Longrightarrow> tc (c4z_D94 x)"
  and c4z_D95_r: "tc (c4z_D96 x) \<Longrightarrow> tc (c4z_D95 x)"
  and c4z_D96_r: "tc (c4z_D97 x) \<Longrightarrow> tc (c4z_D96 x)"
  and c4z_D97_r: "tc (c4z_D98 x) \<Longrightarrow> tc (c4z_D97 x)"
  and c4z_D98_r: "tc (c4z_D99 x) \<Longrightarrow> tc (c4z_D98 x)"
  and c4z_r_r: "tc (c4z_r1 x) \<Longrightarrow> tc (c4z_r x)"
  and c4z_r1_r: "tc (c4z_r2 x) \<Longrightarrow> tc (c4z_r1 x)"
  and c4z_r2_r: "tc (c4z_r3 x) \<Longrightarrow> tc (c4z_r2 x)"
  and c4z_r3_r: "tc (c4z_r4 x) \<Longrightarrow> tc (c4z_r3 x)"
  and c4z_r4_r: "tc (c4z_r5 x) \<Longrightarrow> tc (c4z_r4 x)"
  and c4z_r5_r: "tc (c4z_r6 x) \<Longrightarrow> tc (c4z_r5 x)"
  and c4z_r6_r: "tc (c4z_r7 x) \<Longrightarrow> tc (c4z_r6 x)"
  and c4z_r7_r: "tc (c4z_r8 x) \<Longrightarrow> tc (c4z_r7 x)"
  and c4z_r8_r: "tc (c4z_r9 x) \<Longrightarrow> tc (c4z_r8 x)"
  and c4z_r9_r: "tc (c4z_r10 x) \<Longrightarrow> tc (c4z_r9 x)"
  and c4z_r10_r: "tc (c4z_r11 x) \<Longrightarrow> tc (c4z_r10 x)"
  and c4z_r11_r: "tc (c4z_r12 x) \<Longrightarrow> tc (c4z_r11 x)"
  and c4z_r12_r: "tc (c4z_r13 x) \<Longrightarrow> tc (c4z_r12 x)"
  and c4z_r13_r: "tc (c4z_r14 x) \<Longrightarrow> tc (c4z_r13 x)"
  and c4z_r14_r: "tc (c4z_r15 x) \<Longrightarrow> tc (c4z_r14 x)"
  and c4z_r15_r: "tc (c4z_r16 x) \<Longrightarrow> tc (c4z_r15 x)"
  and c4z_r16_r: "tc (c4z_r17 x) \<Longrightarrow> tc (c4z_r16 x)"
  and c4z_r17_r: "tc (c4z_r18 x) \<Longrightarrow> tc (c4z_r17 x)"
  and c4z_r18_r: "tc (c4z_r19 x) \<Longrightarrow> tc (c4z_r18 x)"
  and c4z_r19_r: "tc (c4z_r20 x) \<Longrightarrow> tc (c4z_r19 x)"
  and c4z_r20_r: "tc (c4z_r21 x) \<Longrightarrow> tc (c4z_r20 x)"
  and c4z_r21_r: "tc (c4z_r22 x) \<Longrightarrow> tc (c4z_r21 x)"
  and c4z_r22_r: "tc (c4z_r23 x) \<Longrightarrow> tc (c4z_r22 x)"
  and c4z_r23_r: "tc (c4z_r24 x) \<Longrightarrow> tc (c4z_r23 x)"
  and c4z_r24_r: "tc (c4z_r25 x) \<Longrightarrow> tc (c4z_r24 x)"
  and c4z_r25_r: "tc (c4z_r26 x) \<Longrightarrow> tc (c4z_r25 x)"
  and c4z_r26_r: "tc (c4z_r27 x) \<Longrightarrow> tc (c4z_r26 x)"
  and c4z_r27_r: "tc (c4z_r28 x) \<Longrightarrow> tc (c4z_r27 x)"
  and c4z_r28_r: "tc (c4z_r29 x) \<Longrightarrow> tc (c4z_r28 x)"
  and c4z_r29_r: "tc (c4z_r30 x) \<Longrightarrow> tc (c4z_r29 x)"
  and c4z_r30_r: "tc (c4z_r31 x) \<Longrightarrow> tc (c4z_r30 x)"
  and c4z_r31_r: "tc (c4z_r32 x) \<Longrightarrow> tc (c4z_r31 x)"
  and c4z_r32_r: "tc (c4z_r33 x) \<Longrightarrow> tc (c4z_r32 x)"
  and c4z_r33_r: "tc (c4z_r34 x) \<Longrightarrow> tc (c4z_r33 x)"
  and c4z_r34_r: "tc (c4z_r35 x) \<Longrightarrow> tc (c4z_r34 x)"
  and c4z_r35_r: "tc (c4z_r36 x) \<Longrightarrow> tc (c4z_r35 x)"
  and c4z_r36_r: "tc (c4z_r37 x) \<Longrightarrow> tc (c4z_r36 x)"
  and c4z_r37_r: "tc (c4z_r38 x) \<Longrightarrow> tc (c4z_r37 x)"
  and c4z_r38_r: "tc (c4z_r39 x) \<Longrightarrow> tc (c4z_r38 x)"
  and c4z_r39_r: "tc (c4z_r40 x) \<Longrightarrow> tc (c4z_r39 x)"
  and c4z_r40_r: "tc (c4z_r41 x) \<Longrightarrow> tc (c4z_r40 x)"
  and c4z_r41_r: "tc (c4z_r42 x) \<Longrightarrow> tc (c4z_r41 x)"
  and c4z_r42_r: "tc (c4z_r43 x) \<Longrightarrow> tc (c4z_r42 x)"
  and c4z_r43_r: "tc (c4z_r44 x) \<Longrightarrow> tc (c4z_r43 x)"
  and c4z_r44_r: "tc (c4z_r45 x) \<Longrightarrow> tc (c4z_r44 x)"
  and c4z_r45_r: "tc (c4z_r46 x) \<Longrightarrow> tc (c4z_r45 x)"
  and c4z_r46_r: "tc (c4z_r47 x) \<Longrightarrow> tc (c4z_r46 x)"
  and c4z_r47_r: "tc (c4z_r48 x) \<Longrightarrow> tc (c4z_r47 x)"
  and c4z_r48_r: "tc (c4z_r49 x) \<Longrightarrow> tc (c4z_r48 x)"
  and c4z_r49_r: "tc (c4z_r50 x) \<Longrightarrow> tc (c4z_r49 x)"
  and c4z_r50_r: "tc (c4z_r51 x) \<Longrightarrow> tc (c4z_r50 x)"
  and c4z_r51_r: "tc (c4z_r52 x) \<Longrightarrow> tc (c4z_r51 x)"
  and c4z_r52_r: "tc (c4z_r53 x) \<Longrightarrow> tc (c4z_r52 x)"
  and c4z_r53_r: "tc (c4z_r54 x) \<Longrightarrow> tc (c4z_r53 x)"
  and c4z_r54_r: "tc (c4z_r55 x) \<Longrightarrow> tc (c4z_r54 x)"
  and c4z_r55_r: "tc (c4z_r56 x) \<Longrightarrow> tc (c4z_r55 x)"
  and c4z_r56_r: "tc (c4z_r57 x) \<Longrightarrow> tc (c4z_r56 x)"
  and c4z_r57_r: "tc (c4z_r58 x) \<Longrightarrow> tc (c4z_r57 x)"
  and c4z_r58_r: "tc (c4z_r59 x) \<Longrightarrow> tc (c4z_r58 x)"
  and c4z_r59_r: "tc (c4z_r60 x) \<Longrightarrow> tc (c4z_r59 x)"
  and c4z_r60_r: "tc (c4z_r61 x) \<Longrightarrow> tc (c4z_r60 x)"
  and c4z_r61_r: "tc (c4z_r62 x) \<Longrightarrow> tc (c4z_r61 x)"
  and c4z_r62_r: "tc (c4z_r63 x) \<Longrightarrow> tc (c4z_r62 x)"
  and c4z_r63_r: "tc (c4z_r64 x) \<Longrightarrow> tc (c4z_r63 x)"
  and c4z_r64_r: "tc (c4z_r65 x) \<Longrightarrow> tc (c4z_r64 x)"
  and c4z_r65_r: "tc (c4z_r66 x) \<Longrightarrow> tc (c4z_r65 x)"
  and c4z_r66_r: "tc (c4z_r67 x) \<Longrightarrow> tc (c4z_r66 x)"
  and c4z_r67_r: "tc (c4z_r68 x) \<Longrightarrow> tc (c4z_r67 x)"
  and c4z_r68_r: "tc (c4z_r69 x) \<Longrightarrow> tc (c4z_r68 x)"
  and c4z_r69_r: "tc (c4z_r70 x) \<Longrightarrow> tc (c4z_r69 x)"
  and c4z_r70_r: "tc (c4z_r71 x) \<Longrightarrow> tc (c4z_r70 x)"
  and c4z_r71_r: "tc (c4z_r72 x) \<Longrightarrow> tc (c4z_r71 x)"
  and c4z_r72_r: "tc (c4z_r73 x) \<Longrightarrow> tc (c4z_r72 x)"
  and c4z_r73_r: "tc (c4z_r74 x) \<Longrightarrow> tc (c4z_r73 x)"
  and c4z_r74_r: "tc (c4z_r75 x) \<Longrightarrow> tc (c4z_r74 x)"
  and c4z_r75_r: "tc (c4z_r76 x) \<Longrightarrow> tc (c4z_r75 x)"
  and c4z_r76_r: "tc (c4z_r77 x) \<Longrightarrow> tc (c4z_r76 x)"
  and c4z_r77_r: "tc (c4z_r78 x) \<Longrightarrow> tc (c4z_r77 x)"
  and c4z_r78_r: "tc (c4z_r79 x) \<Longrightarrow> tc (c4z_r78 x)"
  and c4z_r79_ax: "tc (c4z_r79 x)"
  and c4z_w_r: "tc (c4z_w1 x) \<Longrightarrow> tc (c4z_w x)"
  and c4z_w1_r: "tc (c4z_w2 x) \<Longrightarrow> tc (c4z_w1 x)"
  and c4z_w2_r: "tc (c4z_w3 x) \<Longrightarrow> tc (c4z_w2 x)"
  and c4z_w3_ax: "tc (c4z_w3 x)"
  and c4z_z: "c4z_Z x \<Longrightarrow> tc (c4z_o x)"
  and c4z_za: "tc (c4z_a x) \<Longrightarrow> c4z_Z x"
  and c4z_zy: "tc (c4z_y x) \<Longrightarrow> c4z_Z x"
  and c4z_y_ax: "tc (c4z_y x)"

declare c4z_crI [concept_intro!]

declare c4z_ringI [concept_intro!]

declare c4z_c_0 [concept_intro!]

declare c4z_r2 [concept_intro!]

declare c4z_crI2 [concept_intro!]

declare c4z_d_r [concept_intro!]

declare c4z_d1_ax [concept_intro!]

declare c4z_e_r [concept_intro!]

declare c4z_e1_ax [concept_intro!]

declare c4z_D_r [concept_intro!]

declare c4z_D1_r [concept_intro!]

declare c4z_D2_r [concept_intro!]

declare c4z_D3_r [concept_intro!]

declare c4z_D4_r [concept_intro!]

declare c4z_D5_r [concept_intro!]

declare c4z_D6_r [concept_intro!]

declare c4z_D7_r [concept_intro!]

declare c4z_D8_r [concept_intro!]

declare c4z_D9_r [concept_intro!]

declare c4z_D10_r [concept_intro!]

declare c4z_D11_r [concept_intro!]

declare c4z_D12_r [concept_intro!]

declare c4z_D13_r [concept_intro!]

declare c4z_D14_r [concept_intro!]

declare c4z_D15_r [concept_intro!]

declare c4z_D16_r [concept_intro!]

declare c4z_D17_r [concept_intro!]

declare c4z_D18_r [concept_intro!]

declare c4z_D19_r [concept_intro!]

declare c4z_D20_r [concept_intro!]

declare c4z_D21_r [concept_intro!]

declare c4z_D22_r [concept_intro!]

declare c4z_D23_r [concept_intro!]

declare c4z_D24_r [concept_intro!]

declare c4z_D25_r [concept_intro!]

declare c4z_D26_r [concept_intro!]

declare c4z_D27_r [concept_intro!]

declare c4z_D28_r [concept_intro!]

declare c4z_D29_r [concept_intro!]

declare c4z_D30_r [concept_intro!]

declare c4z_D31_r [concept_intro!]

declare c4z_D32_r [concept_intro!]

declare c4z_D33_r [concept_intro!]

declare c4z_D34_r [concept_intro!]

declare c4z_D35_r [concept_intro!]

declare c4z_D36_r [concept_intro!]

declare c4z_D37_r [concept_intro!]

declare c4z_D38_r [concept_intro!]

declare c4z_D39_r [concept_intro!]

declare c4z_D40_r [concept_intro!]

declare c4z_D41_r [concept_intro!]

declare c4z_D42_r [concept_intro!]

declare c4z_D43_r [concept_intro!]

declare c4z_D44_r [concept_intro!]

declare c4z_D45_r [concept_intro!]

declare c4z_D46_r [concept_intro!]

declare c4z_D47_r [concept_intro!]

declare c4z_D48_r [concept_intro!]

declare c4z_D49_r [concept_intro!]

declare c4z_D50_r [concept_intro!]

declare c4z_D51_r [concept_intro!]

declare c4z_D52_r [concept_intro!]

declare c4z_D53_r [concept_intro!]

declare c4z_D54_r [concept_intro!]

declare c4z_D55_r [concept_intro!]

declare c4z_D56_r [concept_intro!]

declare c4z_D57_r [concept_intro!]

declare c4z_D58_r [concept_intro!]

declare c4z_D59_r [concept_intro!]

declare c4z_D60_r [concept_intro!]

declare c4z_D61_r [concept_intro!]

declare c4z_D62_r [concept_intro!]

declare c4z_D63_r [concept_intro!]

declare c4z_D64_r [concept_intro!]

declare c4z_D65_r [concept_intro!]

declare c4z_D66_r [concept_intro!]

declare c4z_D67_r [concept_intro!]

declare c4z_D68_r [concept_intro!]

declare c4z_D69_r [concept_intro!]

declare c4z_D70_r [concept_intro!]

declare c4z_D71_r [concept_intro!]

declare c4z_D72_r [concept_intro!]

declare c4z_D73_r [concept_intro!]

declare c4z_D74_r [concept_intro!]

declare c4z_D75_r [concept_intro!]

declare c4z_D76_r [concept_intro!]

declare c4z_D77_r [concept_intro!]

declare c4z_D78_r [concept_intro!]

declare c4z_D79_r [concept_intro!]

declare c4z_D80_r [concept_intro!]

declare c4z_D81_r [concept_intro!]

declare c4z_D82_r [concept_intro!]

declare c4z_D83_r [concept_intro!]

declare c4z_D84_r [concept_intro!]

declare c4z_D85_r [concept_intro!]

declare c4z_D86_r [concept_intro!]

declare c4z_D87_r [concept_intro!]

declare c4z_D88_r [concept_intro!]

declare c4z_D89_r [concept_intro!]

declare c4z_D90_r [concept_intro!]

declare c4z_D91_r [concept_intro!]

declare c4z_D92_r [concept_intro!]

declare c4z_D93_r [concept_intro!]

declare c4z_D94_r [concept_intro!]

declare c4z_D95_r [concept_intro!]

declare c4z_D96_r [concept_intro!]

declare c4z_D97_r [concept_intro!]

declare c4z_D98_r [concept_intro!]

declare c4z_r_r [concept_intro!]

declare c4z_r1_r [concept_intro!]

declare c4z_r2_r [concept_intro!]

declare c4z_r3_r [concept_intro!]

declare c4z_r4_r [concept_intro!]

declare c4z_r5_r [concept_intro!]

declare c4z_r6_r [concept_intro!]

declare c4z_r7_r [concept_intro!]

declare c4z_r8_r [concept_intro!]

declare c4z_r9_r [concept_intro!]

declare c4z_r10_r [concept_intro!]

declare c4z_r11_r [concept_intro!]

declare c4z_r12_r [concept_intro!]

declare c4z_r13_r [concept_intro!]

declare c4z_r14_r [concept_intro!]

declare c4z_r15_r [concept_intro!]

declare c4z_r16_r [concept_intro!]

declare c4z_r17_r [concept_intro!]

declare c4z_r18_r [concept_intro!]

declare c4z_r19_r [concept_intro!]

declare c4z_r20_r [concept_intro!]

declare c4z_r21_r [concept_intro!]

declare c4z_r22_r [concept_intro!]

declare c4z_r23_r [concept_intro!]

declare c4z_r24_r [concept_intro!]

declare c4z_r25_r [concept_intro!]

declare c4z_r26_r [concept_intro!]

declare c4z_r27_r [concept_intro!]

declare c4z_r28_r [concept_intro!]

declare c4z_r29_r [concept_intro!]

declare c4z_r30_r [concept_intro!]

declare c4z_r31_r [concept_intro!]

declare c4z_r32_r [concept_intro!]

declare c4z_r33_r [concept_intro!]

declare c4z_r34_r [concept_intro!]

declare c4z_r35_r [concept_intro!]

declare c4z_r36_r [concept_intro!]

declare c4z_r37_r [concept_intro!]

declare c4z_r38_r [concept_intro!]

declare c4z_r39_r [concept_intro!]

declare c4z_r40_r [concept_intro!]

declare c4z_r41_r [concept_intro!]

declare c4z_r42_r [concept_intro!]

declare c4z_r43_r [concept_intro!]

declare c4z_r44_r [concept_intro!]

declare c4z_r45_r [concept_intro!]

declare c4z_r46_r [concept_intro!]

declare c4z_r47_r [concept_intro!]

declare c4z_r48_r [concept_intro!]

declare c4z_r49_r [concept_intro!]

declare c4z_r50_r [concept_intro!]

declare c4z_r51_r [concept_intro!]

declare c4z_r52_r [concept_intro!]

declare c4z_r53_r [concept_intro!]

declare c4z_r54_r [concept_intro!]

declare c4z_r55_r [concept_intro!]

declare c4z_r56_r [concept_intro!]

declare c4z_r57_r [concept_intro!]

declare c4z_r58_r [concept_intro!]

declare c4z_r59_r [concept_intro!]

declare c4z_r60_r [concept_intro!]

declare c4z_r61_r [concept_intro!]

declare c4z_r62_r [concept_intro!]

declare c4z_r63_r [concept_intro!]

declare c4z_r64_r [concept_intro!]

declare c4z_r65_r [concept_intro!]

declare c4z_r66_r [concept_intro!]

declare c4z_r67_r [concept_intro!]

declare c4z_r68_r [concept_intro!]

declare c4z_r69_r [concept_intro!]

declare c4z_r70_r [concept_intro!]

declare c4z_r71_r [concept_intro!]

declare c4z_r72_r [concept_intro!]

declare c4z_r73_r [concept_intro!]

declare c4z_r74_r [concept_intro!]

declare c4z_r75_r [concept_intro!]

declare c4z_r76_r [concept_intro!]

declare c4z_r77_r [concept_intro!]

declare c4z_r78_r [concept_intro!]

declare c4z_r79_ax [concept_intro!]

declare c4z_w_r [concept_intro!]

declare c4z_w1_r [concept_intro!]

declare c4z_w2_r [concept_intro!]

declare c4z_w3_ax [concept_intro!]

declare c4z_z [concept_intro!]

declare c4z_za [simp]

declare c4z_zy [simp]

declare c4z_y_ax [concept_intro!]

axiomatization c4o_a :: "'a tc \<Rightarrow> 'a tc"
  and c4o_b :: "'a tc \<Rightarrow> 'a tc"
  and c4o_c :: "'a tc \<Rightarrow> 'a tc"
  and c4o_d :: "'a tc \<Rightarrow> 'a tc"
  and c4o_e :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r :: "'a tc \<Rightarrow> 'a tc"
  and c4o_w :: "'a tc \<Rightarrow> 'a tc"
  and c4o_d1 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_e1 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D1 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D2 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D3 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D4 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D5 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D6 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D7 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D8 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D9 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D10 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D11 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D12 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D13 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D14 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D15 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D16 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D17 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D18 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D19 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D20 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D21 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D22 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D23 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D24 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D25 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D26 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D27 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D28 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D29 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D30 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D31 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D32 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D33 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D34 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D35 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D36 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D37 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D38 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D39 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D40 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D41 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D42 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D43 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D44 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D45 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D46 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D47 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D48 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D49 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D50 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D51 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D52 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D53 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D54 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D55 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D56 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D57 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D58 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D59 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D60 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D61 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D62 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D63 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D64 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D65 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D66 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D67 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D68 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D69 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D70 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D71 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D72 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D73 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D74 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D75 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D76 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D77 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D78 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D79 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D80 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D81 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D82 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D83 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D84 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D85 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D86 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D87 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D88 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D89 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D90 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D91 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D92 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D93 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D94 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D95 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D96 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D97 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D98 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_D99 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r1 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r2 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r3 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r4 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r5 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r6 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r7 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r8 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r9 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r10 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r11 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r12 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r13 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r14 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r15 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r16 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r17 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r18 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r19 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r20 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r21 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r22 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r23 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r24 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r25 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r26 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r27 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r28 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r29 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r30 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r31 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r32 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r33 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r34 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r35 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r36 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r37 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r38 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r39 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r40 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r41 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r42 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r43 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r44 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r45 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r46 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r47 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r48 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r49 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r50 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r51 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r52 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r53 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r54 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r55 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r56 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r57 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r58 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r59 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r60 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r61 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r62 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r63 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r64 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r65 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r66 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r67 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r68 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r69 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r70 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r71 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r72 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r73 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r74 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r75 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r76 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r77 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r78 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_r79 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_w1 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_w2 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_w3 :: "'a tc \<Rightarrow> 'a tc"
  and c4o_L1 :: "'a tc \<Rightarrow> bool"
  and c4o_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  c4o_crI: "tc (c4o_b x) \<Longrightarrow> tc (c4o_c x) \<Longrightarrow> tc (c4o_a x)"
  and c4o_ringI: "tc (c4o_d x) \<Longrightarrow> tc (c4o_e x) \<Longrightarrow> c4o_L1 x \<Longrightarrow> c4o_L2 x \<Longrightarrow> tc (c4o_b x)"
  and c4o_c_0: "tc (c4o_D x) \<Longrightarrow> tc (c4o_c x)"
  and c4o_r2: "tc (c4o_r x) \<Longrightarrow> tc (c4o_b x)"
  and c4o_crI2: "tc (c4o_b x) \<Longrightarrow> tc (c4o_w x) \<Longrightarrow> tc (c4o_a x)"
  and c4o_d_r: "tc (c4o_d1 x) \<Longrightarrow> tc (c4o_d x)"
  and c4o_d1_ax: "tc (c4o_d1 x)"
  and c4o_e_r: "tc (c4o_e1 x) \<Longrightarrow> tc (c4o_e x)"
  and c4o_e1_ax: "tc (c4o_e1 x)"
  and c4o_D_r: "tc (c4o_D1 x) \<Longrightarrow> tc (c4o_D x)"
  and c4o_D1_r: "tc (c4o_D2 x) \<Longrightarrow> tc (c4o_D1 x)"
  and c4o_D2_r: "tc (c4o_D3 x) \<Longrightarrow> tc (c4o_D2 x)"
  and c4o_D3_r: "tc (c4o_D4 x) \<Longrightarrow> tc (c4o_D3 x)"
  and c4o_D4_r: "tc (c4o_D5 x) \<Longrightarrow> tc (c4o_D4 x)"
  and c4o_D5_r: "tc (c4o_D6 x) \<Longrightarrow> tc (c4o_D5 x)"
  and c4o_D6_r: "tc (c4o_D7 x) \<Longrightarrow> tc (c4o_D6 x)"
  and c4o_D7_r: "tc (c4o_D8 x) \<Longrightarrow> tc (c4o_D7 x)"
  and c4o_D8_r: "tc (c4o_D9 x) \<Longrightarrow> tc (c4o_D8 x)"
  and c4o_D9_r: "tc (c4o_D10 x) \<Longrightarrow> tc (c4o_D9 x)"
  and c4o_D10_r: "tc (c4o_D11 x) \<Longrightarrow> tc (c4o_D10 x)"
  and c4o_D11_r: "tc (c4o_D12 x) \<Longrightarrow> tc (c4o_D11 x)"
  and c4o_D12_r: "tc (c4o_D13 x) \<Longrightarrow> tc (c4o_D12 x)"
  and c4o_D13_r: "tc (c4o_D14 x) \<Longrightarrow> tc (c4o_D13 x)"
  and c4o_D14_r: "tc (c4o_D15 x) \<Longrightarrow> tc (c4o_D14 x)"
  and c4o_D15_r: "tc (c4o_D16 x) \<Longrightarrow> tc (c4o_D15 x)"
  and c4o_D16_r: "tc (c4o_D17 x) \<Longrightarrow> tc (c4o_D16 x)"
  and c4o_D17_r: "tc (c4o_D18 x) \<Longrightarrow> tc (c4o_D17 x)"
  and c4o_D18_r: "tc (c4o_D19 x) \<Longrightarrow> tc (c4o_D18 x)"
  and c4o_D19_r: "tc (c4o_D20 x) \<Longrightarrow> tc (c4o_D19 x)"
  and c4o_D20_r: "tc (c4o_D21 x) \<Longrightarrow> tc (c4o_D20 x)"
  and c4o_D21_r: "tc (c4o_D22 x) \<Longrightarrow> tc (c4o_D21 x)"
  and c4o_D22_r: "tc (c4o_D23 x) \<Longrightarrow> tc (c4o_D22 x)"
  and c4o_D23_r: "tc (c4o_D24 x) \<Longrightarrow> tc (c4o_D23 x)"
  and c4o_D24_r: "tc (c4o_D25 x) \<Longrightarrow> tc (c4o_D24 x)"
  and c4o_D25_r: "tc (c4o_D26 x) \<Longrightarrow> tc (c4o_D25 x)"
  and c4o_D26_r: "tc (c4o_D27 x) \<Longrightarrow> tc (c4o_D26 x)"
  and c4o_D27_r: "tc (c4o_D28 x) \<Longrightarrow> tc (c4o_D27 x)"
  and c4o_D28_r: "tc (c4o_D29 x) \<Longrightarrow> tc (c4o_D28 x)"
  and c4o_D29_r: "tc (c4o_D30 x) \<Longrightarrow> tc (c4o_D29 x)"
  and c4o_D30_r: "tc (c4o_D31 x) \<Longrightarrow> tc (c4o_D30 x)"
  and c4o_D31_r: "tc (c4o_D32 x) \<Longrightarrow> tc (c4o_D31 x)"
  and c4o_D32_r: "tc (c4o_D33 x) \<Longrightarrow> tc (c4o_D32 x)"
  and c4o_D33_r: "tc (c4o_D34 x) \<Longrightarrow> tc (c4o_D33 x)"
  and c4o_D34_r: "tc (c4o_D35 x) \<Longrightarrow> tc (c4o_D34 x)"
  and c4o_D35_r: "tc (c4o_D36 x) \<Longrightarrow> tc (c4o_D35 x)"
  and c4o_D36_r: "tc (c4o_D37 x) \<Longrightarrow> tc (c4o_D36 x)"
  and c4o_D37_r: "tc (c4o_D38 x) \<Longrightarrow> tc (c4o_D37 x)"
  and c4o_D38_r: "tc (c4o_D39 x) \<Longrightarrow> tc (c4o_D38 x)"
  and c4o_D39_r: "tc (c4o_D40 x) \<Longrightarrow> tc (c4o_D39 x)"
  and c4o_D40_r: "tc (c4o_D41 x) \<Longrightarrow> tc (c4o_D40 x)"
  and c4o_D41_r: "tc (c4o_D42 x) \<Longrightarrow> tc (c4o_D41 x)"
  and c4o_D42_r: "tc (c4o_D43 x) \<Longrightarrow> tc (c4o_D42 x)"
  and c4o_D43_r: "tc (c4o_D44 x) \<Longrightarrow> tc (c4o_D43 x)"
  and c4o_D44_r: "tc (c4o_D45 x) \<Longrightarrow> tc (c4o_D44 x)"
  and c4o_D45_r: "tc (c4o_D46 x) \<Longrightarrow> tc (c4o_D45 x)"
  and c4o_D46_r: "tc (c4o_D47 x) \<Longrightarrow> tc (c4o_D46 x)"
  and c4o_D47_r: "tc (c4o_D48 x) \<Longrightarrow> tc (c4o_D47 x)"
  and c4o_D48_r: "tc (c4o_D49 x) \<Longrightarrow> tc (c4o_D48 x)"
  and c4o_D49_r: "tc (c4o_D50 x) \<Longrightarrow> tc (c4o_D49 x)"
  and c4o_D50_r: "tc (c4o_D51 x) \<Longrightarrow> tc (c4o_D50 x)"
  and c4o_D51_r: "tc (c4o_D52 x) \<Longrightarrow> tc (c4o_D51 x)"
  and c4o_D52_r: "tc (c4o_D53 x) \<Longrightarrow> tc (c4o_D52 x)"
  and c4o_D53_r: "tc (c4o_D54 x) \<Longrightarrow> tc (c4o_D53 x)"
  and c4o_D54_r: "tc (c4o_D55 x) \<Longrightarrow> tc (c4o_D54 x)"
  and c4o_D55_r: "tc (c4o_D56 x) \<Longrightarrow> tc (c4o_D55 x)"
  and c4o_D56_r: "tc (c4o_D57 x) \<Longrightarrow> tc (c4o_D56 x)"
  and c4o_D57_r: "tc (c4o_D58 x) \<Longrightarrow> tc (c4o_D57 x)"
  and c4o_D58_r: "tc (c4o_D59 x) \<Longrightarrow> tc (c4o_D58 x)"
  and c4o_D59_r: "tc (c4o_D60 x) \<Longrightarrow> tc (c4o_D59 x)"
  and c4o_D60_r: "tc (c4o_D61 x) \<Longrightarrow> tc (c4o_D60 x)"
  and c4o_D61_r: "tc (c4o_D62 x) \<Longrightarrow> tc (c4o_D61 x)"
  and c4o_D62_r: "tc (c4o_D63 x) \<Longrightarrow> tc (c4o_D62 x)"
  and c4o_D63_r: "tc (c4o_D64 x) \<Longrightarrow> tc (c4o_D63 x)"
  and c4o_D64_r: "tc (c4o_D65 x) \<Longrightarrow> tc (c4o_D64 x)"
  and c4o_D65_r: "tc (c4o_D66 x) \<Longrightarrow> tc (c4o_D65 x)"
  and c4o_D66_r: "tc (c4o_D67 x) \<Longrightarrow> tc (c4o_D66 x)"
  and c4o_D67_r: "tc (c4o_D68 x) \<Longrightarrow> tc (c4o_D67 x)"
  and c4o_D68_r: "tc (c4o_D69 x) \<Longrightarrow> tc (c4o_D68 x)"
  and c4o_D69_r: "tc (c4o_D70 x) \<Longrightarrow> tc (c4o_D69 x)"
  and c4o_D70_r: "tc (c4o_D71 x) \<Longrightarrow> tc (c4o_D70 x)"
  and c4o_D71_r: "tc (c4o_D72 x) \<Longrightarrow> tc (c4o_D71 x)"
  and c4o_D72_r: "tc (c4o_D73 x) \<Longrightarrow> tc (c4o_D72 x)"
  and c4o_D73_r: "tc (c4o_D74 x) \<Longrightarrow> tc (c4o_D73 x)"
  and c4o_D74_r: "tc (c4o_D75 x) \<Longrightarrow> tc (c4o_D74 x)"
  and c4o_D75_r: "tc (c4o_D76 x) \<Longrightarrow> tc (c4o_D75 x)"
  and c4o_D76_r: "tc (c4o_D77 x) \<Longrightarrow> tc (c4o_D76 x)"
  and c4o_D77_r: "tc (c4o_D78 x) \<Longrightarrow> tc (c4o_D77 x)"
  and c4o_D78_r: "tc (c4o_D79 x) \<Longrightarrow> tc (c4o_D78 x)"
  and c4o_D79_r: "tc (c4o_D80 x) \<Longrightarrow> tc (c4o_D79 x)"
  and c4o_D80_r: "tc (c4o_D81 x) \<Longrightarrow> tc (c4o_D80 x)"
  and c4o_D81_r: "tc (c4o_D82 x) \<Longrightarrow> tc (c4o_D81 x)"
  and c4o_D82_r: "tc (c4o_D83 x) \<Longrightarrow> tc (c4o_D82 x)"
  and c4o_D83_r: "tc (c4o_D84 x) \<Longrightarrow> tc (c4o_D83 x)"
  and c4o_D84_r: "tc (c4o_D85 x) \<Longrightarrow> tc (c4o_D84 x)"
  and c4o_D85_r: "tc (c4o_D86 x) \<Longrightarrow> tc (c4o_D85 x)"
  and c4o_D86_r: "tc (c4o_D87 x) \<Longrightarrow> tc (c4o_D86 x)"
  and c4o_D87_r: "tc (c4o_D88 x) \<Longrightarrow> tc (c4o_D87 x)"
  and c4o_D88_r: "tc (c4o_D89 x) \<Longrightarrow> tc (c4o_D88 x)"
  and c4o_D89_r: "tc (c4o_D90 x) \<Longrightarrow> tc (c4o_D89 x)"
  and c4o_D90_r: "tc (c4o_D91 x) \<Longrightarrow> tc (c4o_D90 x)"
  and c4o_D91_r: "tc (c4o_D92 x) \<Longrightarrow> tc (c4o_D91 x)"
  and c4o_D92_r: "tc (c4o_D93 x) \<Longrightarrow> tc (c4o_D92 x)"
  and c4o_D93_r: "tc (c4o_D94 x) \<Longrightarrow> tc (c4o_D93 x)"
  and c4o_D94_r: "tc (c4o_D95 x) \<Longrightarrow> tc (c4o_D94 x)"
  and c4o_D95_r: "tc (c4o_D96 x) \<Longrightarrow> tc (c4o_D95 x)"
  and c4o_D96_r: "tc (c4o_D97 x) \<Longrightarrow> tc (c4o_D96 x)"
  and c4o_D97_r: "tc (c4o_D98 x) \<Longrightarrow> tc (c4o_D97 x)"
  and c4o_D98_r: "tc (c4o_D99 x) \<Longrightarrow> tc (c4o_D98 x)"
  and c4o_r_r: "tc (c4o_r1 x) \<Longrightarrow> tc (c4o_r x)"
  and c4o_r1_r: "tc (c4o_r2 x) \<Longrightarrow> tc (c4o_r1 x)"
  and c4o_r2_r: "tc (c4o_r3 x) \<Longrightarrow> tc (c4o_r2 x)"
  and c4o_r3_r: "tc (c4o_r4 x) \<Longrightarrow> tc (c4o_r3 x)"
  and c4o_r4_r: "tc (c4o_r5 x) \<Longrightarrow> tc (c4o_r4 x)"
  and c4o_r5_r: "tc (c4o_r6 x) \<Longrightarrow> tc (c4o_r5 x)"
  and c4o_r6_r: "tc (c4o_r7 x) \<Longrightarrow> tc (c4o_r6 x)"
  and c4o_r7_r: "tc (c4o_r8 x) \<Longrightarrow> tc (c4o_r7 x)"
  and c4o_r8_r: "tc (c4o_r9 x) \<Longrightarrow> tc (c4o_r8 x)"
  and c4o_r9_r: "tc (c4o_r10 x) \<Longrightarrow> tc (c4o_r9 x)"
  and c4o_r10_r: "tc (c4o_r11 x) \<Longrightarrow> tc (c4o_r10 x)"
  and c4o_r11_r: "tc (c4o_r12 x) \<Longrightarrow> tc (c4o_r11 x)"
  and c4o_r12_r: "tc (c4o_r13 x) \<Longrightarrow> tc (c4o_r12 x)"
  and c4o_r13_r: "tc (c4o_r14 x) \<Longrightarrow> tc (c4o_r13 x)"
  and c4o_r14_r: "tc (c4o_r15 x) \<Longrightarrow> tc (c4o_r14 x)"
  and c4o_r15_r: "tc (c4o_r16 x) \<Longrightarrow> tc (c4o_r15 x)"
  and c4o_r16_r: "tc (c4o_r17 x) \<Longrightarrow> tc (c4o_r16 x)"
  and c4o_r17_r: "tc (c4o_r18 x) \<Longrightarrow> tc (c4o_r17 x)"
  and c4o_r18_r: "tc (c4o_r19 x) \<Longrightarrow> tc (c4o_r18 x)"
  and c4o_r19_r: "tc (c4o_r20 x) \<Longrightarrow> tc (c4o_r19 x)"
  and c4o_r20_r: "tc (c4o_r21 x) \<Longrightarrow> tc (c4o_r20 x)"
  and c4o_r21_r: "tc (c4o_r22 x) \<Longrightarrow> tc (c4o_r21 x)"
  and c4o_r22_r: "tc (c4o_r23 x) \<Longrightarrow> tc (c4o_r22 x)"
  and c4o_r23_r: "tc (c4o_r24 x) \<Longrightarrow> tc (c4o_r23 x)"
  and c4o_r24_r: "tc (c4o_r25 x) \<Longrightarrow> tc (c4o_r24 x)"
  and c4o_r25_r: "tc (c4o_r26 x) \<Longrightarrow> tc (c4o_r25 x)"
  and c4o_r26_r: "tc (c4o_r27 x) \<Longrightarrow> tc (c4o_r26 x)"
  and c4o_r27_r: "tc (c4o_r28 x) \<Longrightarrow> tc (c4o_r27 x)"
  and c4o_r28_r: "tc (c4o_r29 x) \<Longrightarrow> tc (c4o_r28 x)"
  and c4o_r29_r: "tc (c4o_r30 x) \<Longrightarrow> tc (c4o_r29 x)"
  and c4o_r30_r: "tc (c4o_r31 x) \<Longrightarrow> tc (c4o_r30 x)"
  and c4o_r31_r: "tc (c4o_r32 x) \<Longrightarrow> tc (c4o_r31 x)"
  and c4o_r32_r: "tc (c4o_r33 x) \<Longrightarrow> tc (c4o_r32 x)"
  and c4o_r33_r: "tc (c4o_r34 x) \<Longrightarrow> tc (c4o_r33 x)"
  and c4o_r34_r: "tc (c4o_r35 x) \<Longrightarrow> tc (c4o_r34 x)"
  and c4o_r35_r: "tc (c4o_r36 x) \<Longrightarrow> tc (c4o_r35 x)"
  and c4o_r36_r: "tc (c4o_r37 x) \<Longrightarrow> tc (c4o_r36 x)"
  and c4o_r37_r: "tc (c4o_r38 x) \<Longrightarrow> tc (c4o_r37 x)"
  and c4o_r38_r: "tc (c4o_r39 x) \<Longrightarrow> tc (c4o_r38 x)"
  and c4o_r39_r: "tc (c4o_r40 x) \<Longrightarrow> tc (c4o_r39 x)"
  and c4o_r40_r: "tc (c4o_r41 x) \<Longrightarrow> tc (c4o_r40 x)"
  and c4o_r41_r: "tc (c4o_r42 x) \<Longrightarrow> tc (c4o_r41 x)"
  and c4o_r42_r: "tc (c4o_r43 x) \<Longrightarrow> tc (c4o_r42 x)"
  and c4o_r43_r: "tc (c4o_r44 x) \<Longrightarrow> tc (c4o_r43 x)"
  and c4o_r44_r: "tc (c4o_r45 x) \<Longrightarrow> tc (c4o_r44 x)"
  and c4o_r45_r: "tc (c4o_r46 x) \<Longrightarrow> tc (c4o_r45 x)"
  and c4o_r46_r: "tc (c4o_r47 x) \<Longrightarrow> tc (c4o_r46 x)"
  and c4o_r47_r: "tc (c4o_r48 x) \<Longrightarrow> tc (c4o_r47 x)"
  and c4o_r48_r: "tc (c4o_r49 x) \<Longrightarrow> tc (c4o_r48 x)"
  and c4o_r49_r: "tc (c4o_r50 x) \<Longrightarrow> tc (c4o_r49 x)"
  and c4o_r50_r: "tc (c4o_r51 x) \<Longrightarrow> tc (c4o_r50 x)"
  and c4o_r51_r: "tc (c4o_r52 x) \<Longrightarrow> tc (c4o_r51 x)"
  and c4o_r52_r: "tc (c4o_r53 x) \<Longrightarrow> tc (c4o_r52 x)"
  and c4o_r53_r: "tc (c4o_r54 x) \<Longrightarrow> tc (c4o_r53 x)"
  and c4o_r54_r: "tc (c4o_r55 x) \<Longrightarrow> tc (c4o_r54 x)"
  and c4o_r55_r: "tc (c4o_r56 x) \<Longrightarrow> tc (c4o_r55 x)"
  and c4o_r56_r: "tc (c4o_r57 x) \<Longrightarrow> tc (c4o_r56 x)"
  and c4o_r57_r: "tc (c4o_r58 x) \<Longrightarrow> tc (c4o_r57 x)"
  and c4o_r58_r: "tc (c4o_r59 x) \<Longrightarrow> tc (c4o_r58 x)"
  and c4o_r59_r: "tc (c4o_r60 x) \<Longrightarrow> tc (c4o_r59 x)"
  and c4o_r60_r: "tc (c4o_r61 x) \<Longrightarrow> tc (c4o_r60 x)"
  and c4o_r61_r: "tc (c4o_r62 x) \<Longrightarrow> tc (c4o_r61 x)"
  and c4o_r62_r: "tc (c4o_r63 x) \<Longrightarrow> tc (c4o_r62 x)"
  and c4o_r63_r: "tc (c4o_r64 x) \<Longrightarrow> tc (c4o_r63 x)"
  and c4o_r64_r: "tc (c4o_r65 x) \<Longrightarrow> tc (c4o_r64 x)"
  and c4o_r65_r: "tc (c4o_r66 x) \<Longrightarrow> tc (c4o_r65 x)"
  and c4o_r66_r: "tc (c4o_r67 x) \<Longrightarrow> tc (c4o_r66 x)"
  and c4o_r67_r: "tc (c4o_r68 x) \<Longrightarrow> tc (c4o_r67 x)"
  and c4o_r68_r: "tc (c4o_r69 x) \<Longrightarrow> tc (c4o_r68 x)"
  and c4o_r69_r: "tc (c4o_r70 x) \<Longrightarrow> tc (c4o_r69 x)"
  and c4o_r70_r: "tc (c4o_r71 x) \<Longrightarrow> tc (c4o_r70 x)"
  and c4o_r71_r: "tc (c4o_r72 x) \<Longrightarrow> tc (c4o_r71 x)"
  and c4o_r72_r: "tc (c4o_r73 x) \<Longrightarrow> tc (c4o_r72 x)"
  and c4o_r73_r: "tc (c4o_r74 x) \<Longrightarrow> tc (c4o_r73 x)"
  and c4o_r74_r: "tc (c4o_r75 x) \<Longrightarrow> tc (c4o_r74 x)"
  and c4o_r75_r: "tc (c4o_r76 x) \<Longrightarrow> tc (c4o_r75 x)"
  and c4o_r76_r: "tc (c4o_r77 x) \<Longrightarrow> tc (c4o_r76 x)"
  and c4o_r77_r: "tc (c4o_r78 x) \<Longrightarrow> tc (c4o_r77 x)"
  and c4o_r78_r: "tc (c4o_r79 x) \<Longrightarrow> tc (c4o_r78 x)"
  and c4o_r79_ax: "tc (c4o_r79 x)"
  and c4o_w_r: "tc (c4o_w1 x) \<Longrightarrow> tc (c4o_w x)"
  and c4o_w1_r: "tc (c4o_w2 x) \<Longrightarrow> tc (c4o_w1 x)"
  and c4o_w2_r: "tc (c4o_w3 x) \<Longrightarrow> tc (c4o_w2 x)"
  and c4o_w3_ax: "tc (c4o_w3 x)"

declare c4o_crI [concept_intro!]

declare c4o_ringI [concept_intro!]

declare c4o_c_0 [concept_intro!]

declare c4o_r2 [concept_intro!]

declare c4o_crI2 [concept_intro!]

declare c4o_d_r [concept_intro!]

declare c4o_d1_ax [concept_intro!]

declare c4o_e_r [concept_intro!]

declare c4o_e1_ax [concept_intro!]

declare c4o_D_r [concept_intro!]

declare c4o_D1_r [concept_intro!]

declare c4o_D2_r [concept_intro!]

declare c4o_D3_r [concept_intro!]

declare c4o_D4_r [concept_intro!]

declare c4o_D5_r [concept_intro!]

declare c4o_D6_r [concept_intro!]

declare c4o_D7_r [concept_intro!]

declare c4o_D8_r [concept_intro!]

declare c4o_D9_r [concept_intro!]

declare c4o_D10_r [concept_intro!]

declare c4o_D11_r [concept_intro!]

declare c4o_D12_r [concept_intro!]

declare c4o_D13_r [concept_intro!]

declare c4o_D14_r [concept_intro!]

declare c4o_D15_r [concept_intro!]

declare c4o_D16_r [concept_intro!]

declare c4o_D17_r [concept_intro!]

declare c4o_D18_r [concept_intro!]

declare c4o_D19_r [concept_intro!]

declare c4o_D20_r [concept_intro!]

declare c4o_D21_r [concept_intro!]

declare c4o_D22_r [concept_intro!]

declare c4o_D23_r [concept_intro!]

declare c4o_D24_r [concept_intro!]

declare c4o_D25_r [concept_intro!]

declare c4o_D26_r [concept_intro!]

declare c4o_D27_r [concept_intro!]

declare c4o_D28_r [concept_intro!]

declare c4o_D29_r [concept_intro!]

declare c4o_D30_r [concept_intro!]

declare c4o_D31_r [concept_intro!]

declare c4o_D32_r [concept_intro!]

declare c4o_D33_r [concept_intro!]

declare c4o_D34_r [concept_intro!]

declare c4o_D35_r [concept_intro!]

declare c4o_D36_r [concept_intro!]

declare c4o_D37_r [concept_intro!]

declare c4o_D38_r [concept_intro!]

declare c4o_D39_r [concept_intro!]

declare c4o_D40_r [concept_intro!]

declare c4o_D41_r [concept_intro!]

declare c4o_D42_r [concept_intro!]

declare c4o_D43_r [concept_intro!]

declare c4o_D44_r [concept_intro!]

declare c4o_D45_r [concept_intro!]

declare c4o_D46_r [concept_intro!]

declare c4o_D47_r [concept_intro!]

declare c4o_D48_r [concept_intro!]

declare c4o_D49_r [concept_intro!]

declare c4o_D50_r [concept_intro!]

declare c4o_D51_r [concept_intro!]

declare c4o_D52_r [concept_intro!]

declare c4o_D53_r [concept_intro!]

declare c4o_D54_r [concept_intro!]

declare c4o_D55_r [concept_intro!]

declare c4o_D56_r [concept_intro!]

declare c4o_D57_r [concept_intro!]

declare c4o_D58_r [concept_intro!]

declare c4o_D59_r [concept_intro!]

declare c4o_D60_r [concept_intro!]

declare c4o_D61_r [concept_intro!]

declare c4o_D62_r [concept_intro!]

declare c4o_D63_r [concept_intro!]

declare c4o_D64_r [concept_intro!]

declare c4o_D65_r [concept_intro!]

declare c4o_D66_r [concept_intro!]

declare c4o_D67_r [concept_intro!]

declare c4o_D68_r [concept_intro!]

declare c4o_D69_r [concept_intro!]

declare c4o_D70_r [concept_intro!]

declare c4o_D71_r [concept_intro!]

declare c4o_D72_r [concept_intro!]

declare c4o_D73_r [concept_intro!]

declare c4o_D74_r [concept_intro!]

declare c4o_D75_r [concept_intro!]

declare c4o_D76_r [concept_intro!]

declare c4o_D77_r [concept_intro!]

declare c4o_D78_r [concept_intro!]

declare c4o_D79_r [concept_intro!]

declare c4o_D80_r [concept_intro!]

declare c4o_D81_r [concept_intro!]

declare c4o_D82_r [concept_intro!]

declare c4o_D83_r [concept_intro!]

declare c4o_D84_r [concept_intro!]

declare c4o_D85_r [concept_intro!]

declare c4o_D86_r [concept_intro!]

declare c4o_D87_r [concept_intro!]

declare c4o_D88_r [concept_intro!]

declare c4o_D89_r [concept_intro!]

declare c4o_D90_r [concept_intro!]

declare c4o_D91_r [concept_intro!]

declare c4o_D92_r [concept_intro!]

declare c4o_D93_r [concept_intro!]

declare c4o_D94_r [concept_intro!]

declare c4o_D95_r [concept_intro!]

declare c4o_D96_r [concept_intro!]

declare c4o_D97_r [concept_intro!]

declare c4o_D98_r [concept_intro!]

declare c4o_r_r [concept_intro!]

declare c4o_r1_r [concept_intro!]

declare c4o_r2_r [concept_intro!]

declare c4o_r3_r [concept_intro!]

declare c4o_r4_r [concept_intro!]

declare c4o_r5_r [concept_intro!]

declare c4o_r6_r [concept_intro!]

declare c4o_r7_r [concept_intro!]

declare c4o_r8_r [concept_intro!]

declare c4o_r9_r [concept_intro!]

declare c4o_r10_r [concept_intro!]

declare c4o_r11_r [concept_intro!]

declare c4o_r12_r [concept_intro!]

declare c4o_r13_r [concept_intro!]

declare c4o_r14_r [concept_intro!]

declare c4o_r15_r [concept_intro!]

declare c4o_r16_r [concept_intro!]

declare c4o_r17_r [concept_intro!]

declare c4o_r18_r [concept_intro!]

declare c4o_r19_r [concept_intro!]

declare c4o_r20_r [concept_intro!]

declare c4o_r21_r [concept_intro!]

declare c4o_r22_r [concept_intro!]

declare c4o_r23_r [concept_intro!]

declare c4o_r24_r [concept_intro!]

declare c4o_r25_r [concept_intro!]

declare c4o_r26_r [concept_intro!]

declare c4o_r27_r [concept_intro!]

declare c4o_r28_r [concept_intro!]

declare c4o_r29_r [concept_intro!]

declare c4o_r30_r [concept_intro!]

declare c4o_r31_r [concept_intro!]

declare c4o_r32_r [concept_intro!]

declare c4o_r33_r [concept_intro!]

declare c4o_r34_r [concept_intro!]

declare c4o_r35_r [concept_intro!]

declare c4o_r36_r [concept_intro!]

declare c4o_r37_r [concept_intro!]

declare c4o_r38_r [concept_intro!]

declare c4o_r39_r [concept_intro!]

declare c4o_r40_r [concept_intro!]

declare c4o_r41_r [concept_intro!]

declare c4o_r42_r [concept_intro!]

declare c4o_r43_r [concept_intro!]

declare c4o_r44_r [concept_intro!]

declare c4o_r45_r [concept_intro!]

declare c4o_r46_r [concept_intro!]

declare c4o_r47_r [concept_intro!]

declare c4o_r48_r [concept_intro!]

declare c4o_r49_r [concept_intro!]

declare c4o_r50_r [concept_intro!]

declare c4o_r51_r [concept_intro!]

declare c4o_r52_r [concept_intro!]

declare c4o_r53_r [concept_intro!]

declare c4o_r54_r [concept_intro!]

declare c4o_r55_r [concept_intro!]

declare c4o_r56_r [concept_intro!]

declare c4o_r57_r [concept_intro!]

declare c4o_r58_r [concept_intro!]

declare c4o_r59_r [concept_intro!]

declare c4o_r60_r [concept_intro!]

declare c4o_r61_r [concept_intro!]

declare c4o_r62_r [concept_intro!]

declare c4o_r63_r [concept_intro!]

declare c4o_r64_r [concept_intro!]

declare c4o_r65_r [concept_intro!]

declare c4o_r66_r [concept_intro!]

declare c4o_r67_r [concept_intro!]

declare c4o_r68_r [concept_intro!]

declare c4o_r69_r [concept_intro!]

declare c4o_r70_r [concept_intro!]

declare c4o_r71_r [concept_intro!]

declare c4o_r72_r [concept_intro!]

declare c4o_r73_r [concept_intro!]

declare c4o_r74_r [concept_intro!]

declare c4o_r75_r [concept_intro!]

declare c4o_r76_r [concept_intro!]

declare c4o_r77_r [concept_intro!]

declare c4o_r78_r [concept_intro!]

declare c4o_r79_ax [concept_intro!]

declare c4o_w_r [concept_intro!]

declare c4o_w1_r [concept_intro!]

declare c4o_w2_r [concept_intro!]

declare c4o_w3_ax [concept_intro!]

axiomatization v8b_a :: "'a tc \<Rightarrow> 'a tc"
  and v8b_b :: "'a tc \<Rightarrow> 'a tc"
  and v8b_c :: "'a tc \<Rightarrow> 'a tc"
  and v8b_d :: "'a tc \<Rightarrow> 'a tc"
  and v8b_e :: "'a tc \<Rightarrow> 'a tc"
  and v8b_dd :: "'a tc \<Rightarrow> 'a tc"
  and v8b_ee :: "'a tc \<Rightarrow> 'a tc"
  and v8b_cc :: "'a tc \<Rightarrow> 'a tc"
  and v8b_L1 :: "'a tc \<Rightarrow> bool"
  and v8b_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  v8b_crI: "tc (v8b_b x) \<Longrightarrow> tc (v8b_c x) \<Longrightarrow> tc (v8b_a x)"
  and v8b_ringI: "tc (v8b_d x) \<Longrightarrow> tc (v8b_e x) \<Longrightarrow> v8b_L1 x \<Longrightarrow> v8b_L2 x \<Longrightarrow> tc (v8b_b x)"
  and v8b_d_r: "tc (v8b_dd x) \<Longrightarrow> tc (v8b_d x)"
  and v8b_e_r: "tc (v8b_ee x) \<Longrightarrow> tc (v8b_e x)"
  and v8b_c_r: "tc (v8b_cc x) \<Longrightarrow> tc (v8b_c x)"

declare v8b_crI [concept_intro!]

declare v8b_ringI [concept_intro]

declare v8b_d_r [concept_intro!]

declare v8b_e_r [concept_intro!]

declare v8b_c_r [concept_intro!]

axiomatization v17d0_g :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_b :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_d :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_e :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_r :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_s :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_r1 :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_r2 :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_r3 :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_r4 :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_r5 :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_r6 :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_r7 :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_r8 :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_r9 :: "'a tc \<Rightarrow> 'a tc"
  and v17d0_c :: "'a tc \<Rightarrow> bool"
  and v17d0_L1 :: "'a tc \<Rightarrow> bool"
  and v17d0_L2 :: "'a tc \<Rightarrow> bool"
  and v17d0_v :: "'a tc \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  v17d0_gI: "v17d0_c R \<Longrightarrow> v17d0_v R S \<Longrightarrow> tc (v17d0_b S) \<Longrightarrow> tc (v17d0_g R)"
  and v17d0_ringI: "tc (v17d0_d x) \<Longrightarrow> tc (v17d0_e x) \<Longrightarrow> v17d0_L1 x \<Longrightarrow> v17d0_L2 x \<Longrightarrow> tc (v17d0_b x)"
  and v17d0_r2: "tc (v17d0_r x) \<Longrightarrow> tc (v17d0_b x)"
  and v17d0_r_r: "tc (v17d0_r1 x) \<Longrightarrow> tc (v17d0_r x)"
  and v17d0_r1_r: "tc (v17d0_r2 x) \<Longrightarrow> tc (v17d0_r1 x)"
  and v17d0_r2_r: "tc (v17d0_r3 x) \<Longrightarrow> tc (v17d0_r2 x)"
  and v17d0_r3_r: "tc (v17d0_r4 x) \<Longrightarrow> tc (v17d0_r3 x)"
  and v17d0_r4_r: "tc (v17d0_r5 x) \<Longrightarrow> tc (v17d0_r4 x)"
  and v17d0_r5_r: "tc (v17d0_r6 x) \<Longrightarrow> tc (v17d0_r5 x)"
  and v17d0_r6_r: "tc (v17d0_r7 x) \<Longrightarrow> tc (v17d0_r6 x)"
  and v17d0_r7_r: "tc (v17d0_r8 x) \<Longrightarrow> tc (v17d0_r7 x)"
  and v17d0_r8_r: "tc (v17d0_r9 x) \<Longrightarrow> tc (v17d0_r8 x)"

declare v17d0_gI [concept_intro]

declare v17d0_ringI [concept_intro!]

declare v17d0_r2 [concept_intro!]

declare v17d0_r_r [concept_intro!]

declare v17d0_r1_r [concept_intro!]

declare v17d0_r2_r [concept_intro!]

declare v17d0_r3_r [concept_intro!]

declare v17d0_r4_r [concept_intro!]

declare v17d0_r5_r [concept_intro!]

declare v17d0_r6_r [concept_intro!]

declare v17d0_r7_r [concept_intro!]

declare v17d0_r8_r [concept_intro!]

axiomatization v17d1_g :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_b :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_d :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_e :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_r :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_s :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_r1 :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_r2 :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_r3 :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_r4 :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_r5 :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_r6 :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_r7 :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_r8 :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_r9 :: "'a tc \<Rightarrow> 'a tc"
  and v17d1_c :: "'a tc \<Rightarrow> bool"
  and v17d1_L1 :: "'a tc \<Rightarrow> bool"
  and v17d1_L2 :: "'a tc \<Rightarrow> bool"
  and v17d1_v :: "'a tc \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  v17d1_gI: "v17d1_c R \<Longrightarrow> v17d1_v R S \<Longrightarrow> tc (v17d1_b S) \<Longrightarrow> tc (v17d1_g R)"
  and v17d1_ringI: "tc (v17d1_d x) \<Longrightarrow> tc (v17d1_e x) \<Longrightarrow> v17d1_L1 x \<Longrightarrow> v17d1_L2 x \<Longrightarrow> tc (v17d1_b x)"
  and v17d1_r2: "tc (v17d1_r x) \<Longrightarrow> tc (v17d1_b x)"
  and v17d1_r_r: "tc (v17d1_r1 x) \<Longrightarrow> tc (v17d1_r x)"
  and v17d1_r1_r: "tc (v17d1_r2 x) \<Longrightarrow> tc (v17d1_r1 x)"
  and v17d1_r2_r: "tc (v17d1_r3 x) \<Longrightarrow> tc (v17d1_r2 x)"
  and v17d1_r3_r: "tc (v17d1_r4 x) \<Longrightarrow> tc (v17d1_r3 x)"
  and v17d1_r4_r: "tc (v17d1_r5 x) \<Longrightarrow> tc (v17d1_r4 x)"
  and v17d1_r5_r: "tc (v17d1_r6 x) \<Longrightarrow> tc (v17d1_r5 x)"
  and v17d1_r6_r: "tc (v17d1_r7 x) \<Longrightarrow> tc (v17d1_r6 x)"
  and v17d1_r7_r: "tc (v17d1_r8 x) \<Longrightarrow> tc (v17d1_r7 x)"
  and v17d1_r8_r: "tc (v17d1_r9 x) \<Longrightarrow> tc (v17d1_r8 x)"

declare v17d1_gI [concept_intro]

declare v17d1_ringI [concept_intro!]

declare v17d1_r2 [concept_intro!]

declare v17d1_r_r [concept_intro!]

declare v17d1_r1_r [concept_intro!]

declare v17d1_r2_r [concept_intro!]

declare v17d1_r3_r [concept_intro!]

declare v17d1_r4_r [concept_intro!]

declare v17d1_r5_r [concept_intro!]

declare v17d1_r6_r [concept_intro!]

declare v17d1_r7_r [concept_intro!]

declare v17d1_r8_r [concept_intro!]

axiomatization ks_T :: "'a tc \<Rightarrow> 'a tc"
  and ks_r :: "'a tc \<Rightarrow> 'a tc"
  and ks_d :: "'a tc \<Rightarrow> 'a tc"
  and ks_w :: "'a tc \<Rightarrow> 'a tc"
  and ks_q :: "'a tc \<Rightarrow> 'a tc"
  and ks_p :: "'a tc \<Rightarrow> 'a tc"
  and ks_d1 :: "'a tc \<Rightarrow> 'a tc"
  and ks_w1 :: "'a tc \<Rightarrow> 'a tc"
  and ks_w2 :: "'a tc \<Rightarrow> 'a tc"
  and ks_w3 :: "'a tc \<Rightarrow> 'a tc"
  and ks_w4 :: "'a tc \<Rightarrow> 'a tc"
  and ks_w5 :: "'a tc \<Rightarrow> 'a tc"
  and ks_p1 :: "'a tc \<Rightarrow> 'a tc"
  and ks_p2 :: "'a tc \<Rightarrow> 'a tc"
  and ks_p3 :: "'a tc \<Rightarrow> 'a tc"
  and ks_p4 :: "'a tc \<Rightarrow> 'a tc"
  and ks_L1 :: "'a tc \<Rightarrow> bool"

axiomatization where
  ks_rA: "tc (ks_r x) \<Longrightarrow> tc (ks_T x)"
  and ks_ringI: "tc (ks_d x) \<Longrightarrow> ks_L1 x \<Longrightarrow> tc (ks_r x)"
  and ks_rB: "tc (ks_w x) \<Longrightarrow> tc (ks_q x) \<Longrightarrow> tc (ks_T x)"
  and ks_qI: "ks_L1 x \<Longrightarrow> tc (ks_p x) \<Longrightarrow> tc (ks_q x)"
  and ks_d_r: "tc (ks_d1 x) \<Longrightarrow> tc (ks_d x)"
  and ks_w_r: "tc (ks_w1 x) \<Longrightarrow> tc (ks_w x)"
  and ks_w1_r: "tc (ks_w2 x) \<Longrightarrow> tc (ks_w1 x)"
  and ks_w2_r: "tc (ks_w3 x) \<Longrightarrow> tc (ks_w2 x)"
  and ks_w3_r: "tc (ks_w4 x) \<Longrightarrow> tc (ks_w3 x)"
  and ks_w4_r: "tc (ks_w5 x) \<Longrightarrow> tc (ks_w4 x)"
  and ks_p_r: "tc (ks_p1 x) \<Longrightarrow> tc (ks_p x)"
  and ks_p1_r: "tc (ks_p2 x) \<Longrightarrow> tc (ks_p1 x)"
  and ks_p2_r: "tc (ks_p3 x) \<Longrightarrow> tc (ks_p2 x)"
  and ks_p3_r: "tc (ks_p4 x) \<Longrightarrow> tc (ks_p3 x)"

declare ks_rA [concept_intro!]

declare ks_ringI [concept_intro!]

declare ks_rB [concept_intro!]

declare ks_qI [concept_intro!]

declare ks_d_r [concept_intro!]

declare ks_w_r [concept_intro!]

declare ks_w1_r [concept_intro!]

declare ks_w2_r [concept_intro!]

declare ks_w3_r [concept_intro!]

declare ks_w4_r [concept_intro!]

declare ks_p_r [concept_intro!]

declare ks_p1_r [concept_intro!]

declare ks_p2_r [concept_intro!]

declare ks_p3_r [concept_intro!]

axiomatization kh_T :: "'a tc \<Rightarrow> 'a tc"
  and kh_r :: "'a tc \<Rightarrow> 'a tc"
  and kh_d :: "'a tc \<Rightarrow> 'a tc"
  and kh_w :: "'a tc \<Rightarrow> 'a tc"
  and kh_m :: "'a tc \<Rightarrow> 'a tc"
  and kh_k :: "'a tc \<Rightarrow> 'a tc"
  and kh_s :: "'a tc \<Rightarrow> 'a tc"
  and kh_s0 :: "'a tc \<Rightarrow> 'a tc"
  and kh_d1 :: "'a tc \<Rightarrow> 'a tc"
  and kh_w1 :: "'a tc \<Rightarrow> 'a tc"
  and kh_w2 :: "'a tc \<Rightarrow> 'a tc"
  and kh_w3 :: "'a tc \<Rightarrow> 'a tc"
  and kh_w4 :: "'a tc \<Rightarrow> 'a tc"
  and kh_w5 :: "'a tc \<Rightarrow> 'a tc"
  and kh_s01 :: "'a tc \<Rightarrow> 'a tc"
  and kh_s02 :: "'a tc \<Rightarrow> 'a tc"
  and kh_s03 :: "'a tc \<Rightarrow> 'a tc"
  and kh_L1 :: "'a tc \<Rightarrow> bool"
  and kh_L2 :: "'a tc \<Rightarrow> bool"

axiomatization where
  kh_rA: "tc (kh_r x) \<Longrightarrow> tc (kh_T x)"
  and kh_ringI: "tc (kh_d x) \<Longrightarrow> kh_L2 x \<Longrightarrow> kh_L1 x \<Longrightarrow> tc (kh_r x)"
  and kh_rB: "tc (kh_w x) \<Longrightarrow> tc (kh_m x) \<Longrightarrow> tc (kh_T x)"
  and kh_mI: "tc (kh_s x) \<Longrightarrow> tc (kh_k x) \<Longrightarrow> tc (kh_m x)"
  and kh_kI: "tc (kh_s x) \<Longrightarrow> tc (kh_k x)"
  and kh_sI: "kh_L2 x \<Longrightarrow> tc (kh_s0 x) \<Longrightarrow> tc (kh_s x)"
  and kh_d_r: "tc (kh_d1 x) \<Longrightarrow> tc (kh_d x)"
  and kh_w_r: "tc (kh_w1 x) \<Longrightarrow> tc (kh_w x)"
  and kh_w1_r: "tc (kh_w2 x) \<Longrightarrow> tc (kh_w1 x)"
  and kh_w2_r: "tc (kh_w3 x) \<Longrightarrow> tc (kh_w2 x)"
  and kh_w3_r: "tc (kh_w4 x) \<Longrightarrow> tc (kh_w3 x)"
  and kh_w4_r: "tc (kh_w5 x) \<Longrightarrow> tc (kh_w4 x)"
  and kh_s0_r: "tc (kh_s01 x) \<Longrightarrow> tc (kh_s0 x)"
  and kh_s01_r: "tc (kh_s02 x) \<Longrightarrow> tc (kh_s01 x)"
  and kh_s02_r: "tc (kh_s03 x) \<Longrightarrow> tc (kh_s02 x)"

declare kh_rA [concept_intro!]

declare kh_ringI [concept_intro!]

declare kh_rB [concept_intro!]

declare kh_mI [concept_intro!]

declare kh_kI [concept_intro]

declare kh_sI [concept_intro!]

declare kh_d_r [concept_intro!]

declare kh_w_r [concept_intro!]

declare kh_w1_r [concept_intro!]

declare kh_w2_r [concept_intro!]

declare kh_w3_r [concept_intro!]

declare kh_w4_r [concept_intro!]

declare kh_s0_r [concept_intro!]

declare kh_s01_r [concept_intro!]

declare kh_s02_r [concept_intro!]

axiomatization kd_T :: "'a tc \<Rightarrow> 'a tc"
  and kd_r :: "'a tc \<Rightarrow> 'a tc"
  and kd_d :: "'a tc \<Rightarrow> 'a tc"
  and kd_w :: "'a tc \<Rightarrow> 'a tc"
  and kd_x :: "'a tc \<Rightarrow> 'a tc"
  and kd_g :: "'a tc \<Rightarrow> 'a tc"
  and kd_k1 :: "'a tc \<Rightarrow> 'a tc"
  and kd_k2 :: "'a tc \<Rightarrow> 'a tc"
  and kd_m2 :: "'a tc \<Rightarrow> 'a tc"
  and kd_p :: "'a tc \<Rightarrow> 'a tc"
  and kd_d1 :: "'a tc \<Rightarrow> 'a tc"
  and kd_w1 :: "'a tc \<Rightarrow> 'a tc"
  and kd_w2 :: "'a tc \<Rightarrow> 'a tc"
  and kd_w3 :: "'a tc \<Rightarrow> 'a tc"
  and kd_w4 :: "'a tc \<Rightarrow> 'a tc"
  and kd_w5 :: "'a tc \<Rightarrow> 'a tc"
  and kd_p1 :: "'a tc \<Rightarrow> 'a tc"
  and kd_p2 :: "'a tc \<Rightarrow> 'a tc"
  and kd_L1 :: "'a tc \<Rightarrow> bool"

axiomatization where
  kd_rA: "tc (kd_r x) \<Longrightarrow> tc (kd_T x)"
  and kd_ringI: "tc (kd_d x) \<Longrightarrow> kd_L1 x \<Longrightarrow> tc (kd_r x)"
  and kd_rB: "tc (kd_w x) \<Longrightarrow> tc (kd_x x) \<Longrightarrow> tc (kd_T x)"
  and kd_x0: "tc (kd_g x) \<Longrightarrow> tc (kd_x x)"
  and kd_x1: "tc (kd_k1 x) \<Longrightarrow> tc (kd_x x)"
  and kd_k1I: "tc (kd_g x) \<Longrightarrow> tc (kd_k1 x)"
  and kd_x2: "tc (kd_k2 x) \<Longrightarrow> tc (kd_x x)"
  and kd_k2I: "tc (kd_m2 x) \<Longrightarrow> tc (kd_k2 x)"
  and kd_m2I: "tc (kd_g x) \<Longrightarrow> tc (kd_m2 x)"
  and kd_gV: "kd_L1 x \<Longrightarrow> tc (kd_p x) \<Longrightarrow> tc (kd_g x)"
  and kd_d_r: "tc (kd_d1 x) \<Longrightarrow> tc (kd_d x)"
  and kd_w_r: "tc (kd_w1 x) \<Longrightarrow> tc (kd_w x)"
  and kd_w1_r: "tc (kd_w2 x) \<Longrightarrow> tc (kd_w1 x)"
  and kd_w2_r: "tc (kd_w3 x) \<Longrightarrow> tc (kd_w2 x)"
  and kd_w3_r: "tc (kd_w4 x) \<Longrightarrow> tc (kd_w3 x)"
  and kd_w4_r: "tc (kd_w5 x) \<Longrightarrow> tc (kd_w4 x)"
  and kd_p_r: "tc (kd_p1 x) \<Longrightarrow> tc (kd_p x)"
  and kd_p1_r: "tc (kd_p2 x) \<Longrightarrow> tc (kd_p1 x)"

declare kd_rA [concept_intro!]

declare kd_ringI [concept_intro!]

declare kd_rB [concept_intro!]

declare kd_x0 [concept_intro!]

declare kd_x1 [concept_intro!]

declare kd_k1I [concept_intro]

declare kd_x2 [concept_intro!]

declare kd_k2I [concept_intro]

declare kd_m2I [concept_intro]

declare kd_gV [concept_intro!]

declare kd_d_r [concept_intro!]

declare kd_w_r [concept_intro!]

declare kd_w1_r [concept_intro!]

declare kd_w2_r [concept_intro!]

declare kd_w3_r [concept_intro!]

declare kd_w4_r [concept_intro!]

declare kd_p_r [concept_intro!]

declare kd_p1_r [concept_intro!]

axiomatization lo_r :: "'a tc \<Rightarrow> 'a tc"
  and lo_c :: "'a tc \<Rightarrow> 'a tc"
  and lo_d :: "'a tc \<Rightarrow> 'a tc"
  and lo_L :: "'a tc \<Rightarrow> bool"
  and lo_P1 :: "'a tc \<Rightarrow> bool"
  and lo_P2 :: "'a tc \<Rightarrow> bool"
  and lo_P3 :: "'a tc \<Rightarrow> bool"

axiomatization where
  lo_rI: "lo_L x \<Longrightarrow> tc (lo_r x)"
  and lo_cI: "tc (lo_r x) \<Longrightarrow> lo_L x \<Longrightarrow> tc (lo_c x)"
  and lo_dI: "tc (lo_c x) \<Longrightarrow> lo_L x \<Longrightarrow> tc (lo_d x)"
  and lo_s1: "tc (lo_r x) \<Longrightarrow> lo_P1 x"
  and lo_s2: "tc (lo_c x) \<Longrightarrow> lo_P2 x"
  and lo_s3: "tc (lo_d x) \<Longrightarrow> lo_P3 x"

declare lo_rI [concept_intro!]

declare lo_cI [concept_intro!]

declare lo_dI [concept_intro!]

declare lo_s1 [simp]

declare lo_s2 [simp]

declare lo_s3 [simp]

axiomatization lh_r :: "'a tc \<Rightarrow> 'a tc"
  and lh_c :: "'a tc \<Rightarrow> 'a tc"
  and lh_d :: "'a tc \<Rightarrow> 'a tc"
  and lh_L :: "'a tc \<Rightarrow> bool"
  and lh_P1 :: "'a tc \<Rightarrow> bool"
  and lh_P2 :: "'a tc \<Rightarrow> bool"
  and lh_P3 :: "'a tc \<Rightarrow> bool"

axiomatization where
  lh_rI: "lh_L x \<Longrightarrow> tc (lh_r x)"
  and lh_cI: "tc (lh_r x) \<Longrightarrow> lh_L x \<Longrightarrow> tc (lh_c x)"
  and lh_dI: "tc (lh_c x) \<Longrightarrow> lh_L x \<Longrightarrow> tc (lh_d x)"
  and lh_s1: "tc (lh_r x) \<Longrightarrow> lh_P1 x"
  and lh_s2: "tc (lh_c x) \<Longrightarrow> lh_P2 x"
  and lh_s3: "tc (lh_d x) \<Longrightarrow> lh_P3 x"

declare lh_rI [concept_intro!]

declare lh_cI [concept_intro!]

declare lh_dI [concept_intro!]

declare lh_s1 [simp]

declare lh_s2 [simp]

declare lh_s3 [simp]

axiomatization tv4_T :: "'a tc \<Rightarrow> 'a tc"
  and tv4_x :: "'a tc \<Rightarrow> 'a tc"
  and tv4_y :: "'a tc \<Rightarrow> 'a tc"
  and tv4_e :: "'a tc \<Rightarrow> 'a tc"
  and tv4_g :: "'a tc \<Rightarrow> 'a tc"
  and tv4_h :: "'a tc \<Rightarrow> 'a tc"
  and tv4_z :: "'a tc \<Rightarrow> 'a tc"
  and tv4_k :: "'a tc \<Rightarrow> 'a tc"
  and tv4_k1 :: "'a tc \<Rightarrow> 'a tc"
  and tv4_C :: "'a tc \<Rightarrow> bool"

axiomatization where
  tv4_s1: "tc (tv4_x x) \<Longrightarrow> tc (tv4_T x)"
  and tv4_s2: "tc (tv4_y x) \<Longrightarrow> tc (tv4_T x)"
  and tv4_xI: "tv4_C x \<Longrightarrow> tc (tv4_x x)"
  and tv4_vI: "tc (tv4_g x) \<Longrightarrow> tv4_C x \<Longrightarrow> tc (tv4_e x)"
  and tv4_e2: "tc (tv4_h x) \<Longrightarrow> tc (tv4_z x) \<Longrightarrow> tc (tv4_e x)"
  and tv4_hI: "tc (tv4_g x) \<Longrightarrow> tc (tv4_h x)"
  and tv4_gI: "tc (tv4_k x) \<Longrightarrow> tc (tv4_g x)"
  and tv4_kI: "tc (tv4_k1 x) \<Longrightarrow> tc (tv4_k x)"
  and tv4_yI: "tc (tv4_e x) \<Longrightarrow> tc (tv4_y x)"

declare tv4_s1 [concept_intro!]

declare tv4_s2 [concept_intro!]

declare tv4_xI [concept_intro!]

declare tv4_vI [concept_intro!]

declare tv4_e2 [concept_intro!]

declare tv4_hI [concept_intro!]

declare tv4_gI [concept_intro!]

declare tv4_kI [concept_intro!]

declare tv4_yI [concept_intro!]

axiomatization tv5_T :: "'a tc \<Rightarrow> 'a tc"
  and tv5_x :: "'a tc \<Rightarrow> 'a tc"
  and tv5_y :: "'a tc \<Rightarrow> 'a tc"
  and tv5_e :: "'a tc \<Rightarrow> 'a tc"
  and tv5_g :: "'a tc \<Rightarrow> 'a tc"
  and tv5_h :: "'a tc \<Rightarrow> 'a tc"
  and tv5_z :: "'a tc \<Rightarrow> 'a tc"
  and tv5_k :: "'a tc \<Rightarrow> 'a tc"
  and tv5_k1 :: "'a tc \<Rightarrow> 'a tc"
  and tv5_y1 :: "'a tc \<Rightarrow> 'a tc"
  and tv5_C :: "'a tc \<Rightarrow> bool"

axiomatization where
  tv5_s1: "tc (tv5_x x) \<Longrightarrow> tc (tv5_T x)"
  and tv5_s2: "tc (tv5_y x) \<Longrightarrow> tc (tv5_T x)"
  and tv5_xI: "tv5_C x \<Longrightarrow> tc (tv5_x x)"
  and tv5_vI: "tc (tv5_g x) \<Longrightarrow> tv5_C x \<Longrightarrow> tc (tv5_e x)"
  and tv5_e2: "tc (tv5_h x) \<Longrightarrow> tc (tv5_z x) \<Longrightarrow> tc (tv5_e x)"
  and tv5_hI: "tc (tv5_g x) \<Longrightarrow> tc (tv5_h x)"
  and tv5_gI: "tc (tv5_k x) \<Longrightarrow> tc (tv5_g x)"
  and tv5_kI: "tc (tv5_k1 x) \<Longrightarrow> tc (tv5_k x)"
  and tv5_yI: "tc (tv5_y1 x) \<Longrightarrow> tc (tv5_y x)"
  and tv5_y1I: "tc (tv5_e x) \<Longrightarrow> tc (tv5_y1 x)"

declare tv5_s1 [concept_intro!]

declare tv5_s2 [concept_intro!]

declare tv5_xI [concept_intro!]

declare tv5_vI [concept_intro!]

declare tv5_e2 [concept_intro!]

declare tv5_hI [concept_intro!]

declare tv5_gI [concept_intro!]

declare tv5_kI [concept_intro!]

declare tv5_yI [concept_intro!]

declare tv5_y1I [concept_intro!]

ML \<open>
  val _ = Toy.start \<^theory>;

  (*laws hold, (D) provable.  The toy's own expectation: proved x3; closings 2 held (match / done /
    top).  Measured: at the match proved, 5 goals, closings 2 held, 0 open; tried at the Done
    proved, 5 goals, closings 2 held, 0 open; in one search without the memo used at the match
    proved, 5 goals, closings 2 held, 0 open.  No mutation of the kernel in the survey changes it:
    it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "v1"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v1_dd T)", "tc (v1_ee T)", "tc (v1_cc T)", "v1_L1 T", "v1_L2 T"],
         concl = "tc (v1_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 5; steps 0; closings 2 held, 0 open; searches 1"]);

  (*(D) fails, laws hold.  The toy's own expectation: fails x3; closings at_match 2, lazy 2, single
    0.  Measured: at the match failed, 6 goals, closings 2 held, 0 open; tried at the Done failed, 6
    goals, closings 2 held, 0 open; in one search without the memo used at the match failed, 6
    goals, closings 0 held, 0 open.  No mutation of the kernel in the survey changes it: it pins the
    package's outcome.*)

  val _ =
    Toy.check \<^theory> "v2"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v2_dd T)", "tc (v2_ee T)", "v2_L1 T", "v2_L2 T"],
         concl = "tc (v2_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 6; steps 0; closings 0 held, 0 open; searches 1"]);

  (*(D) fails, L1 open.  The toy's own expectation: fails x3; closings at_match 1, lazy 1, single 0.
    Measured: at the match failed, 2 goals, closings 0 held, 1 open; tried at the Done failed, 4
    goals, closings 0 held, 1 open; in one search without the memo used at the match failed, 6
    goals, closings 0 held, 0 open.  No mutation of the kernel in the survey changes it: it pins the
    package's outcome.*)

  val _ =
    Toy.check \<^theory> "v3"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v3_dd T)", "tc (v3_ee T)", "v3_L2 T"],
         concl = "tc (v3_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 6; steps 0; closings 0 held, 0 open; searches 1"]);

  (*L1 open, (D) provable, no other rule for (R).  The toy's own expectation: fails x3; closings 1
    each; goals at_match < lazy < single (P, then R).  Measured: at the match failed, 2 goals,
    closings 0 held, 1 open; tried at the Done failed, 4 goals, closings 0 held, 1 open; in one
    search without the memo used at the match failed, 5 goals, closings 0 held, 1 open.  No mutation
    of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "v4"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v4_dd T)", "tc (v4_ee T)", "tc (v4_cc T)", "v4_L2 T"],
         concl = "tc (v4_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 5; steps 0; closings 0 held, 1 open; searches 1"]);

  (*V4 plus r2.  The toy's own expectation: proved x3; closings 1 open each.  Measured: at the match
    proved, 6 goals, closings 0 held, 1 open; tried at the Done proved, 8 goals, closings 0 held, 1
    open; in one search without the memo used at the match proved, 8 goals, closings 0 held, 1 open.
    No mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "v5"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v5_dd T)", "tc (v5_ee T)", "tc (v5_cc T)", "v5_L2 T", "tc (v5_rr T)"],
         concl = "tc (v5_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 8; steps 0; closings 0 held, 1 open; searches 1"]);

  (*crI2 too; (D) and W fail; laws hold.  The toy's own expectation: fails x3; closings at_match 2,
    lazy 2, single 0.  Measured: at the match failed, 8 goals, closings 2 held, 0 open; tried at the
    Done failed, 8 goals, closings 2 held, 0 open; in one search without the memo used at the match
    failed, 8 goals, closings 0 held, 0 open.  No mutation of the kernel in the survey changes it:
    it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "v6"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v6_dd T)", "tc (v6_ee T)", "v6_L1 T", "v6_L2 T"],
         concl = "tc (v6_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 8; steps 0; closings 0 held, 0 open; searches 1"]);

  (*(R) is the top goal of a search inside the closing of Q t.  The toy's own expectation: proved
    x3; closings equal across positions.  Measured: at the match proved, 4 goals, closings 3 held, 0
    open; tried at the Done proved, 4 goals, closings 3 held, 0 open; in one search without the memo
    used at the match proved, 4 goals, closings 3 held, 0 open.  No mutation of the kernel in the
    survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "v7"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v7_dd T)", "tc (v7_ee T)", "tc (v7_cc T)", "v7_L1 T", "v7_L2 T"],
         concl = "tc (v7_k T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 4; steps 1; closings 3 held, 0 open; searches 2"]);

  (*concept_fact, (D) fails, laws hold.  The toy's own expectation: fails x3; closings 2 held each
    (lazy: done, single: may_leave).  Measured: at the match failed, 6 goals, closings 2 held, 0
    open; tried at the Done failed, 6 goals, closings 2 held, 0 open; in one search without the memo
    used at the match failed, 6 goals, closings 2 held, 0 open.  No mutation of the kernel in the
    survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "v8"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v8_dd T)", "tc (v8_ee T)", "v8_L1 T", "v8_L2 T"],
         concl = "tc (v8_a T)", method = "concept_fact", config = []}
        cache)
      (SOME
        ["failed; goals 6; steps 0; closings 2 held, 0 open; searches 1"]);

  (*concept_fact, L1 open, (D) provable, ringI unsafe.  The toy's own expectation: the same result
    x3: tc (a T) at distance 1 leaving L1 T (L2 holds); closings 1 open at the step plus those at
    the end.  Measured: at the match left 1, 5 goals, closings 1 held, 1 open; tried at the Done
    left 1, 5 goals, closings 1 held, 2 open; in one search without the memo used at the match left
    1, 5 goals, closings 1 held, 1 open.  No mutation of the kernel in the survey changes it: it
    pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "v9"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v9_dd T)", "tc (v9_ee T)", "tc (v9_cc T)", "v9_L2 T"],
         concl = "tc (v9_a T)", method = "concept_fact", config = []}
        cache)
      (SOME
        ["left 1: v9_L1 T; goals 5; steps 0; closings 1 held, 1 open; searches 1"]);

  (*as V5, (D) only by cmI from (R).  The toy's own expectation: proved x3; closings 1 open each.
    Measured: at the match proved, 7 goals, closings 0 held, 1 open; tried at the Done proved, 9
    goals, closings 0 held, 1 open; in one search without the memo used at the match proved, 9
    goals, closings 0 held, 1 open.  No mutation of the kernel in the survey changes it: it pins the
    package's outcome.*)

  val _ =
    Toy.check \<^theory> "v10"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v10_dd T)", "tc (v10_ee T)", "v10_L2 T", "tc (v10_rr T)"],
         concl = "tc (v10_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 9; steps 0; closings 0 held, 1 open; searches 1"]);

  (*top (D); cmI then cmI2.  The toy's own expectation: proved x3; closings 1 open each.  Measured:
    at the match proved, 3 goals, closings 0 held, 1 open; tried at the Done proved, 4 goals,
    closings 0 held, 0 open; in one search without the memo used at the match proved, 4 goals,
    closings 0 held, 0 open.  No mutation of the kernel in the survey changes it: it pins the
    package's outcome.*)

  val _ =
    Toy.check \<^theory> "v11"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v11_dd T)", "tc (v11_ee T)", "v11_L2 T", "tc (v11_ww T)"],
         concl = "tc (v11_c T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 4; steps 0; closings 0 held, 0 open; searches 1"]);

  (*attack 1 F1.  The toy's own expectation: proved x3 through crG; closings 2 open each (L1, K).
    Measured: at the match proved, 7 goals, closings 0 held, 2 open; tried at the Done proved, 9
    goals, closings 0 held, 1 open; in one search without the memo used at the match proved, 10
    goals, closings 0 held, 2 open.  No mutation of the kernel in the survey changes it: it pins the
    package's outcome.  Now 1 open: K is tried for the branch of crG at the top goal's Done and
    v12_d T taken back; once that is solved again by gV, this branch goes first and proves the
    goal, and the branch of crI, which would try L1, does not come to the top goal's Done.*)

  val _ =
    Toy.check \<^theory> "v12"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v12_ee T)", "tc (v12_cc T)", "v12_L2 T", "tc (v12_w3 T)", "tc (v12_gg T)"],
         concl = "tc (v12_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 10; steps 0; closings 0 held, 1 open; searches 1"]);

  (*attack 2 Finding 1, without serving at least as deep.  The toy's own expectation: proved x3;
    closings at_match 1, lazy 1, single 2 (ringI entered again at the second distance).  Measured:
    at the match proved, 7 goals, closings 0 held, 1 open; tried at the Done proved, 9 goals,
    closings 0 held, 1 open; in one search without the memo used at the match proved, 10 goals,
    closings 0 held, 1 open.  With one entry for all distances: 9 goals, as ringI is not entered
    again.*)

  val _ =
    Toy.check \<^theory> "v13"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v13_dd T)", "tc (v13_ee T)", "v13_L2 T", "tc (v13_rr T)"],
         concl = "tc (v13_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 9; steps 0; closings 0 held, 1 open; searches 1"]);

  (*attack 1 F3(b).  The toy's own expectation: proved x3; closings at_match 2, lazy 2, single 4
    (served refuses a provisional entry).  Measured: at the match proved, 6 goals, closings 2 held,
    0 open; tried at the Done proved, 6 goals, closings 2 held, 0 open; in one search without the
    memo used at the match proved, 8 goals, closings 4 held, 0 open.  Catches: a provisional entry
    published.*)

  val _ =
    Toy.check \<^theory> "v14"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v14_dd T)", "tc (v14_ee T)", "v14_L1 T", "v14_L2 T"],
         concl = "tc (v14_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 8; steps 0; closings 4 held, 0 open; searches 1"]);

  (*attack 2 Finding 3.  The toy's own expectation: fails x3; closings 1 open each; goals single >
    lazy.  Measured: at the match failed, 3 goals, closings 0 held, 1 open; tried at the Done
    failed, 5 goals, closings 0 held, 1 open; in one search without the memo used at the match
    failed, 7 goals, closings 0 held, 1 open.  No mutation of the kernel in the survey changes it:
    it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "v15"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v15_dd T)", "tc (v15_ee T)", "tc (v15_cc T)", "v15_L2 T", "tc (v15_w2 T)"],
         concl = "tc (v15_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 7; steps 0; closings 0 held, 1 open; searches 1"]);

  (*five void rules for (R).  The toy's own expectation: fails x3; closings 5 open each; goals
    at_match about 0 below (R), lazy about 100, single about 130.  Measured: at the match failed, 2
    goals, closings 0 held, 5 open; tried at the Done failed, 102 goals, closings 0 held, 5 open; in
    one search without the memo used at the match failed, 133 goals, closings 0 held, 5 open.  No
    mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "x"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (x_P1_20 T)", "tc (x_P2_20 T)", "tc (x_P3_20 T)", "tc (x_P4_20 T)",
          "tc (x_P5_20 T)", "tc (x_D30 T)"],
         concl = "tc (x_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 133; steps 0; closings 0 held, 5 open; searches 1"]);

  (*F 3.6: a take-back must reach the solutions resting on it.  The toy's own expectation: proved x3
    (through crX).  Measured: at the match proved, 5 goals, closings 0 held, 1 open; tried at the
    Done proved, 5 goals, closings 0 held, 0 open; in one search without the memo used at the match
    proved, 5 goals, closings 0 held, 0 open.  No mutation of the kernel in the survey changes it:
    it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "di"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (di_dd T)", "tc (di_ee T)", "tc (di_cc T)", "di_L2 T", "tc (di_uu T)",
          "tc (di_XX T)"],
         concl = "tc (di_D T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 5; steps 0; closings 0 held, 0 open; searches 1"]);

  (*F finding 1.  The toy's own expectation: proved x3.  Measured: at the match proved, 8 goals,
    closings 2 held, 0 open; tried at the Done proved, 8 goals, closings 2 held, 0 open; in one
    search without the memo used at the match proved, 11 goals, closings 2 held, 0 open.  With one
    entry for all distances: 8 goals.*)

  val _ =
    Toy.check \<^theory> "f1"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (f1_dd T)", "tc (f1_ee T)", "f1_L1 T", "f1_L2 T"],
         concl = "tc (f1_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 8; steps 0; closings 2 held, 0 open; searches 1"]);

  (*F finding 2.  The toy's own expectation: proved x3 (through crI2).  Measured: at the match
    proved, 9 goals, closings 0 held, 1 open; tried at the Done proved, 11 goals, closings 0 held, 1
    open; in one search without the memo used at the match proved, 11 goals, closings 0 held, 1
    open.  No mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "f2"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (f2_dd T)", "tc (f2_ee T)", "f2_L2 T", "tc (f2_rr T)", "tc (f2_ww T)"],
         concl = "tc (f2_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 11; steps 0; closings 0 held, 1 open; searches 1"]);

  (*F finding 4.  The toy's own expectation: proved x3; single tells about twice the goals of (P1)
    and (P2).  Measured: at the match proved, 7 goals, closings 3 held, 0 open; tried at the Done
    proved, 7 goals, closings 3 held, 0 open; in one search without the memo used at the match
    proved, 9 goals, closings 3 held, 0 open.  With one entry for all distances: 7 goals.*)

  val _ =
    Toy.check \<^theory> "sd"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (sd_dd T)", "tc (sd_ee T)", "sd_L1 T", "sd_L2 T", "sd_M T"],
         concl = "tc (sd_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 7; steps 0; closings 3 held, 0 open; searches 1"]);

  (*rquot chain, depth 1, only the outermost condition open.  The toy's own expectation: simp: fails
    x3; closings at_match 1, lazy 1, single 1.  Measured: at the match failed, 1 goal, closings 0
    held, 1 open; tried at the Done failed, 1 goal, closings 0 held, 1 open; in one search without
    the memo used at the match failed, 1 goal, closings 0 held, 1 open.  No mutation of the kernel
    in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq1os"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq1os" 1 "outer" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "simp", config = []}))
        cache)
      (SOME
        ["failed; goals 1; steps 0; closings 0 held, 1 open; searches 1"]);

  (*rquot chain, depth 1, only the outermost condition open.  The toy's own expectation:
    concept_fact: the same result x3, leaving the open condition.  Measured: at the match left 1, 1
    goal, closings 0 held, 1 open; tried at the Done left 1, 1 goal, closings 0 held, 2 open; in one
    search without the memo used at the match left 1, 1 goal, closings 0 held, 1 open.  No mutation
    of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq1of"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq1of" 1 "outer" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "concept_fact", config = []}))
        cache)
      (SOME
        ["left 1: rq1of_id i1 T; goals 1; steps 0; closings 0 held, 1 open; searches 1"]);

  (*rquot chain, depth 1, only the innermost condition open.  The toy's own expectation: simp: fails
    x3; closings at_match 1, lazy 1, single 1.  Measured: at the match failed, 1 goal, closings 0
    held, 1 open; tried at the Done failed, 1 goal, closings 0 held, 1 open; in one search without
    the memo used at the match failed, 1 goal, closings 0 held, 1 open.  No mutation of the kernel
    in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq1is"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq1is" 1 "inner" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "simp", config = []}))
        cache)
      (SOME
        ["failed; goals 1; steps 0; closings 0 held, 1 open; searches 1"]);

  (*rquot chain, depth 1, only the innermost condition open.  The toy's own expectation:
    concept_fact: the same result x3, leaving the open condition.  Measured: at the match left 1, 1
    goal, closings 0 held, 1 open; tried at the Done left 1, 1 goal, closings 0 held, 2 open; in one
    search without the memo used at the match left 1, 1 goal, closings 0 held, 1 open.  No mutation
    of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq1if"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq1if" 1 "inner" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "concept_fact", config = []}))
        cache)
      (SOME
        ["left 1: rq1if_id i1 T; goals 1; steps 0; closings 0 held, 1 open; searches 1"]);

  (*rquot chain, depth 3, only the outermost condition open.  The toy's own expectation: simp: fails
    x3; closings at_match 1, lazy 3, single 1.  Measured: at the match failed, 1 goal, closings 0
    held, 1 open; tried at the Done failed, 3 goals, closings 2 held, 1 open; in one search without
    the memo used at the match failed, 3 goals, closings 0 held, 1 open.  No mutation of the kernel
    in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq3os"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq3os" 3 "outer" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "simp", config = []}))
        cache)
      (SOME
        ["failed; goals 3; steps 0; closings 0 held, 1 open; searches 1"]);

  (*rquot chain, depth 3, only the outermost condition open.  The toy's own expectation:
    concept_fact: the same result x3, leaving the open condition.  Measured: at the match left 1, 3
    goals, closings 2 held, 1 open; tried at the Done left 1, 3 goals, closings 2 held, 2 open; in
    one search without the memo used at the match left 1, 3 goals, closings 2 held, 1 open.  No
    mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq3of"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq3of" 3 "outer" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "concept_fact", config = []}))
        cache)
      (SOME
        ["left 1: rq3of_id i3 (rq3of_rq (rq3of_rq T i1) i2); goals 3; steps 0; closings 2" ^
          " held, 1 open; searches 1"]);

  (*rquot chain, depth 3, only the innermost condition open.  The toy's own expectation: simp: fails
    x3; closings at_match 3, lazy 1, single 3.  Measured: at the match failed, 3 goals, closings 2
    held, 1 open; tried at the Done failed, 3 goals, closings 0 held, 1 open; in one search without
    the memo used at the match failed, 3 goals, closings 2 held, 1 open.  Catches: a take-back that
    stops at its root; the entries closed checked before the own trying.*)

  val _ =
    Toy.check \<^theory> "rq3is"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq3is" 3 "inner" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "simp", config = []}))
        cache)
      (SOME
        ["failed; goals 3; steps 0; closings 2 held, 1 open; searches 1"]);

  (*rquot chain, depth 3, only the innermost condition open.  The toy's own expectation:
    concept_fact: the same result x3, leaving the open condition.  Measured: at the match left 1, 3
    goals, closings 2 held, 1 open; tried at the Done left 1, 3 goals, closings 2 held, 2 open; in
    one search without the memo used at the match left 1, 3 goals, closings 2 held, 1 open.  No
    mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq3if"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq3if" 3 "inner" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "concept_fact", config = []}))
        cache)
      (SOME
        ["left 1: rq3if_id i1 T; goals 3; steps 0; closings 2 held, 1 open; searches 1"]);

  (*rquot chain, depth 10, only the outermost condition open.  The toy's own expectation: simp:
    fails x3; closings at_match 1, lazy 10, single 1.  Measured: at the match failed, 1 goal,
    closings 0 held, 1 open; tried at the Done failed, 10 goals, closings 9 held, 1 open; in one
    search without the memo used at the match failed, 10 goals, closings 0 held, 1 open.  No
    mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq10os"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq10os" 10 "outer" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "simp", config = []}))
        cache)
      (SOME
        ["failed; goals 10; steps 0; closings 0 held, 1 open; searches 1"]);

  (*rquot chain, depth 10, only the outermost condition open.  The toy's own expectation:
    concept_fact: the same result x3, leaving the open condition.  Measured: at the match left 1, 10
    goals, closings 9 held, 1 open; tried at the Done left 1, 10 goals, closings 9 held, 2 open; in
    one search without the memo used at the match left 1, 10 goals, closings 9 held, 1 open.  No
    mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq10of"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq10of" 10 "outer" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "concept_fact", config = []}))
        cache)
      (SOME
        ["left 1: rq10of_id i10 (rq10of_rq (rq10of_rq (rq10of_rq (rq10of_rq (rq10of_rq" ^
          " (rq10of_rq (rq10of_rq (rq10of_rq (rq10of_rq T i1) i2) i3) i4) i5) i6) i7) i8) i9);" ^
          " goals 10; steps 0; closings 9 held, 1 open; searches 1"]);

  (*rquot chain, depth 10, only the innermost condition open.  The toy's own expectation: simp:
    fails x3; closings at_match 10, lazy 1, single 10.  Measured: at the match failed, 10 goals,
    closings 9 held, 1 open; tried at the Done failed, 10 goals, closings 0 held, 1 open; in one
    search without the memo used at the match failed, 10 goals, closings 9 held, 1 open.  Catches: a
    take-back that stops at its root; the entries closed checked before the own trying.*)

  val _ =
    Toy.check \<^theory> "rq10is"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq10is" 10 "inner" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "simp", config = []}))
        cache)
      (SOME
        ["failed; goals 10; steps 0; closings 9 held, 1 open; searches 1"]);

  (*rquot chain, depth 10, only the innermost condition open.  The toy's own expectation:
    concept_fact: the same result x3, leaving the open condition.  Measured: at the match left 1, 10
    goals, closings 9 held, 1 open; tried at the Done left 1, 10 goals, closings 9 held, 2 open; in
    one search without the memo used at the match left 1, 10 goals, closings 9 held, 1 open.  No
    mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq10if"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq10if" 10 "inner" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "concept_fact", config = []}))
        cache)
      (SOME
        ["left 1: rq10if_id i1 T; goals 10; steps 0; closings 9 held, 1 open; searches 1"]);

  (*rquot chain, depth 30, only the outermost condition open.  The toy's own expectation: simp:
    fails x3; closings at_match 1, lazy 30, single 1.  Measured: at the match failed, 1 goal,
    closings 0 held, 1 open; tried at the Done failed, 30 goals, closings 29 held, 1 open; in one
    search without the memo used at the match failed, 30 goals, closings 0 held, 1 open.  No
    mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq30os"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq30os" 30 "outer" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "simp", config = []}))
        cache)
      (SOME
        ["failed; goals 30; steps 0; closings 0 held, 1 open; searches 1"]);

  (*rquot chain, depth 30, only the outermost condition open.  The toy's own expectation:
    concept_fact: the same result x3, leaving the open condition.  Measured: at the match left 1, 30
    goals, closings 29 held, 1 open; tried at the Done left 1, 30 goals, closings 29 held, 2 open;
    in one search without the memo used at the match left 1, 30 goals, closings 29 held, 1 open.  No
    mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq30of"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq30of" 30 "outer" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "concept_fact", config = []}))
        cache)
      (SOME
        ["left 1: rq30of_id i30 (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq" ^
          " (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq" ^
          " (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq" ^
          " (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq (rq30of_rq" ^
          " (rq30of_rq (rq30of_rq (rq30of_rq T i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11)" ^
          " i12) i13) i14) i15) i16) i17) i18) i19) i20) i21) i22) i23) i24) i25) i26) i27)" ^
          " i28) i29); goals 30; steps 0; closings 29 held, 1 open; searches 1"]);

  (*rquot chain, depth 30, only the innermost condition open.  The toy's own expectation: simp:
    fails x3; closings at_match 30, lazy 1, single 30.  Measured: at the match failed, 30 goals,
    closings 29 held, 1 open; tried at the Done failed, 30 goals, closings 0 held, 1 open; in one
    search without the memo used at the match failed, 30 goals, closings 29 held, 1 open.  Catches:
    a take-back that stops at its root; the entries closed checked before the own trying.*)

  val _ =
    Toy.check \<^theory> "rq30is"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq30is" 30 "inner" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "simp", config = []}))
        cache)
      (SOME
        ["failed; goals 30; steps 0; closings 29 held, 1 open; searches 1"]);

  (*rquot chain, depth 30, only the innermost condition open.  The toy's own expectation:
    concept_fact: the same result x3, leaving the open condition.  Measured: at the match left 1, 30
    goals, closings 29 held, 1 open; tried at the Done left 1, 30 goals, closings 29 held, 2 open;
    in one search without the memo used at the match left 1, 30 goals, closings 29 held, 1 open.  No
    mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "rq30if"
      (fn cache => Toy.run \<^theory>
        (Toy.chain "rq30if" 30 "inner" |> (fn {facts, concl} =>
          {facts = facts, concl = concl, method = "concept_fact", config = []}))
        cache)
      (SOME
        ["left 1: rq30if_id i1 T; goals 30; steps 0; closings 29 held, 1 open; searches 1"]);

  (*JR 7 O1.  The toy's own expectation: proved at_match and lazy; lost at single (the closing's
    goal bound).  Measured: at the match proved, 4 goals, closings 1 held, 1 open; tried at the Done
    proved, 6 goals, closings 1 held, 1 open; in one search without the memo used at the match
    failed, 42 goals, closings 0 held, 1 open.  No mutation of the kernel in the survey changes it:
    it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "o1"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (o1_dd T)", "tc (o1_ee T)", "o1_L2 T", "tc (o1_ww T)", "tc (o1_D60 T)"],
         concl = "tc (o1_o T)",
         method = "simp", config = [("concept_fact_condition_solver_goal_limit", 40)]}
        cache)
      (SOME
        ["failed; goals 42; steps 0; closings 0 held, 1 open; searches 2"]);

  (*FJ 4.4.  The toy's own expectation: proved at_match; lost at lazy and single (the closing's goal
    bound).  Measured: at the match proved, 2 goals, closings 1 held, 2 open; tried at the Done
    failed, 42 goals, closings 0 held, 1 open; in one search without the memo used at the match
    failed, 42 goals, closings 0 held, 1 open.  No mutation of the kernel in the survey changes it:
    it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "fj"
      (fn cache => Toy.run \<^theory>
        {facts = ["fj_p T"],
         concl = "tc (fj_mon T)",
         method = "simp", config = [("concept_fact_condition_solver_goal_limit", 40)]}
        cache)
      (SOME
        ["failed; goals 42; steps 0; closings 0 held, 1 open; searches 2"]);

  (*A1 1.3: finding 1's example at the depth bound.  The toy's own expectation: proved at_match and
    lazy; lost at single.  Measured: at the match proved, 8 goals, closings 2 held, 0 open; tried at
    the Done proved, 8 goals, closings 2 held, 0 open; in one search without the memo used at the
    match failed, 8 goals, closings 0 held, 0 open.  With one entry for all distances: proved, as
    the provisional entry of tc (a13_b T), whose steps are made at the depth 1, serves the branch
    through a13_v, which asks for the goal at the depth 4.*)

  val _ =
    Toy.check \<^theory> "a13"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (a13_dd T)", "tc (a13_ee T)", "a13_L1 T", "a13_L2 T"],
         concl = "tc (a13_a T)",
         method = "simp", config = [("concept_fact_max_search_distance", 4)]}
        cache)
      (SOME
        ["proved; goals 8; steps 0; closings 2 held, 0 open; searches 1"]);

  (*JR 4.2's depth example.  The toy's own expectation: proved x3 (through hJ and r2).  Measured: at
    the match proved, 14 goals, closings 0 held, 1 open; tried at the Done proved, 14 goals,
    closings 0 held, 2 open; in one search without the memo used at the match proved, 14 goals,
    closings 0 held, 1 open.  With one entry for all distances: failed, 13 goals, as the steps of
    tc (jr_b T) are made at the depth 9, below jr_k4, where the bound refuses that of jr_r2, and
    the branch through jr_s6, which asks for the goal at the depth 7, waits in that entry.  The
    bound 10 does not refuse the step of jr_r2.*)

  val _ =
    [("jr", 8, "failed"), ("jr-9", 9, "failed"), ("jr-10", 10, "proved")]
    |> List.app (fn (name, bound, result) =>
      Toy.check \<^theory> name
        (fn cache => Toy.run \<^theory>
          {facts = ["tc (jr_d T)", "tc (jr_e T)", "jr_L2 T", "tc (jr_rr T)"],
           concl = "tc (jr_h T)",
           method = "simp", config = [("concept_fact_max_search_distance", bound)]}
          cache)
        (SOME [result ^ "; goals 13; steps 0; closings 0 held, 1 open; searches 1"]));

  (*a run for values of a set without a concept premise, in the trying.  The toy's own expectation:
    proved x3.  Measured: at the match proved, 4 goals, closings 0 held, 0 open; tried at the Done
    proved, 4 goals, closings 0 held, 0 open; in one search without the memo used at the match
    proved, 4 goals, closings 0 held, 0 open.  No mutation of the kernel in the survey changes it:
    it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "val"
      (fn cache => Toy.run \<^theory>
        {facts = ["val_v T k0", "tc (val_yy T)"],
         concl = "tc (val_x T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 4; steps 0; closings 0 held, 0 open; searches 1"]);

  (*the same in concept_fact.  The toy's own expectation: proved x3.  Measured: at the match proved,
    4 goals, closings 0 held, 0 open; tried at the Done proved, 4 goals, closings 0 held, 0 open; in
    one search without the memo used at the match proved, 4 goals, closings 0 held, 0 open.  No
    mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "valf"
      (fn cache => Toy.run \<^theory>
        {facts = ["val_v T k0", "tc (val_yy T)"],
         concl = "tc (val_x T)", method = "concept_fact", config = []}
        cache)
      (SOME
        ["proved; goals 4; steps 0; closings 0 held, 0 open; searches 1"]);

  (*example M: crI' with c open, (D) provable.  The toy's own expectation: proved x3; closings
    at_match 1, lazy 2, single 1; no GIVE_UP raised.  Measured: at the match proved, 2 goals,
    closings 1 held, 1 open; tried at the Done proved, 4 goals, closings 1 held, 2 open; in one
    search without the memo used at the match proved, 3 goals, closings 1 held, 1 open.  No mutation
    of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "mm"
      (fn cache => Toy.run \<^theory>
        {facts = ["mm_L2 mm_t"],
         concl = "tc (mm_g mm_t)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 3; steps 2; closings 1 held, 1 open; searches 2"]);

  (*example M's control: c holds.  The toy's own expectation: fails x3 (N gives up, Q stays open).
    Measured: at the match failed, 4 goals, closings 1 held, 2 open; tried at the Done failed, 4
    goals, closings 1 held, 2 open; in one search without the memo used at the match failed, 4
    goals, closings 1 held, 2 open.  No mutation of the kernel in the survey changes it: it pins the
    package's outcome.*)

  val _ =
    Toy.check \<^theory> "mc"
      (fn cache => Toy.run \<^theory>
        {facts = ["mc_L2 mc_t", "mc_cp mc_t"],
         concl = "tc (mc_g mc_t)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 4; steps 0; closings 1 held, 2 open; searches 3"]);

  (*V16: crI only, (D) fails.  The toy's own expectation: fails at at_match and lazy (N gives up);
    proved at single (N fails quietly).  Measured: at the match failed, 4 goals, closings 0 held, 2
    open; tried at the Done failed, 4 goals, closings 0 held, 2 open; in one search without the memo
    used at the match proved, 4 goals, closings 1 held, 0 open.  No mutation of the kernel in the
    survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "v16"
      (fn cache => Toy.run \<^theory>
        {facts = ["v16_L2 v16_t"],
         concl = "tc (v16_g v16_t)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 4; steps 2; closings 1 held, 0 open; searches 2"]);

  (*JR 5: ringI poses (P1), whose form is under way around; c open.  The toy's own expectation:
    proved x3.  Measured: at the match proved, 2 goals, closings 1 held, 1 open; tried at the Done
    proved, 4 goals, closings 1 held, 1 open; in one search without the memo used at the match
    proved, 4 goals, closings 1 held, 1 open.  Catches: every registered mark counts.*)

  val _ =
    Toy.check \<^theory> "jr5"
      (fn cache => Toy.run \<^theory>
        {facts = ["jr5_L2 jr5_t", "jr5_L1 jr5_t"],
         concl = "tc (jr5_d jr5_t)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 4; steps 2; closings 1 held, 1 open; searches 2"]);

  (*F finding 6: crI' (c open) before crI; ringI poses (P2), whose form is under way around.  The
    toy's own expectation: fails x3 (the mark counts through crI's branch waiting in (R); N gives
    up).  Measured: at the match failed, 4 goals, closings 2 held, 2 open; tried at the Done failed,
    5 goals, closings 2 held, 1 open; in one search without the memo used at the match failed, 5
    goals, closings 2 held, 1 open.  No mutation of the kernel in the survey changes it: it pins the
    package's outcome.  That includes a registered mark that never counts, the mutation that EWC 8.7
    names for it.*)

  val _ =
    Toy.check \<^theory> "f6"
      (fn cache => Toy.run \<^theory>
        {facts = ["f6_L2 f6_t", "f6_L1 f6_t"],
         concl = "tc (f6_e f6_t)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 5; steps 0; closings 2 held, 1 open; searches 2"]);

  (*JR 5's control: c holds.  The toy's own expectation: fails x3.  Measured: at the match failed, 4
    goals, closings 3 held, 1 open; tried at the Done failed, 4 goals, closings 3 held, 1 open; in
    one search without the memo used at the match failed, 4 goals, closings 3 held, 1 open.  No
    mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "jr5c"
      (fn cache => Toy.run \<^theory>
        {facts = ["jr5c_L2 jr5c_t", "jr5c_L1 jr5c_t", "jr5c_cp jr5c_t"],
         concl = "tc (jr5c_d jr5c_t)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 4; steps 0; closings 3 held, 1 open; searches 2"]);

  (*toy check 1: the correctness reviewer's example.  The toy's own expectation: proved at all four;
    cell: 1 closing (rI), 1 take-back root reaching (r), (p), (b); b2 put back, set aside again,
    then put back by tJ's cell; tJ's lineage parked once; v's 2 goals told once.  Measured: at the
    match proved, 18 goals, closings 0 held, 1 open; tried at the Done proved, 18 goals, closings 0
    held, 1 open; in one search without the memo used at the match proved, 22 goals, closings 0
    held, 1 open.  Catches: a take-back that stops at its root; a taker in flight dropped by S4.*)

  val _ =
    Toy.check \<^theory> "c1"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (c1_a1 T)", "tc (c1_v1 T)", "tc (c1_w4 T)", "tc (c1_k9 T)"],
         concl = "tc (c1_T T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 22; steps 0; closings 0 held, 1 open; searches 1"]);

  (*A1's parking judgment 4: an entry whose only cells have come back.  The toy's own expectation:
    proved at all four; cell: needed_false:only_cells_back > 0 (b2 parked again under (b)), no
    branch twice in the queue.  Measured: at the match proved, 44 goals, closings 0 held, 1 open;
    tried at the Done proved, 44 goals, closings 0 held, 1 open; in one search without the memo used
    at the match proved, 42 goals, closings 0 held, 1 open.  Catches: a take-back that stops at its
    root; a taker in flight dropped by S4; needed counting cells that have come back.*)

  val _ =
    Toy.check \<^theory> "c7"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (c7_a1 T)", "tc (c7_v19 T)", "tc (c7_w4 T)", "tc (c7_k9 T)", "tc (c7_n11 T)"],
         concl = "tc (c7_T T)", method = "simp", config = [("concept_fact_goal_limit", 10000)]}
        cache)
      (SOME
        ["proved; goals 42; steps 0; closings 0 held, 1 open; searches 1"]);

  (*toy check 5: the correctness example, the k-chain unsolvable, v of 200 goals.  The toy's own
    expectation: no plan at all four; v's goals told at at_match, lazy and cell, not at done_only.
    Measured: at the match failed, 217 goals, closings 0 held, 1 open; tried at the Done failed, 217
    goals, closings 0 held, 1 open; in one search without the memo used at the match failed, 221
    goals, closings 0 held, 1 open.  Catches: a take-back that stops at its root; a taker in flight
    dropped by S4.*)

  val _ =
    Toy.check \<^theory> "c5"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (c5_a1 T)", "tc (c5_v199 T)", "tc (c5_w4 T)"],
         concl = "tc (c5_T T)",
         method = "simp", config = [("concept_fact_max_search_distance", 300)]}
        cache)
      (SOME
        ["failed; goals 221; steps 0; closings 0 held, 1 open; searches 1"]);

  (*toy checks 2 and 7: the defender's example.  The toy's own expectation: proved at all four;
    cell: tX's lineage parked once (cell in (q), under (d)), released by tY's wait in (d), then
    waits in (q) at Done (T): two cells, the first back in (q)'s list (toy check 7).  Measured: at
    the match proved, 9 goals, closings 0 held, 1 open; tried at the Done proved, 9 goals, closings
    0 held, 1 open; in one search without the memo used at the match proved, 10 goals, closings 0
    held, 1 open.  Catches: a take-back that stops at its root; a taker in flight dropped by S4.*)

  val _ =
    Toy.check \<^theory> "c2"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (c2_d2 T)", "tc (c2_y3 T)"],
         concl = "tc (c2_T T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 10; steps 0; closings 0 held, 1 open; searches 1"]);

  (*toy check 6: JR 2.2 item 2's depth example.  The toy's own expectation: proved at at_match, lazy
    and cell; lost at done_only (tX's lineage enters (d) first at the bound).  Measured: at the
    match proved, 9 goals, closings 0 held, 1 open; tried at the Done proved, 9 goals, closings 0
    held, 1 open; in one search without the memo used at the match proved, 10 goals, closings 0
    held, 1 open.  Catches: a take-back that stops at its root.*)

  val _ =
    Toy.check \<^theory> "c6"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (c6_d3 T)", "tc (c6_y2 T)"],
         concl = "tc (c6_T T)",
         method = "simp", config = [("concept_fact_max_search_distance", 3)]}
        cache)
      (SOME
        ["proved; goals 10; steps 0; closings 0 held, 1 open; searches 1"]);

  (*toy check 3: V15 at Q = 200.  The toy's own expectation: no plan at all four; crI2's lineage
    tells about R + 1 = 31 goals of W at cell, all 200 at done_only.  Measured: at the match failed,
    3 goals, closings 0 held, 1 open; tried at the Done failed, 5 goals, closings 0 held, 1 open; in
    one search without the memo used at the match failed, 65 goals, closings 0 held, 1 open.  No
    mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "c3"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (c3_dd T)", "tc (c3_ee T)", "c3_L2 T", "tc (c3_D29 T)", "tc (c3_w199 T)"],
         concl = "tc (c3_a T)",
         method = "simp", config = [("concept_fact_max_search_distance", 300)]}
        cache)
      (SOME
        ["failed; goals 65; steps 0; closings 0 held, 1 open; searches 1"]);

  (*toy check 4: F's finding 2 example inside the closing of Z t (bound 120).  The toy's own
    expectation: proved at at_match, lazy and cell; lost at done_only (the closing ends at its goal
    bound).  Measured: at the match proved, 90 goals, closings 1 held, 1 open; tried at the Done
    proved, 92 goals, closings 1 held, 1 open; in one search without the memo used at the match
    proved, 92 goals, closings 1 held, 1 open.  No mutation of the kernel in the survey changes it:
    it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "c4z"
      (fn cache => Toy.run \<^theory>
        {facts = ["c4z_L2 T"],
         concl = "tc (c4z_o T)",
         method = "simp", config = [("concept_fact_condition_solver_goal_limit", 120)]}
        cache)
      (SOME
        ["proved; goals 92; steps 1; closings 1 held, 1 open; searches 2"]);

  (*toy check 4: F's finding 2 example outside a closing.  The toy's own expectation: proved at all
    four; goals: done_only well above cell.  Measured: at the match proved, 89 goals, closings 0
    held, 1 open; tried at the Done proved, 91 goals, closings 0 held, 1 open; in one search without
    the memo used at the match proved, 91 goals, closings 0 held, 1 open.  No mutation of the kernel
    in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "c4o"
      (fn cache => Toy.run \<^theory>
        {facts = ["c4o_L2 T"],
         concl = "tc (c4o_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 91; steps 0; closings 0 held, 1 open; searches 1"]);

  (*V8: concept_fact distance: 0, (D) fails, L1 open, ringI unmarked.  The toy's own expectation:
    Failed x3 with 1 closing (open); at_match tells no goal of ringI's step, lazy and single tell P.
    Measured: at the match failed, 2 goals, closings 0 held, 1 open; tried at the Done failed, 4
    goals, closings 0 held, 1 open; in one search without the memo used at the match failed, 4
    goals, closings 0 held, 1 open.  No mutation of the kernel in the survey changes it: it pins the
    package's outcome.*)

  val _ =
    Toy.check \<^theory> "v8b"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v8b_dd T)", "tc (v8b_ee T)", "v8b_L2 T"],
         concl = "tc (v8b_a T)", method = "concept_fact0", config = []}
        cache)
      (SOME
        ["failed; goals 4; steps 0; closings 0 held, 1 open; searches 1"]);

  (*V17 at distance 0.  The toy's own expectation: Failed x3; closings at_match 1, lazy 2, single 1;
    R2's goals told only at lazy.  Measured: at the match failed, 3 goals, closings 0 held, 1 open;
    tried at the Done failed, 25 goals, closings 0 held, 2 open; in one search without the memo used
    at the match failed, 16 goals, closings 0 held, 1 open.  No mutation of the kernel in the survey
    changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "v17d0"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v17d0_d (v17d0_s T))", "tc (v17d0_e (v17d0_s T))", "v17d0_L2 (v17d0_s T)",
          "v17d0_v T (v17d0_s T)", "tc (v17d0_r9 (v17d0_s T))"],
         concl = "tc (v17d0_g T)", method = "concept_fact0", config = []}
        cache)
      (SOME
        ["failed; goals 16; steps 0; closings 0 held, 1 open; searches 1"]);

  (*V17 at distance 1.  The toy's own expectation: Found at distance 1 leaving c T x3, with 2
    closings and R2's goals.  Measured: at the match left 1, 23 goals, closings 0 held, 3 open;
    tried at the Done left 1, 25 goals, closings 0 held, 3 open; in one search without the memo used
    at the match left 1, 25 goals, closings 0 held, 2 open.  No mutation of the kernel in the survey
    changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "v17d1"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (v17d1_d (v17d1_s T))", "tc (v17d1_e (v17d1_s T))", "v17d1_L2 (v17d1_s T)",
          "v17d1_v T (v17d1_s T)", "tc (v17d1_r9 (v17d1_s T))"],
         concl = "tc (v17d1_g T)", method = "concept_fact1", config = []}
        cache)
      (SOME
        ["left 1: v17d1_c T; goals 25; steps 0; closings 0 held, 2 open; searches 1"]);

  (*known: a shared condition.  The toy's own expectation: fails x3; single: qI's step is known open
    at its match, 5 goals of p below it.  Measured: at the match failed, 8 goals, closings 0 held, 1
    open; in one search without the memo used at the match failed, 13 goals, closings 0 held, 1
    open.  No mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "ks"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (ks_d1 T)", "tc (ks_w5 T)", "tc (ks_p4 T)"],
         concl = "tc (ks_T T)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 9; steps 0; closings 0 held, 1 open; searches 1"]);

  (*known: the held side.  The toy's own expectation: proved x3 through rB; single: sI's step known
    held, (s) provisional, a copy at distance 1.  Measured: at the match proved, 14 goals, closings
    1 held, 1 open; in one search without the memo used at the match proved, 16 goals, closings 1
    held, 1 open.  No mutation of the kernel in the survey changes it: it pins the package's
    outcome.*)

  val _ =
    Toy.check \<^theory> "kh"
      (fn cache => Toy.run \<^theory>
        {facts = ["kh_L2 T", "tc (kh_d1 T)", "tc (kh_w5 T)", "tc (kh_s03 T)"],
         concl = "tc (kh_T T)", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 15; steps 0; closings 1 held, 1 open; searches 1"]);

  (*known: one goal at many distances.  The toy's own expectation: fails x3; single: gV's step known
    open at (g) at distances 0, 1 and 2.  Measured: at the match failed, 14 goals, closings 0 held,
    1 open; in one search without the memo used at the match failed, 20 goals, closings 0 held, 1
    open.  No mutation of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "kd"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (kd_d1 T)", "tc (kd_w5 T)", "tc (kd_p2 T)"],
         concl = "tc (kd_T T)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 15; steps 0; closings 0 held, 1 open; searches 1"]);

  (*closings: one law in three searches of one simp call, open.  The toy's own expectation: fails x3
    (L open); the law L t tried in each of the three searches.  Measured: at the match failed, 3
    goals, closings 0 held, 3 open; in one search without the memo used at the match failed, 6
    goals, closings 0 held, 3 open.  No mutation of the kernel in the survey changes it: it pins the
    package's outcome.*)

  val _ =
    Toy.check \<^theory> "lo"
      (fn cache => Toy.run \<^theory>
        {facts = [],
         concl = "lo_P1 T \<and> lo_P2 T \<and> lo_P3 T", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 6; steps 0; closings 0 held, 3 open; searches 3"]);

  (*closings: one law in three searches of one simp call, holding.  The toy's own expectation:
    proved x3 (L holds).  Measured: at the match proved, 6 goals, closings 3 held, 0 open; in one
    search without the memo used at the match proved, 6 goals, closings 3 held, 0 open.  No mutation
    of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "lh"
      (fn cache => Toy.run \<^theory>
        {facts = ["lh_L T"],
         concl = "lh_P1 T \<and> lh_P2 T \<and> lh_P3 T", method = "simp", config = []}
        cache)
      (SOME
        ["proved; goals 6; steps 6; closings 3 held, 0 open; searches 3"]);

  (*review 2.6: the depth bound (4).  The toy's own expectation: review 2.6: proved by single
    without b2lazy_known; lost with it and at at_match.  Measured: at the match failed, 6 goals,
    closings 0 held, 1 open; in one search without the memo used at the match proved, 8 goals,
    closings 0 held, 1 open.  No mutation of the kernel in the survey changes it: it pins the
    package's outcome.*)

  val _ =
    Toy.check \<^theory> "tv4"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (tv4_k1 T)", "tc (tv4_z T)"],
         concl = "tc (tv4_T T)",
         method = "simp", config = [("concept_fact_max_search_distance", 4)]}
        cache)
      (SOME
        ["failed; goals 6; steps 0; closings 0 held, 1 open; searches 1"]);

  (*review 2.6: the depth bound (5).  The toy's own expectation: review 2.6: proved by single
    without b2lazy_known; lost with it and at at_match.  Measured: at the match failed, 7 goals,
    closings 0 held, 1 open; in one search without the memo used at the match proved, 9 goals,
    closings 0 held, 1 open.  No mutation of the kernel in the survey changes it: it pins the
    package's outcome.*)

  val _ =
    Toy.check \<^theory> "tv5"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (tv5_k1 T)", "tc (tv5_z T)"],
         concl = "tc (tv5_T T)",
         method = "simp", config = [("concept_fact_max_search_distance", 5)]}
        cache)
      (SOME
        ["failed; goals 7; steps 0; closings 0 held, 1 open; searches 1"]);

\<close>

text \<open>EWC 6.19 and row 2 of EWC 6.15, as concept B2's measuring agent ran them
  (decided/toys/chk/Toys_FS.thy, Toys_FJ.thy; the rules of row 2 are those of the toy fj above).\<close>

axiomatization fs_a :: "'a tc \<Rightarrow> 'a tc" and fs_m :: "'a tc \<Rightarrow> 'a tc" and fs_n :: "'a tc \<Rightarrow> 'a tc"
  and fs_k :: "'a tc \<Rightarrow> 'a tc" and fs_w1 :: "'a tc \<Rightarrow> 'a tc" and fs_w2 :: "'a tc \<Rightarrow> 'a tc"
  and fs_g :: "'a tc \<Rightarrow> 'a tc" and fs_c :: "'a tc \<Rightarrow> bool"

axiomatization where
  fs_r1: "fs_c x \<Longrightarrow> tc (fs_w1 x) \<Longrightarrow> tc (fs_a x)"
  and fs_r2: "tc (fs_m x) \<Longrightarrow> tc (fs_a x)"
  and fs_rm: "tc (fs_n x) \<Longrightarrow> tc (fs_m x)"
  and fs_rn: "tc (fs_k x) \<Longrightarrow> tc (fs_n x)"
  and fs_r3: "tc (fs_k x) \<Longrightarrow> tc (fs_w1 x)"
  and fs_r5: "tc (fs_w2 x) \<Longrightarrow> tc (fs_k x)"
  and fs_r6: "tc (fs_g x) \<Longrightarrow> tc (fs_w2 x)"
  and fs_eq: "fs_w2 x = fs_w1 x"

declare fs_r1 [concept_intro!] and fs_r2 [concept_intro!] and fs_rm [concept_intro!]
  and fs_rn [concept_intro!] and fs_r3 [concept_intro!] and fs_r5 [concept_intro!]
  and fs_r6 [concept_intro!]

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simp @{thm fs_eq}))\<close>

ML \<open>

  (*EWC 6.19: a concept fact written two ways (fs_w1, fs_w2), whose equation goes into the selector
    Simpset only after the rules are registered; the shared entry tc (fs_k T).  The toy's own
    expectation: proved at the match; failed in the others.  Measured: at the match proved, 5 goals,
    closings 0 held, 1 open; tried at the Done failed, 8 goals, closings 0 held, 0 open; in one
    search without the memo used at the match failed, 8 goals, closings 0 held, 0 open.  No mutation
    of the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "fs"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (fs_g T)"],
         concl = "tc (fs_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 8; steps 1; closings 0 held, 0 open; searches 1"]);

  (*EWC 6.19: a concept fact written two ways (fs_w1, fs_w2), whose equation goes into the selector
    Simpset only after the rules are registered; the shared entry tc (fs_k T), by the method.  The
    toy's own expectation: proved at the match, nothing left; failed in the others.  Measured: at
    the match proved, 5 goals, closings 0 held, 1 open; tried at the Done failed, 8 goals, closings
    0 held, 0 open; in one search without the memo used at the match failed, 8 goals, closings 0
    held, 0 open.  No mutation of the kernel in the survey changes it: it pins the package's
    outcome.*)

  val _ =
    Toy.check \<^theory> "fsf"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (fs_g T)"],
         concl = "tc (fs_a T)", method = "concept_fact", config = []}
        cache)
      (SOME
        ["failed; goals 8; steps 1; closings 0 held, 0 open; searches 1"]);

  (*EWC 6.19, the control: the condition fs_c T holds.  The toy's own expectation: failed in all
    forms.  Measured: at the match failed, 8 goals, closings 1 held, 0 open; tried at the Done
    failed, 8 goals, closings 0 held, 0 open; in one search without the memo used at the match
    failed, 8 goals, closings 0 held, 0 open.  No mutation of the kernel in the survey changes it:
    it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "fsc"
      (fn cache => Toy.run \<^theory>
        {facts = ["fs_c T", "tc (fs_g T)"],
         concl = "tc (fs_a T)", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 8; steps 1; closings 0 held, 0 open; searches 1"]);

  (*EWC 6.15 row 2 (rules that go on through growing terms; FJ 4.4), closing goal limit 40.  The
    toy's own expectation: proved at the match; lost in the others at every limit.  Measured: at the
    match proved, 2 goals, closings 1 held, 2 open; tried at the Done failed, 42 goals, closings 0
    held, 1 open; in one search without the memo used at the match failed, 42 goals, closings 0
    held, 1 open.  No mutation of the kernel in the survey changes it: it pins the package's
    outcome.*)

  val _ =
    Toy.check \<^theory> "fj@40"
      (fn cache => Toy.run \<^theory>
        {facts = ["fj_p T"],
         concl = "tc (fj_mon T)",
         method = "simp", config = [("concept_fact_condition_solver_goal_limit", 40)]}
        cache)
      (SOME
        ["failed; goals 42; steps 0; closings 0 held, 1 open; searches 2"]);

  (*EWC 6.15 row 2 (rules that go on through growing terms; FJ 4.4), closing goal limit 1000.  The
    toy's own expectation: proved at the match; lost in the others at every limit.  Measured: at the
    match proved, 2 goals, closings 1 held, 2 open; tried at the Done failed, 1002 goals, closings 0
    held, 1 open; in one search without the memo used at the match failed, 1002 goals, closings 0
    held, 1 open.  No mutation of the kernel in the survey changes it: it pins the package's
    outcome.*)

  val _ =
    Toy.check \<^theory> "fj@1000"
      (fn cache => Toy.run \<^theory>
        {facts = ["fj_p T"],
         concl = "tc (fj_mon T)",
         method = "simp", config = [("concept_fact_condition_solver_goal_limit", 1000)]}
        cache)
      (SOME
        ["failed; goals 1002; steps 0; closings 0 held, 1 open; searches 2"]);

  (*EWC 6.15 row 2 (rules that go on through growing terms; FJ 4.4), closing goal limit 10000.  The
    toy's own expectation: proved at the match; lost in the others at every limit.  Measured: at the
    match proved, 2 goals, closings 1 held, 2 open; tried at the Done failed, 10001 goals, closings
    0 held, 0 open; in one search without the memo used at the match failed, 10001 goals, closings 0
    held, 0 open.  No mutation of the kernel in the survey changes it: it pins the package's
    outcome.*)

  val _ =
    Toy.check \<^theory> "fj@10000"
      (fn cache => Toy.run \<^theory>
        {facts = ["fj_p T"],
         concl = "tc (fj_mon T)",
         method = "simp", config = [("concept_fact_condition_solver_goal_limit", 10000)]}
        cache)
      (SOME
        ["failed; goals 10001; steps 0; closings 0 held, 0 open; searches 2"]);

  (*EWC 6.15 row 2: the rules as the top goal of a search of simp (fj_q T by fj_qf; nothing gives
    fj_p T); the solver inside simp does not warn.  Measured: at the match failed, 1 goal, closings
    0 held, 2 open; tried at the Done failed, 10001 goals, closings 0 held, 0 open; in one search
    without the memo used at the match failed, 10001 goals, closings 0 held, 0 open.  No mutation of
    the kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "fj-top-simp"
      (fn cache => Toy.run \<^theory>
        {facts = [],
         concl = "fj_q T", method = "simp", config = []}
        cache)
      (SOME
        ["failed; goals 10001; steps 0; closings 0 held, 0 open; searches 1"]);

  (*EWC 6.15 row 2: the rules as the top goal of a concept_fact call.  Measured: at the match
    failed, 63 goals, closings 0 held, 126 open; tried at the Done failed, 10001 goals, closings 0
    held, 0 open; in one search without the memo used at the match failed, 10001 goals, closings 0
    held, 0 open.  No mutation of the kernel in the survey changes it: it pins the package's
    outcome.*)

  val _ =
    Toy.check \<^theory> "fj-top-cf"
      (fn cache => Toy.run \<^theory>
        {facts = [],
         concl = "tc (fj_f T)", method = "concept_fact", config = []}
        cache)
      (SOME
        ["failed; goals 10001; steps 0; closings 0 held, 0 open; searches 1"]);

  (*EWC 6.15 row 2: the method as a user runs it; the warning names the rules that may loop.
    Measured: at the match failed, 63 goals, closings 0 held, 126 open; tried at the Done failed,
    10001 goals, closings 0 held, 0 open; in one search without the memo used at the match failed,
    10001 goals, closings 0 held, 0 open.  No mutation of the kernel in the survey changes it: it
    pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "fj-top-cf-method"
      (fn cache => Toy.run \<^theory>
        {facts = [],
         concl = "tc (fj_f T)", method = "concept_fact (warn)", config = []}
        cache)
      (SOME
        ["failed; goals 10001; steps 0; closings 0 held, 0 open; searches 1",
         "  told | warning: Tactic concept_fact gave up after searching 10000 goals",
         "  told | warning: The following rules may loop:",
         "  told | warning: \"\<lbrakk>fj_s1c ?a; tc (fj_f (fj_L ?a))\<rbrakk> \<Longrightarrow> tc (fj_f ?a)\"",
         "  told | warning: \"\<lbrakk>fj_s2c ?a; tc (fj_f (fj_R ?a))\<rbrakk> \<Longrightarrow> tc (fj_f ?a)\"",
         "  told | warning: If you are sure that a larger search is needed, increase the limit by" ^
          " \"declare [[concept_fact_goal_limit = 20000]]\""]);

  (*EWC 6.15 row 2: the attribute concept_fact on the proposition tc (fj_f T).  No mutation of the
    kernel in the survey changes it: it pins the package's outcome.*)

  val _ =
    Toy.check \<^theory> "fj-top-attribute"
      (fn cache => Toy.attribute \<^theory> "tc (fj_f T)"
        cache)
      (SOME
        ["error: concept_fact could not prove \"tc (fj_f T)\": it gave up after searching" ^
          " 10000 goals The following rules may loop: \"\<lbrakk>fj_s1c ?a; tc (fj_f (fj_L ?a))\<rbrakk> \<Longrightarrow> tc" ^
          " (fj_f ?a)\" \"\<lbrakk>fj_s2c ?a; tc (fj_f (fj_R ?a))\<rbrakk> \<Longrightarrow> tc (fj_f ?a)\" If you are" ^
          " sure that a larger search is needed, increase the limit by \"declare" ^
          " [[concept_fact_goal_limit = 20000]]\"; goals 10001;" ^
          " steps 0; closings 0 held, 0 open; searches 1"]);
\<close>

text \<open>The steps of a goal are made on the branch that first enters it, with the goals under way
  there.  tc (ew_e T) is entered first below tc (ew_x T).  Its premise tc (ew_w T), whose
  selector-normalized form is tc (ew_x T), is tried there through that form only, not by its rule
  ew_wI, and waits for tc (ew_x T).  The branch through ew_y1 and ew_y2, on which tc (ew_x T) is not
  under way, waits for tc (ew_e T) where it comes to the same entry.\<close>

axiomatization ew_a :: "'a tc \<Rightarrow> 'a tc" and ew_b :: "'a tc \<Rightarrow> 'a tc" and ew_x :: "'a tc \<Rightarrow> 'a tc"
  and ew_e :: "'a tc \<Rightarrow> 'a tc" and ew_w :: "'a tc \<Rightarrow> 'a tc" and ew_y1 :: "'a tc \<Rightarrow> 'a tc"
  and ew_y2 :: "'a tc \<Rightarrow> 'a tc" and ew_f :: "'a tc \<Rightarrow> 'a tc" and ew_g :: "'a tc \<Rightarrow> 'a tc"
  and ew_c :: "'a tc \<Rightarrow> 'a tc" and ew_q :: "'a tc \<Rightarrow> bool"

axiomatization where
  ew_aX: "tc (ew_x x) \<Longrightarrow> tc (ew_a x)"
  and ew_aY: "tc (ew_y1 x) \<Longrightarrow> tc (ew_a x)"
  and ew_bX: "tc (ew_x x) \<Longrightarrow> tc (ew_b x)"
  and ew_bY: "tc (ew_y1 x) \<Longrightarrow> tc (ew_b x)"
  and ew_y1I: "tc (ew_y2 x) \<Longrightarrow> tc (ew_y1 x)"
  and ew_y2I: "tc (ew_e x) \<Longrightarrow> tc (ew_y2 x)"
  and ew_xI: "tc (ew_e x) \<Longrightarrow> tc (ew_x x)"
  and ew_eI: "tc (ew_w x) \<Longrightarrow> tc (ew_e x)"
  and ew_wI: "tc (ew_f x) \<Longrightarrow> tc (ew_w x)"
  and ew_xN: "tc (ew_g x) \<Longrightarrow> tc (ew_x x)"
  and ew_eq: "ew_w x = ew_x x"
  and ew_cI: "ew_q x \<Longrightarrow> tc (ew_c x)"
  and ew_qI: "tc x \<Longrightarrow> ew_q x"

declare ew_aX [concept_intro] and ew_aY [concept_intro!]
  and ew_bX [concept_intro!] and ew_bY [concept_intro!]
  and ew_y1I [concept_intro!] and ew_y2I [concept_intro!] and ew_xI [concept_intro!]
  and ew_eI [concept_intro!] and ew_wI [concept_intro!] and ew_xN [concept_intro!]
  and ew_cI [concept_intro!] and ew_qI [simp]

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simp @{thm ew_eq}))\<close>

ML \<open>
  fun ew name goal fact method expected =
    Toy.check \<^theory> name
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (" ^ fact ^ " T)"], concl = "tc (" ^ goal ^ " T)", method = method,
         config = []}
        cache)
      (SOME [expected]);

  (*Below tc (ew_a T) the two branches ask for tc (ew_e T) at the distances 1 and 0, below
    tc (ew_b T) both at the distance 0.  simp solves every goal without conditions, so the goal has
    one entry in both, and neither is proved.  concept_fact, where goals may leave conditions,
    enters it at each of the two distances*)
  val _ =
    ew "ew-distances" "ew_a" "ew_f" "simp"
      "failed; goals 9; steps 1; closings 0 held, 0 open; searches 1";
  val _ =
    ew "ew-distance" "ew_b" "ew_f" "simp"
      "failed; goals 9; steps 1; closings 0 held, 0 open; searches 1";
  val _ =
    ew "ew-distances-cf" "ew_a" "ew_f" "concept_fact"
      "proved; goals 10; steps 2; closings 0 held, 0 open; searches 1";
  (*the goal in a condition: the closing solves it without conditions, so concept_fact leaves the
    condition*)
  val _ =
    Toy.check \<^theory> "ew-condition-cf"
      (fn cache => Toy.run \<^theory>
        {facts = ["tc (ew_f T)"], concl = "tc (ew_c (ew_a T))", method = "concept_fact",
         config = []}
        cache)
      (SOME ["left 1: ew_q (ew_a T); goals 19; steps 0; closings 0 held, 2 open; searches 2"]);
  (*the goal alone is proved*)
  val _ =
    ew "ew-alone" "ew_e" "ew_f" "simp"
      "proved; goals 2; steps 1; closings 0 held, 0 open; searches 1";
  (*with the rule ew_xN, on the selector-normalized form, in the place of ew_wI*)
  val _ =
    ew "ew-form" "ew_a" "ew_g" "simp"
      "proved; goals 3; steps 0; closings 0 held, 0 open; searches 1";
\<close>

text \<open>The depth bound is judged where the steps of a goal are made.  tc (dp_g T), which needs three
  rules more, is met first below three rules that are not safe, at the depth 6 (the distance 3,
  after 3 steps), then below four safe rules, at the depth 4 (the distance 0, after 4 steps).\<close>

axiomatization dp_t :: "'a tc \<Rightarrow> 'a tc" and dp_u1 :: "'a tc \<Rightarrow> 'a tc" and dp_u2 :: "'a tc \<Rightarrow> 'a tc"
  and dp_s1 :: "'a tc \<Rightarrow> 'a tc" and dp_s2 :: "'a tc \<Rightarrow> 'a tc" and dp_s3 :: "'a tc \<Rightarrow> 'a tc"
  and dp_g :: "'a tc \<Rightarrow> 'a tc" and dp_h1 :: "'a tc \<Rightarrow> 'a tc" and dp_h2 :: "'a tc \<Rightarrow> 'a tc"
  and dp_f :: "'a tc \<Rightarrow> 'a tc"

axiomatization where
  dp_tU: "tc (dp_u1 x) \<Longrightarrow> tc (dp_t x)"
  and dp_u1I: "tc (dp_u2 x) \<Longrightarrow> tc (dp_u1 x)"
  and dp_u2I: "tc (dp_g x) \<Longrightarrow> tc (dp_u2 x)"
  and dp_tS: "tc (dp_s1 x) \<Longrightarrow> tc (dp_t x)"
  and dp_s1I: "tc (dp_s2 x) \<Longrightarrow> tc (dp_s1 x)"
  and dp_s2I: "tc (dp_s3 x) \<Longrightarrow> tc (dp_s2 x)"
  and dp_s3I: "tc (dp_g x) \<Longrightarrow> tc (dp_s3 x)"
  and dp_gI: "tc (dp_h1 x) \<Longrightarrow> tc (dp_g x)"
  and dp_h1I: "tc (dp_h2 x) \<Longrightarrow> tc (dp_h1 x)"
  and dp_h2I: "tc (dp_f x) \<Longrightarrow> tc (dp_h2 x)"

declare dp_tU [concept_intro] and dp_u1I [concept_intro] and dp_u2I [concept_intro]
  and dp_tS [concept_intro!] and dp_s1I [concept_intro!] and dp_s2I [concept_intro!]
  and dp_s3I [concept_intro!] and dp_gI [concept_intro!] and dp_h1I [concept_intro!]
  and dp_h2I [concept_intro!]

ML \<open>
  fun near method results =
    results |> List.app (fn (bound, result) =>
      Toy.check \<^theory> ("near-" ^ method ^ "-" ^ string_of_int bound)
        (fn cache => Toy.run \<^theory>
          {facts = ["tc (dp_f T)"], concl = "tc (dp_t T)", method = method,
           config = [("concept_fact_max_search_distance", bound)]}
          cache)
        (SOME [result ^ "; steps 0; closings 0 held, 0 open; searches 1"]));

  (*simp solves every goal without conditions, so tc (dp_g T) has one entry: its steps are made at
    the depth 6, and that of tc (dp_h1 T), the last one with a goal, at the depth 7, for the
    nearer branch too*)
  val _ = near "simp" [(7, "failed; goals 9"), (8, "proved; goals 10")];
  (*concept_fact, where goals may leave conditions, enters it at each of the two distances, at the
    depths 6 and 4*)
  val _ = near "concept_fact" [(5, "failed; goals 9"), (6, "proved; goals 10")];
\<close>

text \<open>Loops through a rule that is not safe, which run to the depth bound.\<close>

axiomatization lp_u :: "'a tc \<Rightarrow> 'a tc" and lp_d :: "'a tc \<Rightarrow> 'a tc" and lp_h :: "'a tc \<Rightarrow> 'a tc"

axiomatization where
  lp_uI: "tc (lp_u (lp_h x)) \<Longrightarrow> tc (lp_u x)"
  and lp_d1: "tc (lp_d (lp_h x)) \<Longrightarrow> tc (lp_d x)"
  and lp_d2: "tc (lp_d (lp_h (lp_h x))) \<Longrightarrow> tc (lp_d x)"

declare lp_uI [concept_intro] and lp_d1 [concept_intro!] and lp_d2 [concept_intro]

ML \<open>
  fun loop name goal goals =
    Toy.check \<^theory> name
      (fn cache => Toy.run \<^theory>
        {facts = [], concl = "tc (" ^ goal ^ " T)", method = "simp", config = []} cache)
      (SOME
        ["failed; goals " ^ string_of_int goals ^
          "; steps 0; closings 0 held, 0 open; searches 1"]);

  (*each step adds one to the distance and one to the number of steps: the goals after 0 to 50
    steps, one each*)
  val _ = loop "lu" "lp_u" 51;
  (*Two rules, one and two lp_h further, the second not safe, that meet the same goals again: a
    goal with n of them is at the depth n on every branch, at many distances, and has one entry.
    So the steps are made of those with n up to 99, two of each, and each goal of a step is told,
    as is the top goal*)
  val _ = loop "ld" "lp_d" 201;
\<close>

text \<open>A concept premise at a value that a condition of its rule gives must be solved without
  conditions, also in a search that may leave conditions.  A fact rv_c y x gives the y of rv_v and
  of rv_d; rv_l x stays open.\<close>

axiomatization rv_a :: "'a tc \<Rightarrow> 'a tc" and rv_b :: "'a tc \<Rightarrow> 'a tc" and uc_a :: "'a tc \<Rightarrow> 'a tc"
  and uc_h :: "'a tc \<Rightarrow> 'a tc" and rv_c :: "'a tc \<Rightarrow> 'a tc \<Rightarrow> bool" and rv_l :: "'a tc \<Rightarrow> bool"

axiomatization where
  rv_v: "rv_c y x \<Longrightarrow> rv_l x \<Longrightarrow> tc (uc_a y) \<Longrightarrow> tc (rv_a x)"
  and rv_d: "rv_c y x \<Longrightarrow> rv_l x \<Longrightarrow> tc (lp_d y) \<Longrightarrow> tc (rv_b x)"
  and uc_s: "tc (uc_a x) \<Longrightarrow> tc (uc_a (uc_h x))"

declare rv_v [concept_intro!] and rv_d [concept_intro!] and uc_s [concept_intro]

ML \<open>
  fun value name goal n bound expected =
    Toy.check \<^theory> name
      (fn cache => Toy.run \<^theory>
        {facts = ["rv_c " ^ funpow n (fn s => "(uc_h " ^ s ^ ")") "T" ^ " T", "tc (uc_a T)"],
         concl = "tc (" ^ goal ^ " T)", method = "concept_fact",
         config = [("concept_fact_max_search_distance", bound)]}
        cache)
      (SOME [expected]);

  (*the bound counts the distance of such a goal: 40 rules that are not safe stay below it, 60 do
    not*)
  val _ =
    value "rv-40" "rv_a" 40 100
      "left 1: rv_l T; goals 44; steps 0; closings 0 held, 1 open; searches 1";
  val _ =
    value "rv-60" "rv_a" 60 100
      "failed; goals 55; steps 0; closings 0 held, 0 open; searches 1";
  (*Such a goal has one entry for all distances: the step of rv_d at the value tells 39 goals of
    lp_d.  Its step without the value, whose goals may leave conditions and have an entry for each
    distance, tells 201*)
  val _ =
    value "rv-ld" "rv_b" 0 20
      "failed; goals 243; steps 0; closings 0 held, 0 open; searches 1";
\<close>

text \<open>The order of the alternatives that stay.  tc (oa_g x) has two rules, each with the premise
  tc y at a value y that a fact oa_c y x gives: oa_gI, tried first as the smaller one, goes on by
  tc (oa_i x), which leaves oa_q x; oa_gP leaves oa_p x x x x x x itself, after a rule less.
  tc (oa_v x) is solved by oa_vN, whose condition stays open, is taken back at the Done of
  tc (oa_g x) and solved again by oa_vY.\<close>

axiomatization oa_g :: "'a tc \<Rightarrow> 'a tc" and oa_i :: "'a tc \<Rightarrow> 'a tc" and oa_v :: "'a tc \<Rightarrow> 'a tc"
  and oa_c :: "'a tc \<Rightarrow> 'a tc \<Rightarrow> bool" and oa_q :: "'a tc \<Rightarrow> bool" and oa_n :: "'a tc \<Rightarrow> bool"
  and oa_y :: "'a tc \<Rightarrow> bool"
  and oa_p :: "'a tc \<Rightarrow> 'a tc \<Rightarrow> 'a tc \<Rightarrow> 'a tc \<Rightarrow> 'a tc \<Rightarrow> 'a tc \<Rightarrow> bool"

axiomatization where
  oa_gI: "oa_c y x \<Longrightarrow> tc (oa_i x) \<Longrightarrow> tc y \<Longrightarrow> tc (oa_g x)"
  and oa_gP: "oa_c y x \<Longrightarrow> oa_p x x x x x x \<Longrightarrow> tc y \<Longrightarrow> tc (oa_g x)"
  and oa_iI: "oa_q x \<Longrightarrow> tc (oa_i x)"
  and oa_vN: "oa_n x \<Longrightarrow> tc (oa_v x)"
  and oa_vY: "oa_y x \<Longrightarrow> tc (oa_v x)"
  and oa_yI: "oa_y x"

declare oa_gI [concept_intro!] and oa_gP [concept_intro!] and oa_iI [concept_intro!]
  and oa_vN [concept_intro!] and oa_vY [concept_intro!] and oa_yI [simp]

ML \<open>
  fun order name number expected =
    Toy.check \<^theory> name
      (fn cache => Toy.run \<^theory>
        {facts = ["oa_c (oa_v T) T"], concl = "tc (oa_g T)", method = "concept_fact",
         config = [("concept_fact_max_solution_number", number)]}
        cache)
      (SOME [expected]);

  (*Catches: the branches that go on once tc (oa_v T) is solved again (push_first) go before the
    others also where they have a step that leaves a condition (oa_q T first, and alone where one
    solution is wanted)*)
  val _ =
    order "oa" 10
      ("left 1: oa_p T T T T T T \<or> oa_q T; goals 11; steps 0; closings 1 held, 4 open;" ^
        " searches 1");
  val _ =
    order "oa-one" 1
      "left 1: oa_p T T T T T T; goals 10; steps 0; closings 1 held, 3 open; searches 1";
\<close>

text \<open>A goal that waits after a give-up.  The goals are of the base concept, as the conditions of
  a selector equation are.  concept (dg_x T) has a rule with a condition that stays open and the
  premise concept (dg_e T), which needs concept (dg_w T); a selector equation on dg_w has the
  condition concept (dg_x x).  concept (dg_e T) is entered first below concept (dg_x T): the search
  for the condition of the equation gives up there, and concept (dg_w T) waits for
  concept (dg_x T), which is not solved.  The branch through dg_y1 and dg_y2, on which
  concept (dg_x T) is not under way, waits in concept (dg_e T).\<close>

axiomatization dg_a :: "'a tc \<Rightarrow> 'a tc" and dg_x :: "'a tc \<Rightarrow> 'a tc" and dg_e :: "'a tc \<Rightarrow> 'a tc"
  and dg_w :: "'a tc \<Rightarrow> 'a tc" and dg_v :: "'a tc \<Rightarrow> 'a tc" and dg_y1 :: "'a tc \<Rightarrow> 'a tc"
  and dg_y2 :: "'a tc \<Rightarrow> 'a tc" and dg_f :: "'a tc \<Rightarrow> 'a tc" and dg_c :: "'a tc \<Rightarrow> bool"

axiomatization where
  dg_aX: "concept (dg_x x) \<Longrightarrow> concept (dg_a x)"
  and dg_aY: "concept (dg_y1 x) \<Longrightarrow> concept (dg_a x)"
  and dg_y1I: "concept (dg_y2 x) \<Longrightarrow> concept (dg_y1 x)"
  and dg_y2I: "concept (dg_e x) \<Longrightarrow> concept (dg_y2 x)"
  and dg_xI: "dg_c x \<Longrightarrow> concept (dg_e x) \<Longrightarrow> concept (dg_x x)"
  and dg_eI: "concept (dg_w x) \<Longrightarrow> concept (dg_e x)"
  and dg_wI: "concept (dg_f x) \<Longrightarrow> concept (dg_w x)"
  and dg_eq: "concept (dg_x x) \<Longrightarrow> dg_w x = dg_v x"

declare dg_aX [concept_intro] and dg_aY [concept_intro!] and dg_y1I [concept_intro!]
  and dg_y2I [concept_intro!] and dg_xI [concept_intro!] and dg_eI [concept_intro!]
  and dg_wI [concept_intro!]

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simp @{thm dg_eq}))\<close>

ML \<open>
  fun dg name goal method expected =
    Toy.check \<^theory> name
      (fn cache => Toy.run \<^theory>
        {facts = ["concept (dg_f T)"], concl = "concept (" ^ goal ^ " T)", method = method,
         config = []}
        cache)
      (SOME [expected]);

  (*simp solves every goal without conditions, so concept (dg_e T) has one entry*)
  val _ =
    dg "dg" "dg_a" "simp"
      "failed; goals 8; steps 0; closings 0 held, 0 open; searches 2";
  (*concept_fact, where goals may leave conditions, enters it at the distances 1 and 0*)
  val _ =
    dg "dg-cf" "dg_a" "concept_fact"
      "proved; goals 11; steps 0; closings 0 held, 1 open; searches 3";
  (*the goal alone is proved*)
  val _ =
    dg "dg-alone" "dg_e" "simp"
      "proved; goals 4; steps 0; closings 0 held, 1 open; searches 2";
\<close>

text \<open>A goal held back by another one that has become solved for good is told in its turn.  A
  selector equation on gl_r has the condition concept (gl_q x), so tc (gl_s x (gl_r x)), after 3
  steps below concept (gl_q T), waits while that goal is under way, entered by gl_tP, whose other
  premise tc (gl_p x) has no rule.  The branch by gl_tA and gl_aI waits for concept (gl_q T) after
  2 steps, and proves the goal once that is solved, after 4 steps: it has fewer steps than the one
  that waits with tc (gl_s T (gl_r T)), so the order of the rules does not matter.\<close>

axiomatization gl_t :: "'a tc \<Rightarrow> 'a tc" and gl_p :: "'a tc \<Rightarrow> 'a tc" and gl_a :: "'a tc \<Rightarrow> 'a tc"
  and gl_q :: "'a tc \<Rightarrow> 'a tc" and gl_g :: "'a tc \<Rightarrow> 'a tc" and gl_s :: "'a tc \<Rightarrow> 'a set \<Rightarrow> 'a tc"
  and gl_r :: "'a tc \<Rightarrow> 'a set" and gl_m1 :: "'a tc \<Rightarrow> 'a tc" and gl_m2 :: "'a tc \<Rightarrow> 'a tc"
  and gl_m3 :: "'a tc \<Rightarrow> 'a tc"

axiomatization where
  gl_tP: "concept (gl_q x) \<Longrightarrow> tc (gl_p x) \<Longrightarrow> tc (gl_t x)"
  and gl_tA: "tc (gl_a x) \<Longrightarrow> tc (gl_t x)"
  and gl_aI: "concept (gl_q x) \<Longrightarrow> tc (gl_a x)"
  and gl_qG: "tc (gl_g x) \<Longrightarrow> concept (gl_q x)"
  and gl_gI: "tc (gl_s x (gl_r x)) \<Longrightarrow> tc (gl_g x)"
  and gl_qM: "tc (gl_m1 x) \<Longrightarrow> concept (gl_q x)"
  and gl_m1I: "tc (gl_m2 x) \<Longrightarrow> tc (gl_m1 x)"
  and gl_m2I: "tc (gl_m3 x) \<Longrightarrow> tc (gl_m2 x)"
  and gl_m3I: "tc (gl_m3 x)"
  and gl_eq: "concept (gl_q x) \<Longrightarrow> gl_r x = tc.tcar x"

declare gl_tP [concept_intro!] and gl_tA [concept_intro!] and gl_aI [concept_intro!]
  and gl_qG [concept_intro!] and gl_gI [concept_intro!] and gl_qM [concept_intro!]
  and gl_m1I [concept_intro!] and gl_m2I [concept_intro!] and gl_m3I [concept_intro!]

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simp @{thm gl_eq}))\<close>

ML \<open>
  (*Catches: a goal that waits is told before every other also where the entry is solved for good
    (push_first ~2; 11 goals at the limit of 10, and not proved)*)
  val _ =
    Toy.check \<^theory> "gl"
      (fn cache => Toy.run \<^theory>
        {facts = [], concl = "tc (gl_t T)", method = "concept_fact",
         config = [("concept_fact_goal_limit", 10)]}
        cache)
      (SOME ["proved; goals 10; steps 0; closings 0 held, 0 open; searches 2"]);
\<close>

text \<open>A goal that can be told only while another one is solved for now.  A selector equation on
  wt_r has the condition concept (wt_q x), so tc (wt_s x (wt_r x)), which a rule for
  concept (wt_q x) needs, waits while that goal is under way.  concept (wt_q T) is solved by
  wt_qN, whose condition stays open, and taken back; then by wt_qA, whose premise
  tc (wt_a T) has a rule with a condition that stays open.  In that time tc (wt_s T (wt_r T)) is
  told, and it solves concept (wt_q T) for good once this is taken back again.\<close>

axiomatization wt_b :: "'a tc \<Rightarrow> 'a tc" and wt_b1 :: "'a tc \<Rightarrow> 'a tc" and wt_b2 :: "'a tc \<Rightarrow> 'a tc"
  and wt_m :: "'a tc \<Rightarrow> 'a tc" and wt_q :: "'a tc \<Rightarrow> 'a tc" and wt_a :: "'a tc \<Rightarrow> 'a tc"
  and wt_s :: "'a tc \<Rightarrow> 'a set \<Rightarrow> 'a tc" and wt_r :: "'a tc \<Rightarrow> 'a set"
  and wt_n1 :: "'a tc \<Rightarrow> bool" and wt_n2 :: "'a tc \<Rightarrow> bool" and wt_y :: "'a tc \<Rightarrow> bool"

axiomatization where
  wt_bI: "tc (wt_b1 x) \<Longrightarrow> tc (wt_b2 x) \<Longrightarrow> tc (wt_b x)"
  and wt_b1I: "concept (wt_q x) \<Longrightarrow> tc (wt_b1 x)"
  and wt_b2I: "tc (wt_m x) \<Longrightarrow> tc (wt_b2 x)"
  and wt_mI: "concept (wt_q x) \<Longrightarrow> tc (wt_m x)"
  and wt_qN: "wt_n1 x \<Longrightarrow> concept (wt_q x)"
  and wt_qA: "tc (wt_a x) \<Longrightarrow> concept (wt_q x)"
  and wt_aN: "wt_n2 x \<Longrightarrow> tc (wt_a x)"
  and wt_qS: "tc (wt_s x (wt_r x)) \<Longrightarrow> concept (wt_q x)"
  and wt_sY: "wt_y x \<Longrightarrow> tc (wt_s x (wt_r x))"
  and wt_yI: "wt_y x"
  and wt_eq: "concept (wt_q x) \<Longrightarrow> wt_r x = tc.tcar x"

declare wt_bI [concept_intro!] and wt_b1I [concept_intro!] and wt_b2I [concept_intro!]
  and wt_mI [concept_intro!] and wt_qN [concept_intro!] and wt_qA [concept_intro!]
  and wt_aN [concept_intro!] and wt_qS [concept_intro!] and wt_sY [concept_intro!]
  and wt_yI [simp]

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simp @{thm wt_eq}))\<close>

ML \<open>
  (*Catches: the goal that waits is told after the branches that had closed a goal with
    concept (wt_q T): these have it taken back first, and the goal waits for good (failed)*)
  val _ =
    Toy.check \<^theory> "wt"
      (fn cache => Toy.run \<^theory>
        {facts = [], concl = "tc (wt_b T)", method = "simp", config = []} cache)
      (SOME ["proved; goals 14; steps 1; closings 1 held, 4 open; searches 4"]);

  val _ = Toy.finish ();
\<close>

end
