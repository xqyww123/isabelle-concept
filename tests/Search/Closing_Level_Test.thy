theory Closing_Level_Test
  imports Search_Test
begin

text \<open>A closing of a condition runs in the level of its search: a search that it starts is a
  search inside, which sees the goal whose steps are made, and the top goal while it is
  unsolved, as under way, starts one step further and is refused beyond the bound on the
  distance and the steps.  A give-up that reaches a closing leaves the condition open; the marks
  of searches around go on to the search; such an outcome is recorded as a run that gave none.

  The procedure level_fact here is a stand-in for the solver concept_fact of the simpset: a
  procedure on the concept predicate m, in the simpset of the context, which searches without
  conditions with the closing of that solver, the ready-made simplifier without a bound on its
  steps; it counts its calls and the greatest nesting of
  them, notes what each of its searches came to, and refuses to nest deeper than a cap, so that
  nothing can run away.  It is added to the
  context of a case only, and only in this theory: the proofs of two theories run at the same
  time.  Every call of it that it does not refuse starts one search, and nothing else here
  starts a search in a closing.

  Everything is written to closing_level_test.out in this directory, each line at once; an
  error is written instead of failing the theory, and the checks at the end then fail.\<close>


text \<open>The tests of the search use procedures of their own in the place of the solver
  concept_fact, which that file puts into the simpset of the theory; it is switched off here.\<close>

declare [[concept_fact_solver_in_simp = false]]

concept 'a m = carrier :: "'a set" + one :: 'a
  + assumes unit: "one \<in> carrier"

text \<open>The rules.  D-a: at_m on dt S, whose condition the clause m.unit closes once a search
  proves m (dt S), by dt_m; that fact is no fact in hand.  D-d on the goal itself: the closing
  of the condition of dd_m meets dd_cond, whose condition is the goal m (dd S).  D-d through an
  ancestor: the condition of db_m needs m (da S), the goal of which m (db S) is a premise;
  eb_n solves m (eb S) beside it, one step later (through en_m); tt_m puts m (tt S) above
  m (da S).  P1: the closing of the condition of pc_m meets pp_m, whose condition is a new goal each
  time.  Three levels: xk_eq is an equation of the selector Simpset, whose condition m (kc S) the
  procedure middle_kc proves by a search; the closing of the condition of kc_m meets kcond_o3, whose
  condition is the top goal m (o3 S).  The memo: mg_cond and nz_cond.  A closing that reaches
  its bound: the closing of the condition of rb_m meets rb_cond, whose first condition m (nb S) a
  search inside proves, and whose second one lv_loop rewrites until the bound of the closing.
  The rules named _cond, pp_m, kcond_o3 and lv_loop are simp rules of the context of a case
  only.\<close>

axiomatization at :: "'a m \<Rightarrow> 'a \<Rightarrow> 'a m"
    and dt :: "'a m \<Rightarrow> 'a m"
    and dd :: "'a m \<Rightarrow> 'a m"
    and dcond :: "'a m \<Rightarrow> bool"
    and da :: "'a m \<Rightarrow> 'a m"
    and db :: "'a m \<Rightarrow> 'a m"
    and dbcond :: "'a m \<Rightarrow> bool"
    and tt :: "'a m \<Rightarrow> 'a m"
    and ea :: "'a m \<Rightarrow> 'a m"
    and eb :: "'a m \<Rightarrow> 'a m"
    and en :: "'a m \<Rightarrow> 'a m"
    and ebcond :: "'a m \<Rightarrow> bool"
    and pc :: "'a m \<Rightarrow> 'a m"
    and pd :: "'a m \<Rightarrow> 'a m"
    and pf :: "'a m \<Rightarrow> 'a m"
    and pp :: "'a m \<Rightarrow> bool"
    and o3 :: "'a m \<Rightarrow> 'a m"
    and w3 :: "'a m \<Rightarrow> 'a m"
    and xk :: "'a m \<Rightarrow> 'a m"
    and kc :: "'a m \<Rightarrow> 'a m"
    and kcond :: "'a m \<Rightarrow> bool"
    and ocond :: "'a m \<Rightarrow> bool"
    and mt :: "'a m \<Rightarrow> 'a m"
    and mg :: "'a m \<Rightarrow> 'a m"
    and mn :: "'a m \<Rightarrow> 'a m"
    and mh :: "'a m \<Rightarrow> 'a m"
    and mcond :: "'a m \<Rightarrow> bool"
    and nt :: "'a m \<Rightarrow> 'a m"
    and nz :: "'a m \<Rightarrow> 'a m"
    and ncond :: "'a m \<Rightarrow> bool"
    and nu :: "'a m \<Rightarrow> 'a m"
    and nucond :: "'a m \<Rightarrow> bool"
    and rb :: "'a m \<Rightarrow> 'a m"
    and nb :: "'a m \<Rightarrow> 'a m"
    and rbcond :: "'a m \<Rightarrow> bool"
    and lv :: "nat \<Rightarrow> nat"
  where at_m: "x \<in> m.carrier G \<Longrightarrow> m G \<Longrightarrow> m (at G x)"
    and dt_m: "m G \<Longrightarrow> m (dt G)"
    and dd_m: "dcond G \<Longrightarrow> m (dd G)"
    and dd_cond: "m (dd G) \<Longrightarrow> dcond G"
    and da_m: "m (db G) \<Longrightarrow> m (da G)"
    and db_m: "dbcond G \<Longrightarrow> m (db G)"
    and db_cond: "m (da G) \<Longrightarrow> dbcond G"
    and tt_m: "m (da G) \<Longrightarrow> m (tt G)"
    and ea_m: "m (eb G) \<Longrightarrow> m (ea G)"
    and eb_n: "m (en G) \<Longrightarrow> m (eb G)"
    and en_m: "m G \<Longrightarrow> m (en G)"
    and eb_m: "ebcond G \<Longrightarrow> m (eb G)"
    and eb_cond: "m (ea G) \<Longrightarrow> ebcond G"
    and pc_m: "pp (pf X) \<Longrightarrow> m (pc X)"
    and pp_m: "m (pc Y) \<Longrightarrow> pp Y"
    and pd_m: "m (pc X) \<Longrightarrow> m (pd X)"
    and o3_m: "m (w3 (xk G)) \<Longrightarrow> m (o3 G)"
    and o3_direct: "ocond G \<Longrightarrow> m (o3 G)"
    and kc_m: "kcond G \<Longrightarrow> m (kc G)"
    and xk_eq: "m (kc G) \<Longrightarrow> xk G = G"
    and kcond_o3: "m (o3 G) \<Longrightarrow> kcond G"
    and mt_m: "m (mg G) \<Longrightarrow> m (mh G) \<Longrightarrow> m (mt G)"
    and mg_c: "mcond G \<Longrightarrow> m (mg G)"
    and mg_n: "m (mn G) \<Longrightarrow> m (mg G)"
    and mn_m: "m G \<Longrightarrow> m (mn G)"
    and mh_c: "mcond G \<Longrightarrow> m (mh G)"
    and mg_cond: "m (mg G) \<Longrightarrow> mcond G"
    and nt_a: "ncond G \<Longrightarrow> m (nt G)"
    and nt_b: "ncond G \<Longrightarrow> m (nb G) \<Longrightarrow> m (nt G)"
    and nz_cond: "m (nz G) \<Longrightarrow> ncond G"
    and nu_a: "ncond G \<Longrightarrow> nucond G \<Longrightarrow> m (nu G)"
    and nu_b: "ncond G \<Longrightarrow> m (nb G) \<Longrightarrow> m (nu G)"
    and rb_m: "rbcond G \<Longrightarrow> m (nb G) \<Longrightarrow> m (rb G)"
    and nb_m: "m G \<Longrightarrow> m (nb G)"
    and rb_cond: "m (nb G) \<Longrightarrow> lv 0 = 1 \<Longrightarrow> rbcond G"
    and lv_loop: "lv k = lv (Suc k)"

declare at_m [concept_intro] and dt_m [concept_intro] and dd_m [concept_intro]
declare da_m [concept_intro] and db_m [concept_intro] and tt_m [concept_intro]
declare ea_m [concept_intro] and eb_n [concept_intro] and eb_m [concept_intro]
declare en_m [concept_intro]
declare pc_m [concept_intro] and pd_m [concept_intro]
declare o3_m [concept_intro] and o3_direct [concept_intro] and kc_m [concept_intro]
declare mt_m [concept_intro] and mg_c [concept_intro] and mg_n [concept_intro]
declare mh_c [concept_intro] and mn_m [concept_intro]
declare nt_a [concept_intro] and nt_b [concept_intro]
declare nu_a [concept_intro] and nu_b [concept_intro]
declare rb_m [concept_intro] and nb_m [concept_intro]

text \<open>Further rules of the memo of closings, and of a conjunction among the conditions.
  \<^item> gq_a and gq_b leave the same condition qab G, which qab_def, a simp rule of the context
    of the case, rewrites to qa G \<and> qb G: the run takes apart only the conjunctions that a
    condition has as written, so the solver has qab G whole.  qa_u and qb_f, simp rules of the
    context of the case, close qa G and qb G once m (gu G) and m (gf G) are proved; gu_m needs
    m (gf G) one step further down than a search for m (gf G) itself does.  gf_m needs
    m (gb G), whose rule gb_m has the premise m G: the fact s gives it, so it is discharged at
    the match and gb_m leaves no goal, while gf_m leaves one for the depth bound to refuse.
  \<^item> gj_a and gj_b leave the same condition qa G \<and> qb G, which the run takes apart; gp_a and
    gp_b leave qa G and qb G as two conditions; gz_a leaves qb G \<and> qa G.
  \<^item> ya_deep, ya1_m, ya2_m and ya3_c, all safe, bring the condition yc G to a goal three steps
    down; m (yz G), the second premise of ya2_m, has no rule, so that this branch ends once the
    trying of ya3_c has run; ya_sh, unsafe and with the condition yshc G that nothing closes,
    brings the same condition to a goal one step down and one leap out, by ysh_c, after its
    premise m (yw1 G), which yw1_m, yw2_m and yw3_m solve in three steps more, the last two
    side by side one step further down: so the deep trying comes first, and under the depth
    bound 3 no goal of ya_sh's branch is cut.
    yc_r, a simp rule of the context of the case, closes yc G once m (dt G) is proved.
  \<^item> de_m and de_m2 leave the same condition decond G at one goal; de_cond, a simp rule of
    the context of the case, needs the goal m (de G) itself.
  \<^item> lk_d, l1_m, l2_m and l3_c bring yc G to a goal three steps down; lk_s brings it to a goal
    one step down, by lsh_c, after its premise m (yw1 G).\<close>

axiomatization gq :: "'a m \<Rightarrow> 'a m"
    and gu :: "'a m \<Rightarrow> 'a m"
    and gf :: "'a m \<Rightarrow> 'a m"
    and gb :: "'a m \<Rightarrow> 'a m"
    and qa :: "'a m \<Rightarrow> bool"
    and qb :: "'a m \<Rightarrow> bool"
    and qab :: "'a m \<Rightarrow> bool"
    and gj :: "'a m \<Rightarrow> 'a m"
    and gp :: "'a m \<Rightarrow> 'a m"
    and gz :: "'a m \<Rightarrow> 'a m"
    and ya :: "'a m \<Rightarrow> 'a m"
    and ya1 :: "'a m \<Rightarrow> 'a m"
    and ya2 :: "'a m \<Rightarrow> 'a m"
    and ya3 :: "'a m \<Rightarrow> 'a m"
    and ysh :: "'a m \<Rightarrow> 'a m"
    and yz :: "'a m \<Rightarrow> 'a m"
    and yc :: "'a m \<Rightarrow> bool"
    and yshc :: "'a m \<Rightarrow> bool"
    and yw1 :: "'a m \<Rightarrow> 'a m"
    and yw2 :: "'a m \<Rightarrow> 'a m"
    and yw3 :: "'a m \<Rightarrow> 'a m"
    and de :: "'a m \<Rightarrow> 'a m"
    and decond :: "'a m \<Rightarrow> bool"
    and lk :: "'a m \<Rightarrow> 'a m"
    and l1 :: "'a m \<Rightarrow> 'a m"
    and l2 :: "'a m \<Rightarrow> 'a m"
    and l3 :: "'a m \<Rightarrow> 'a m"
    and lsh :: "'a m \<Rightarrow> 'a m"
  where gq_a: "qab G \<Longrightarrow> m (gq G)"
    and gq_b: "qab G \<Longrightarrow> m G \<Longrightarrow> m (gq G)"
    and qab_def: "qab G = (qa G \<and> qb G)"
    and gj_a: "qa G \<and> qb G \<Longrightarrow> m (gj G)"
    and gj_b: "qa G \<and> qb G \<Longrightarrow> m G \<Longrightarrow> m (gj G)"
    and gp_a: "qa G \<Longrightarrow> qb G \<Longrightarrow> m (gp G)"
    and gp_b: "qa G \<Longrightarrow> qb G \<Longrightarrow> m G \<Longrightarrow> m (gp G)"
    and gz_a: "qb G \<and> qa G \<Longrightarrow> m (gz G)"
    and gu_m: "m (gf X) \<Longrightarrow> m (gu X)"
    and gf_m: "m (gb X) \<Longrightarrow> m (gf X)"
    and gb_m: "m X \<Longrightarrow> m (gb X)"
    and qa_u: "m (gu G) \<Longrightarrow> qa G"
    and qb_f: "m (gf G) \<Longrightarrow> qb G"
    and ya_deep: "m (ya1 G) \<Longrightarrow> m (ya G)"
    and ya1_m: "m (ya2 G) \<Longrightarrow> m (ya1 G)"
    and ya2_m: "m (ya3 G) \<Longrightarrow> m (yz G) \<Longrightarrow> m (ya2 G)"
    and ya3_c: "yc G \<Longrightarrow> m (ya3 G)"
    and ya_sh: "yshc G \<Longrightarrow> m (yw1 G) \<Longrightarrow> m (ysh G) \<Longrightarrow> m (ya G)"
    and yw1_m: "m (yw2 G) \<Longrightarrow> m (yw3 G) \<Longrightarrow> m (yw1 G)"
    and yw2_m: "m G \<Longrightarrow> m (yw2 G)"
    and yw3_m: "m G \<Longrightarrow> m (yw3 G)"
    and ysh_c: "yc G \<Longrightarrow> m (ysh G)"
    and yc_r: "m (dt G) \<Longrightarrow> yc G"
    and de_m: "decond G \<Longrightarrow> m (de G)"
    and de_m2: "decond G \<Longrightarrow> m G \<Longrightarrow> m (de G)"
    and de_cond: "m (de G) \<Longrightarrow> decond G"
    and lk_d: "m (l1 G) \<Longrightarrow> m (lk G)"
    and l1_m: "m (l2 G) \<Longrightarrow> m (l1 G)"
    and l2_m: "m (l3 G) \<Longrightarrow> m (l2 G)"
    and l3_c: "yc G \<Longrightarrow> m (l3 G)"
    and lk_s: "m (yw1 G) \<Longrightarrow> m (lsh G) \<Longrightarrow> m (lk G)"
    and lsh_c: "yc G \<Longrightarrow> m (lsh G)"

declare gq_a [concept_intro] and gq_b [concept_intro]
declare gj_a [concept_intro] and gj_b [concept_intro] and gp_a [concept_intro]
declare gp_b [concept_intro] and gz_a [concept_intro]
declare gu_m [concept_intro] and gf_m [concept_intro] and gb_m [concept_intro]
declare ya_deep [concept_intro!] and ya1_m [concept_intro!] and ya2_m [concept_intro!]
declare ya3_c [concept_intro!] and ya_sh [concept_intro] and ysh_c [concept_intro!]
declare yw1_m [concept_intro!] and yw2_m [concept_intro!] and yw3_m [concept_intro!]
declare de_m [concept_intro] and de_m2 [concept_intro]
declare lk_d [concept_intro!] and l1_m [concept_intro!] and l2_m [concept_intro!]
declare l3_c [concept_intro!] and lk_s [concept_intro!] and lsh_c [concept_intro!]

ML \<open>
structure CLT =
struct

(** the output **)

val out_path =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "closing_level_test.out");

val lines = Unsynchronized.ref ([]: string list);

(*the file is written again after every line: a later failure loses nothing*)
fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

(*a case that must not stop the theory: its error is written instead*)
fun guarded label f =
  \<^try>\<open>f () catch exn => out (label ^ ": ERROR " ^ Runtime.exn_message exn)\<close>;


(** procedures that count their calls **)

(*the calls of a procedure: how many, how many the cap refused, how deep they nest now and at
  most, and the cap on that nesting*)
type tally =
 {calls: int Unsynchronized.ref, refused: int Unsynchronized.ref,
  depth: int Unsynchronized.ref, deepest: int Unsynchronized.ref, cap: int Unsynchronized.ref};

fun tally () : tally =
  {calls = Unsynchronized.ref 0, refused = Unsynchronized.ref 0, depth = Unsynchronized.ref 0,
   deepest = Unsynchronized.ref 0, cap = Unsynchronized.ref 20};

fun reset ({calls, refused, depth, deepest, cap}: tally) n =
  (calls := 0; refused := 0; depth := 0; deepest := 0; cap := n);

fun counts ({calls, refused, deepest, ...}: tally) = (! calls, ! refused, ! deepest);

(*f (), counted; NONE without f where the call would nest deeper than the cap*)
fun counted ({calls, refused, depth, deepest, cap}: tally) f =
  let val d = ! depth + 1 in
    calls := ! calls + 1;
    if d > ! cap then (refused := ! refused + 1; NONE)
    else
     (depth := d;
      if d > ! deepest then deepest := d else ();
      \<^try>\<open>let val result = f () in depth := d - 1; result end
        catch exn => (depth := d - 1; Exn.reraise exn)\<close>)
  end;

(*the stand-in for the solver concept_fact, with what each of its searches that ends came
  to, the latest first*)
val level = tally ();
val level_outcomes = Unsynchronized.ref ([]: string list);
fun level_proc ctxt ct =
  counted level (fn () =>
    let
      val th =
        Concept_Fact.unconditional_fact (Concept_Search.simplifier NONE) ctxt
          (HOLogic.mk_Trueprop (Thm.term_of ct));
      val _ =
        Unsynchronized.change level_outcomes (cons (if is_some th then "found" else "none"));
    in Option.map (fn th => th RS @{thm Eq_TrueI}) th end);

(*the procedure of the selector Simpset on m (kc _): the same, with what each of its searches
  came to, the latest first*)
val middle = tally ();
val middle_outcomes = Unsynchronized.ref ([]: string list);
fun middle_note s = Unsynchronized.change middle_outcomes (cons s);
fun middle_proc ctxt ct =
  counted middle (fn () =>
    \<^try>\<open>
      let
        val found =
          Concept_Search.search_unconditional
            (Concept_Search.simplifier (SOME 400)) ctxt
            (HOLogic.mk_Trueprop (Thm.term_of ct));
        val _ = middle_note (if is_some found then "found" else "none");
      in Option.map (fn d => Concept_Search.prove ctxt d RS @{thm Eq_TrueI}) found end
    catch exn => (middle_note ("raised " ^ General.exnName exn); Exn.reraise exn)\<close>);

end
\<close>

simproc_setup passive level_fact ("m G") = \<open>K CLT.level_proc\<close>
simproc_setup passive middle_kc ("m (kc G)") = \<open>K CLT.middle_proc\<close>

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (fn ctxt =>
  ctxt |> Simplifier.add_proc \<^simproc>\<open>middle_kc\<close> |> Simplifier.add_simp @{thm xk_eq}))\<close>

ML \<open>
structure CLT_Cases =
struct

structure I = Concept_Reasoner;

(*the closing of the call sites of the package, its option on the steps at the default*)
val full = Concept_Search.simplifier (SOME 400);

(*goals: the goals told, those of the searches inside too; result: as S.result shows it; inside:
  what the searches of the stand-in came to, in order*)
type seen =
 {conditions: string list option, level: int * int * int, goals: int, middle: string list,
  result: string, inside: string list};

(*what each case has seen, by its label*)
val results = Unsynchronized.ref ([]: (string * seen) list);

fun conditions_of ctxt (I.Found {value, ...}) =
      SOME (map (S.show ctxt) (#conditions (Concept_Search.tidy ctxt value)))
  | conditions_of _ (I.Failed _) = NONE;

(*A search for the goal s, with conditions or without, the stand-in capped at cap; a
  derivation found is proved.  What is seen is written and kept*)
fun case_of label {unconditional, cap} ctxt s =
  CLT.guarded label (fn () =>
    let
      val _ = CLT.reset CLT.level cap;
      val _ = CLT.reset CLT.middle 10;
      val _ = CLT.middle_outcomes := [];
      val _ = CLT.level_outcomes := [];
      val goal = S.goal ctxt s;
      val goals_told = Unsynchronized.ref 0;
      val counting = Concept_Search.count_goals_for_tests goals_told ctxt;
      fun search () =
        if unconditional then
          (case Concept_Search.search_unconditional full counting goal of
            SOME d => I.Found {value = d, cut_short = false}
          | NONE => I.Failed I.No_Plan)
        else Concept_Search.search {max_distance = NONE, closing = full} counting goal;
      val r = Timeout.apply (Time.fromSeconds 300) search ();
      (*counted before the proof*)
      val (calls, refused, deepest) = CLT.counts CLT.level;
      val goals = ! goals_told;
      val middle = rev (! CLT.middle_outcomes);
      val inside = rev (! CLT.level_outcomes);
      val _ =
        (case r of
          I.Found {value, ...} => ignore (Concept_Search.prove ctxt value)
        | I.Failed _ => ());
      val conditions = conditions_of ctxt r;
      val result = S.result ctxt r;
      val _ = CLT.out (label ^ ": " ^ result);
      val _ =
        CLT.out ("  the stand-in: calls " ^ string_of_int calls ^ ", refused " ^
          string_of_int refused ^ ", greatest nesting " ^ string_of_int deepest ^
          "; goals told " ^ string_of_int goals);
      val _ =
        if null inside then ()
        else CLT.out ("  the searches of the stand-in: " ^ commas inside);
      val _ =
        if null middle then ()
        else CLT.out ("  the procedure on m (kc _): " ^ commas middle);
    in
      Unsynchronized.change results
        (cons (label,
          {conditions = conditions, level = (calls, refused, deepest), goals = goals,
           middle = middle, result = result, inside = inside}))
    end);

val conditional = {unconditional = false, cap = 20};

fun run_all ctxt =
  let
    val standin = Simplifier.add_proc \<^simproc>\<open>level_fact\<close>;
    fun simp th = Simplifier.add_simp th;
    fun bound n = Config.put Concept_Search.max_search_distance n;
  in
    (*D-a: the closing of m.one (dt S) \<in> m.carrier (dt S) meets m.unit, whose condition
      m (dt S) a search inside proves: found without conditions; the stand-in called at least
      once, at the nesting 1.  Without the stand-in the condition stays: one condition, no
      call.  These two were on m (at S (m.one S)), where the second build found m S among the
      facts in hand for the condition of m.unit while the solver that looks up facts was a
      solver of the simplifier.
      The third case, with the solver concept_fact of the package itself (switched on by its
      option, which this theory has off) and no stand-in: the lookup table has no concept fact
      (the intro table has them); the subgoaler asks for the condition m S of the simp rule
      m.unit, the solver concept_fact proves it by the fact s in hand, which makes
      m.one S \<in> m.carrier S True:
      found, conditions [], no call of the stand-in*)
    case_of "D-a" conditional (ctxt |> simp @{thm m.unit} |> standin)
      "m (at (dt S) (m.one (dt S)))";
    case_of "D-a without the stand-in" conditional (ctxt |> simp @{thm m.unit})
      "m (at (dt S) (m.one (dt S)))";
    case_of "D-a on a fact in hand, without the stand-in" conditional
      (ctxt |> simp @{thm m.unit} |> Config.put Concept_Fact.solver_in_simp true)
      "m (at S (m.one S))";
    (*D-d on the goal itself.  Without conditions: the closing at the step of m (dd S) starts
      one search for m (dd S), which meets it under way and gives up; the condition stays open,
      so the step is refused: no plan; one call, the nesting 1.  With conditions: a plan with
      the condition dcond S.  The condition is simplified again when it is read, in another
      situation: nothing is under way there, so that search expands m (dd S) itself, and the
      closing at its step starts a search that gives up on it in turn.  Three calls, the
      nesting 2; the cap refuses nothing*)
    case_of "D-d on the goal itself, without conditions" {unconditional = true, cap = 20}
      (ctxt |> simp @{thm dd_cond} |> standin) "m (dd S)";
    case_of "D-d on the goal itself" conditional (ctxt |> simp @{thm dd_cond} |> standin)
      "m (dd S)";
    (*D-d through an ancestor: the closing at the step of m (db S) starts a search for
      m (da S), the top goal, which is under way while it is unsolved: it gives up.  dbcond S
      stays open; read, it is simplified again as above.  Three calls, the nesting 2.  With eb_n
      beside it, one step longer through en_m, the step of eb_m reaches its Done first: its
      trying runs, and the closing of ebcond S starts a search for m (ea S), under way, which
      gives up (one call, the nesting 1); then eb_n's solution, without conditions, is found:
      nothing is lost*)
    case_of "D-d through an ancestor" conditional (ctxt |> simp @{thm db_cond} |> standin)
      "m (da S)";
    case_of "D-d through an ancestor, another rule solves the goal" conditional
      (ctxt |> simp @{thm eb_cond} |> standin) "m (ea S)";
    (*The same with the ancestor m (da S) below the top goal m (tt S): the closing at the step of
      m (db S) does not see it as under way, so the search for it goes down to m (db S) and gives
      up there.  Three calls, the nesting 2*)
    case_of "D-d through an ancestor below the top goal" conditional
      (ctxt |> simp @{thm db_cond} |> standin) "m (tt S)";
    (*P1: every closing starts a search for a new goal m (pc (pf ... a)), one step further.
      Under the bound 12 the thirteenth search inside starts after 13 steps, beyond the bound,
      and is refused at its entrance: thirteen calls, the nesting 13, none refused by the cap
      of 40; the plan leaves pp (pf a).  The condition stays open, so its closing runs once
      more where it is read for the result, with nothing under way: there the cache gives the
      first search inside, one call more.  Under the bound 1000000 only the cap of 30 ends the
      chain*)
    case_of "P1, the bound 12" {unconditional = false, cap = 40}
      (ctxt |> simp @{thm pp_m} |> standin |> bound 12) "m (pc a)";
    case_of "P1, the bound 1000000" {unconditional = false, cap = 30}
      (ctxt |> simp @{thm pp_m} |> standin |> bound 1000000) "m (pc a)";
    (*The same chain below the unsafe rule pd_m: m (pc a) stands at the distance 1 after one
      step, and so does the top goal of every search inside.  The distance counts in the
      entrance test: the k-th search inside starts at 1 and k + 1 steps, so the eleventh is
      refused: eleven calls (twelve if only the steps counted), and one more, which the cache
      gives, where the condition is read*)
    case_of "P1 at the distance 1, the bound 12" {unconditional = false, cap = 40}
      (ctxt |> simp @{thm pp_m} |> standin |> bound 12) "m (pd a)";
    (*Three levels.  The outer search tells m (w3 (xk S)) with m (o3 S) under way; the
      selector Simpset needs m (kc S), and middle_kc starts the middle search for it; the
      closing of kcond S there starts the inner search for m (o3 S), which gives up with the
      mark of the outer search.  The middle search keeps that mark and gives up: middle_kc
      sees GIVE_UP first, and the branch of o3_m waits for m (o3 S).  o3_direct solves the
      goal with ocond S; the branch is taken up again, and the middle search, started again,
      ends with none after a search inside it gave up on m (kc S).  middle_kc sees: raised
      GIVE_UP, raised GIVE_UP, none.  Two calls of the stand-in*)
    case_of "three levels" conditional (ctxt |> simp @{thm kcond_o3} |> standin) "m (o3 S)";
    (*The memo.  mg_c has no goal and comes before mg_n, which takes one step more: its
      trying runs at the Done of m (mg S), where m (mg S) is under way, and mcond S gives up
      there: that is recorded as a run that gave none, in its situation.  m (mg S) is solved by
      mg_n, and at the Done of m (mh S), in another situation, the trying of mh_c simplifies the
      same mcond S again and closes it: the search inside for m (mg S) proves it again by mg_n,
      its own trying of mg_c giving up as the first did.  Found without conditions; three
      calls.  ncond S fails without a give-up at the
      step of nt_a: at nt_b, in the same situation, it is not simplified again.  A run that
      gave no theorem and started a search (the stand-in's, for m (nz S)) is taken again only
      where a new run would read the same: where the condition is read for the result nothing
      is under way, so it is simplified again, for nt_a.  The solution by nt_b asks for
      ncond S too, and for a goal besides, m (nb S): it contains the one by nt_a and is not
      looked for, so its condition is not read: two calls.
      The same where neither solution contains the other: nu_a asks for nucond S besides,
      nu_b for the goal m (nb S).  Both are collected; for nu_b ncond S comes in the same
      situation, and the run of nu_a is taken: two calls.  (The goal is m (nb S) and not m S: the fact s gives m S, which is discharged at
      the match and is no goal.)
      Of the two solutions, ncond S and nucond S or ncond S, the result keeps ncond S*)
    case_of "the memo, after a give-up" conditional (ctxt |> simp @{thm mg_cond} |> standin)
      "m (mt S)";
    case_of "the memo, after a failure" conditional (ctxt |> simp @{thm nz_cond} |> standin)
      "m (nt S)";
    case_of "the memo, after a failure, two solutions" conditional
      (ctxt |> simp @{thm nz_cond} |> standin) "m (nu S)";
    (*A closing that reaches its bound.  At the step of rb_m the closing of rbcond S meets
      rb_cond: the stand-in proves its first condition m (nb S) by a search inside; its second
      condition lv 0 = 1 then reaches the bound of the closing, so the run gives nothing.  The
      premise m (nb S) of rb_m is solved by a derivation of its own, for a search takes no goal
      from another one: found: m (rb S) by rb_m [cond rbcond S, (m (nb S) by nb_m
      [(m S by s)])]; conditions [rbcond S].  Where rbcond S is read for the result its
      closing runs again and ends the same way: two calls of the stand-in, whose searches
      found*)
    case_of "a premise beside a closing that reached its bound" conditional
      (ctxt |> simp @{thm rb_cond} |> simp @{thm lv_loop} |> standin) "m (rb S)";
    (*The memo, under the depth bound 2, without conditions.  The
      condition qab S of gq_a is no conjunction as written: the run gives it to the solver
      whole, and the simplifier rewrites it by qab_def to qa S \<and> qb S and goes on in both
      conjuncts, qa S first: the search for m (gu S) starts one step down, comes to m (gf S)
      two steps down, where gf_m is refused, and finds nothing.  Then qb S: the search for
      m (gf S), one step down, uses gf_m and gb_m.  qa S is left: the run gives none.  At the
      step of gq_b the same subgoal comes in the same situation, and that run is taken: no plan,
      two calls.  A search takes no goal from another one, so no search for m (gu S) has
      m (gf S) two steps down*)
    case_of "the memo, a run that itself proved what a new run needs"
      {unconditional = true, cap = 20}
      (ctxt |> simp @{thm qab_def} |> simp @{thm qa_u} |> simp @{thm qb_f} |> standin |> bound 2)
      "m (gq S)";
    (*A conjunction among the conditions is closed where its conjuncts, as conditions of their
      own, are; the rules and the bound as in the memo case.  gj_a and gj_b leave
      qa S \<and> qb S, which the run takes apart into its conjuncts; gp_a and gp_b leave qa S and
      qb S.  qa S comes first and stays open, as in the memo case, and nothing after it is
      tried, as a step tries its conditions up to the first that stays open: qb S is not
      simplified, m (gf S) is not proved, and at the second rule the run of the first is taken,
      in the same situation.  No plan in both, one call, whose search finds none.  gz_a has the
      conjuncts the other way round: qb S is closed first, by a search that proves m (gf S);
      then the search for m (gu S), which takes no goal from that one, meets m (gf S) two steps
      down, where gf_m is refused, and qa S stays open: no plan, two calls*)
    case_of "a conjunction among the conditions" {unconditional = true, cap = 20}
      (ctxt |> simp @{thm qa_u} |> simp @{thm qb_f} |> standin |> bound 2) "m (gj S)";
    case_of "its conjuncts as two conditions" {unconditional = true, cap = 20}
      (ctxt |> simp @{thm qa_u} |> simp @{thm qb_f} |> standin |> bound 2) "m (gp S)";
    case_of "the conjunction the other way round" {unconditional = true, cap = 20}
      (ctxt |> simp @{thm qa_u} |> simp @{thm qb_f} |> standin |> bound 2) "m (gz S)";
    (*The memo and the situation, under the depth bound 3.  yc S comes first in the trying of
      ya3_c, at the Done of m (ya3 S), three steps down at the distance 0: the search for
      m (dt S) inside its closing would start after four steps, beyond the bound, and is
      refused, so the condition stays open there, and that branch ends at m (yz S).  Then it
      comes in the trying of ysh_c, at m (ysh S), one step down at the distance 1: there the
      search inside starts at the bound, which is allowed, and proves m (dt S) by dt_m, a step
      without goals; the condition is closed.  The failure of the deep goal is not taken at the
      shallow one: conditions [yshc S]; two calls, whose searches come to none and found*)
    case_of "the memo, a failure at a deep goal and the condition again at a shallow one"
      conditional (ctxt |> simp @{thm yc_r} |> standin |> bound 3) "m (ya S)";
    (*A give-up is recorded as a run that gave none.  At the step of m (de S) the closing of
      decond S for de_m starts a search for m (de S), which meets it under way and gives up;
      for de_m2 the same subgoal comes in the same situation and takes that outcome.  Without
      conditions nothing is read afterwards: no plan; one call (two if it ran again)*)
    case_of "a give-up at a closing is taken again in its situation" {unconditional = true, cap = 20}
      (ctxt |> simp @{thm de_cond} |> standin) "m (de S)";
    (*The memo at a match (L2 of EWC 3.5), under the depth bound 3, without conditions.  lk_d's
      branch brings yc S three steps down, to l3_c: at the top goal's check its trying runs, the
      search for m (dt S) inside the closing is refused at its entrance, and the run, which
      started a search, gives none in that situation; m (l3 S) is taken back.  lk_s's branch,
      after m (yw1 S) in three steps, makes the step of lsh_c one step down: at its match the
      memo has yc S open only at the deep situation, so the trying is not known and stays to
      run; at the top goal's check it runs, and the search inside proves m (dt S).  Found
      without conditions; two calls.  Catches: an open run that started a search taken as known
      at another situation (the step of lsh_c dropped at its match: no plan)*)
    case_of "the memo at a match, an open run that started a search at another situation"
      {unconditional = true, cap = 20} (ctxt |> simp @{thm yc_r} |> standin |> bound 3) "m (lk S)"
  end;

(*the checks; each fails the theory*)
fun check () =
  let
    fun seen label =
      (case AList.lookup (op =) (! results) label of
        SOME r => r
      | NONE => error ("Failed check: no result for " ^ label));
    fun expect name b = if b then () else error ("Failed check: " ^ name);
    val da = seen "D-a";
    val da' = seen "D-a without the stand-in";
    val da'' = seen "D-a on a fact in hand, without the stand-in";
    val dd0 = seen "D-d on the goal itself, without conditions";
    val dd = seen "D-d on the goal itself";
    val anc = seen "D-d through an ancestor";
    val anc' = seen "D-d through an ancestor, another rule solves the goal";
    val below = seen "D-d through an ancestor below the top goal";
    val p12 = seen "P1, the bound 12";
    val pbig = seen "P1, the bound 1000000";
    val pdist = seen "P1 at the distance 1, the bound 12";
    val three = seen "three levels";
    val memo1 = seen "the memo, after a give-up";
    val memo2 = seen "the memo, after a failure";
    val memo2' = seen "the memo, after a failure, two solutions";
    val restored = seen "a premise beside a closing that reached its bound";
    val memo3 = seen "the memo, a run that itself proved what a new run needs";
    val conj = seen "a conjunction among the conditions";
    val two = seen "its conjuncts as two conditions";
    val other_way = seen "the conjunction the other way round";
    val memo4 = seen "the memo, a failure at a deep goal and the condition again at a shallow one";
    val gave_up = seen "a give-up at a closing is taken again in its situation";
    val at_match =
      seen "the memo at a match, an open run that started a search at another situation";
  in
    expect "D-a is found without conditions through a search inside a closing"
      (#conditions da = SOME [] andalso #1 (#level da) >= 1 andalso #2 (#level da) = 0);
    expect "D-a without the stand-in leaves its condition"
      ((case #conditions da' of SOME [_] => true | _ => false) andalso #1 (#level da') = 0);
    expect "D-a on a fact in hand: the solver concept_fact closes the condition of m.unit"
      (#conditions da'' = SOME [] andalso #1 (#level da'') = 0);
    expect "D-d on the goal itself, without conditions: no plan, one search inside"
      (#conditions dd0 = NONE andalso #level dd0 = (1, 0, 1));
    expect "D-d on the goal itself ends with its condition open"
      (#conditions dd = SOME ["dcond S"] andalso #level dd = (3, 0, 2));
    expect "D-d through an ancestor ends with its condition open"
      (#conditions anc = SOME ["dbcond S"] andalso #level anc = (3, 0, 2));
    expect "D-d through an ancestor loses nothing where another rule solves the goal"
      (#conditions anc' = SOME [] andalso #level anc' = (1, 0, 1));
    (*the goals told pin it: calls and nesting are the same where that search expands the goal*)
    expect "D-d through an ancestor: the search inside gives up on the top goal at once"
      (#goals anc = 6 andalso #goals anc' = 4);
    (*the goals told pin that the first search inside tells both m (da S) and m (db S)*)
    expect "D-d through an ancestor below the top goal: the search inside goes down from it"
      (#conditions below = SOME ["dbcond S"] andalso #level below = (3, 0, 2) andalso
        #goals below = 8);
    expect "the memo: a failure at a deep goal is taken at neither goal's own situation"
      (#inside memo4 = ["none", "found"]);
    expect "P1 ends under the bound 12, the cap refusing nothing"
      (#conditions p12 = SOME ["pp (pf a)"] andalso #2 (#level p12) = 0 andalso
        #3 (#level p12) = 13);
    expect "P1 under the bound 1000000 is ended by the cap" (#2 (#level pbig) >= 1);
    expect "the entrance test counts the distance" (#1 (#level pdist) = 12);
    expect "three levels: the middle search gives up with the mark of the outer search"
      ((case #middle three of "raised GIVE_UP" :: _ => true | _ => false) andalso
        #conditions three = SOME ["ocond S"]);
    expect "the memo: a condition left open by a give-up is closed at another step"
      (#conditions memo1 = SOME [] andalso #1 (#level memo1) = 3);
    expect
      ("the memo: a run that gave none and started a search is taken again only where a new " ^
        "run would read the same")
      (#conditions memo2 = SOME ["ncond S"] andalso #1 (#level memo2) = 2 andalso
        #conditions memo2' = SOME ["ncond S"] andalso #1 (#level memo2') = 2);
    expect "the memo: a run is taken again in its situation, though it proved a fact"
      (#conditions memo3 = NONE andalso #inside memo3 = ["none", "found"]);
    expect "a conjunction is closed where its conjuncts, as conditions of their own, are"
      (#conditions conj = NONE andalso #level conj = (1, 0, 1) andalso
        #conditions two = NONE andalso #level two = (1, 0, 1) andalso #inside conj = #inside two);
    expect "the conjuncts are closed the first one first, each by searches of its own"
      (#conditions other_way = NONE andalso #level other_way = (2, 0, 1));
    expect "the memo: a failure at a deep goal is not taken at a shallow one"
      (#conditions memo4 = SOME ["yshc S"]);
    expect "a give-up at a closing is taken again in its situation"
      (#conditions gave_up = NONE andalso #level gave_up = (1, 0, 1));
    expect "the memo at a match: an open run that started a search is not known elsewhere"
      (#conditions at_match = SOME [] andalso #level at_match = (2, 0, 1) andalso
        #inside at_match = ["none", "found"]);
    expect "beside a closing that reached its bound the premise has a derivation of its own"
      (#conditions restored = SOME ["rbcond S"] andalso #inside restored = ["found", "found"] andalso
        String.isSubstring "(m (nb S) by nb_m" (#result restored))
  end;

end
\<close>

text \<open>One proof with the one fact m S; the cases run one after the other, the checks at the
  end, in one command: two diagnostic commands run side by side.  A failed check fails the
  proof.\<close>

lemma
  fixes S a :: "'a m"
  assumes s [concept_intro]: "m S"
  shows True
proof -
  ML_val \<open>(CLT_Cases.run_all \<^context>; CLT_Cases.check ())\<close>
  show ?thesis ..
qed

end
