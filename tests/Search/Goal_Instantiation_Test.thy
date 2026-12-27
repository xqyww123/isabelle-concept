theory Goal_Instantiation_Test
  imports Search_Values_Test
begin

text \<open>The instantiation of the schematic variables of a goal by concept_fact
  (ai-artifacts/concept_goal_variables_design_2026-12-03_final.md, section 7: the tests to pin,
  and the experiments E1 (ii) and (iii), E2, E3, E6, E8, E10 and E11).

  The facts of a case are stated as the assumptions of a statement are (V.stating); the option
  auto_concept_extraction is on since Search_Test, so a concept fact among them is a concept
  fact of the context.  Everything is written to goal_instantiation_test.out in this directory,
  each line at once; an error is written instead of failing the theory, and the checks at the
  end then fail.\<close>

text \<open>The theories before this one switched the solver concept_fact off in the simpset.\<close>

declare [[concept_fact_solver_in_simp = true]]

axiomatization gi_q :: "'a grp \<Rightarrow> bool"
    and gi_rel :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
    and gi_kt :: "'a grp \<Rightarrow> 'a grp"
    and gi_f :: "'a grp \<Rightarrow> 'a grp"
    and gi_lib :: "'a grp"
    and gi_sb :: "'a set \<Rightarrow> 'a grp \<Rightarrow> bool"
    and gi_img :: "'a set \<Rightarrow> 'a set"
    and gi_big :: "'a set \<Rightarrow> bool"
    and gi_qq :: "'a mon \<Rightarrow> bool"
    and gi_quot :: "'a grp \<Rightarrow> 'a grp"
    and gi_in :: "'a grp \<Rightarrow> bool"
  where gi_kt_grp: "grp (gi_kt G)"
    and gi_f_cgrp: "cgrp K \<Longrightarrow> cgrp (gi_f K)"
    and gi_lib_grp: "grp gi_lib"
    and gi_img_big: "grp G \<Longrightarrow> gi_sb I G \<Longrightarrow> gi_big (gi_img I)"
    and gi_in_grp: "gi_in G \<Longrightarrow> grp G"

text \<open>gi_lib_grp stands for an instance of a library: a fact of the theory.  gi_in_grp is
  declared an extraction rule further down (E10).\<close>

declare gi_kt_grp [concept_intro] and gi_f_cgrp [concept_intro] and gi_lib_grp [concept_intro]

text \<open>For the cases of the code review of 2026-12-03 (concept_B_code_review_2026-12-03c): a simp
  rule whose first condition is a concept fact of mon with a variable of its own; a structure
  made of two; a family of groups over nat.\<close>

axiomatization gi_msb :: "'a set \<Rightarrow> 'a mon \<Rightarrow> bool"
    and gi_mimg :: "'a set \<Rightarrow> 'a set"
    and gi_mbig :: "'a set \<Rightarrow> bool"
    and gi_two :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
    and gi_fn :: "nat \<Rightarrow> 'a grp"
    and gi_all :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> bool"
    and gi_fam :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
  where gi_mimg_big: "mon M \<Longrightarrow> gi_msb I M \<Longrightarrow> gi_mbig (gi_mimg I)"

ML \<open>
structure GI =
struct

(** the output **)

val out_path =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "goal_instantiation_test.out");

val lines = Unsynchronized.ref ([]: string list);

(*the file is written again after every line: a later failure loses nothing*)
fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

val results = Unsynchronized.ref ([]: (string * string) list);

(*a case that must not stop the theory: its error is written instead*)
fun case_of label f =
  let
    val text =
      \<^try>\<open>Timeout.apply (Time.fromSeconds 60) f ()
        catch exn => "ERROR " ^ Runtime.exn_message exn\<close>;
  in out (label ^ ": " ^ text); Unsynchronized.change results (cons (label, text)) end;


(** the cases **)

val stating = V.stating;

fun init ctxt s = Goal.init (Thm.cterm_of ctxt (S.goal ctxt s));

(*the assumption of the context with the proposition s*)
fun fact ctxt s =
  the (find_first (fn th => Thm.prop_of th aconv S.goal ctxt s) (Assumption.all_prems_of ctxt));

fun subgoals ctxt st = "[" ^ space_implode "; " (map (S.show ctxt) (Thm.prems_of st)) ^ "]";

(*a state: its conclusion, and the subgoals that it has left*)
fun state ctxt st =
  S.show ctxt (Logic.unprotect (Thm.concl_of st)) ^
  (if Thm.no_prems st then "" else " " ^ subgoals ctxt st);

fun states ctxt sts = "[" ^ space_implode " | " (map (state ctxt) sts) ^ "]";

fun method instantiate ctxt =
  Concept_Fact.concept_fact_tac
    {instantiate = instantiate, conditions = true, max_distance = NONE, warn_goal_limit = false}
    ctxt;

(*every state of the method on the goal s*)
fun by_method instantiate ctxt s =
  states ctxt (Seq.list_of (method instantiate ctxt 1 (init ctxt s)));

(*the first state of a tactic on the goal s*)
fun first_state ctxt tac s =
  (case Seq.pull (tac (init ctxt s)) of
    SOME (st, _) => state ctxt st
  | NONE => "failed");

(*whether the first state of a tactic on the goal s has no subgoal; leaves: with the subgoals*)
fun proved' detailed ctxt tac s =
  (case Seq.pull (tac (init ctxt s)) of
    SOME (st, _) =>
      if Thm.no_prems st then "proved"
      else if detailed then "open " ^ subgoals ctxt st
      else "open"
  | NONE => "failed");
val proves = proved' false;
val leaves = proved' true;

val traced = Config.put Concept_Type.trace true;

(*the lines that concept_fact traces of its instantiations while f runs, without the indexes of
  the schematic variables*)
fun instantiation_trace f =
  S.traced f
  |> filter (String.isSubstring "is proved by instantiating")
  |> map V.without_indexes |> distinct (op =) |> space_implode " ;; ";

fun exI_conjI ctxt = resolve_tac ctxt @{thms exI} 1 THEN resolve_tac ctxt @{thms conjI} 1;

val one_group = "grp (?G :: 'a grp)";
val long_and_short = "grp (gi_fam (\<lambda>n. Kn n)) \<Longrightarrow> grp (gi_fam (?F :: nat \<Rightarrow> 'a grp))";

fun run_main ctxt =
  let val st = stating in
    (*the newest fact first, then the other (the pin: order reversed)*)
    case_of "two facts, newest first" (fn () =>
      by_method true (st ["grp H1", "grp H2"] ctxt) one_group);
    (*mon M before what grp H gives along the view of its major parent, though grp H is newer
      (the pin: fewer rules first removed)*)
    case_of "fewer rules first" (fn () =>
      by_method true (st ["mon M", "grp H"] ctxt) "mon (?S :: 'a mon)");
    (*the goal holds as it stands, by gi_kt_grp: its variable stays (the pin: the search on the
      goal as it stands skipped)*)
    case_of "the goal as it stands" (fn () =>
      by_method true (st ["grp (gi_kt H1)"] ctxt) "grp (gi_kt (?G :: 'a grp))");
    (*gi_lib_grp is a fact of the theory, no source (the pin: the static part made a source)*)
    case_of "a fact of a theory" (fn () => by_method true ctxt one_group);
    (*no instantiation below the rule gi_f_cgrp (the pin: values below rules)*)
    case_of "no instantiation below a rule" (fn () =>
      by_method true (st ["cgrp H3"] ctxt) "cgrp (gi_f (?G :: 'a grp))");
    (*gi_q H2 fails, and the method gives H1 next (the pin: the sequence cut to one)*)
    case_of "the second instantiation" (fn () =>
      let val ctxt' = st ["grp H1", "grp H2", "gi_q H1"] ctxt in
        proves ctxt'
          (exI_conjI ctxt' THEN method true ctxt' 1 THEN
            resolve_tac ctxt' [fact ctxt' "gi_q H1"] 1)
          "\<exists>G :: 'a grp. grp G \<and> gi_q G"
      end);
    (*clarsimp ends with the safe solvers, which instantiate nothing (the pin: the safe solver
      instantiates)*)
    case_of "clarsimp keeps the variable" (fn () =>
      let val ctxt' = st ["grp H1"] ctxt
      in first_state ctxt' (clarsimp_tac ctxt' 1) one_group end);
    (*E8: the safe solver closes what the search proves without instantiation*)
    case_of "E8: clarsimp with the safe solver" (fn () =>
      let val ctxt' = st ["grp H"] ctxt
      in proves ctxt' (clarsimp_tac ctxt' 1) "mon (grp.mon H)" end);
    case_of "E8: clarsimp without the safe solver" (fn () =>
      let
        val ctxt' = st ["grp H"] ctxt;
        val (unsafe, safe) = Simplifier.solvers ctxt';
        val ctxt'' =
          Simplifier.put_solvers
            (unsafe, filter_out (fn s => Simplifier.solver_name s = "concept_fact") safe) ctxt';
      in proves ctxt'' (clarsimp_tac ctxt'' 1) "mon (grp.mon H)" end);
    (*the attribute proves a proposition for every value of its variables (the pin: the
      attribute instantiates)*)
    case_of "the attribute keeps the variable" (fn () =>
      let val ctxt' = st ["grp H1"] ctxt in
        (case try (Concept_Fact.prove_proposition ctxt') (one_group, Position.none) of
          SOME th => S.show ctxt' (Thm.prop_of th)
        | NONE => "failed")
      end);
    (*the pin: the argument instantiate ignored*)
    case_of "instantiate false" (fn () =>
      by_method false (st ["grp H1", "grp H2"] ctxt) one_group);
    (*without instantiate, a conclusion that holds as it stands is still proved, and its
      variable stays: by the method, and by the safe solver in clarsimp*)
    case_of "instantiate false, the goal as it stands" (fn () =>
      by_method false (st ["grp H1"] ctxt) "grp (gi_kt (?G :: 'a grp))");
    case_of "clarsimp proves the goal as it stands" (fn () =>
      first_state ctxt (clarsimp_tac ctxt 1) "grp (gi_kt (?G :: 'a grp))");
    (*The cache of simp's premises changes nothing.  The premise grp H1 \<and> cgrp H2 gives facts
      of different concepts.  Where the premise entered the proof with auto_concept_extraction
      off, the run merges the work that its premise registration holds; where it is a premise
      of the goal alone, the run takes it apart itself.  The fact grp H3 is taken in after the
      premise has entered, so that the data of the run are not those under which the work was
      done: the work is merged, not taken from the memo of the merges.  A solver of the test
      assumes the premises of the last subgoal and reads the concept facts of its context that
      give a fact of the base concept, newest first: the same in both runs (the pin: the arrivals of
      merged work numbered concept by concept)*)
    case_of "the cache keeps the order of arrival" (fn () =>
      let
        val off = Config.put Concept_Reasoner.auto_extraction false ctxt;
        val prem = "grp H1 \<and> cgrp H2";
        fun then_h3 ctxt' =
          Config.put Concept_Reasoner.auto_extraction false
            (st ["grp H3"] (Config.put Concept_Reasoner.auto_extraction true ctxt'));
        val registered = then_h3 (st [prem] off);
        val plain = then_h3 off;
        fun facts_seen ctxt' tac goal =
          let
            val base = Concept_Type.base_name (Proof_Context.theory_of ctxt');
            val seen = Unsynchronized.ref ([]: string list);
            (*the premises of the last subgoal assumed as the solver concept_fact assumes
              them*)
            val spy =
              Simplifier.mk_solver "spy" (fn ctxt'' =>
                Subgoal.FOCUS_PREMS (fn {context, prems, ...} =>
                  let
                    val assumed =
                      fold (fn prem =>
                        #2 o Simplifier.mksimps_context prem #> Simplifier.add_prems [prem])
                        prems context;
                  in
                    seen :=
                      map (S.show assumed o #1)
                        (Concept_Reasoner.context_facts {stated = true} assumed base @
                          Concept_Reasoner.context_facts {stated = false} assumed base);
                    no_tac
                  end) ctxt'');
            val ctxt'' = Simplifier.add_unsafe_solver spy ctxt';
            val _ = Seq.pull (tac ctxt'' (init ctxt'' goal));
          in space_implode "; " (! seen) end;
        val merged =
          facts_seen registered (fn ctxt' =>
            Method.insert_tac ctxt' [fact registered prem] 1 THEN asm_full_simp_tac ctxt' 1)
            "gi_q H1";
        val taken_apart =
          facts_seen plain (fn ctxt' => asm_full_simp_tac ctxt' 1) (prem ^ " \<Longrightarrow> gi_q H1");
        val registration =
          space_implode "," (sort_strings (map #2 (Concept_Reasoner.premise_registrations registered)));
      in
        (if merged = taken_apart then "the same" else "DIFFERENT: " ^ taken_apart) ^
        "; the premise registrations: " ^ registration ^ "; " ^ merged
      end);
    (*a premise of the subgoal and a fact of the context give one state (the pin:
      distinct_states removed)*)
    case_of "one instantiation from two sources" (fn () =>
      by_method true (st ["grp H1"] ctxt) ("grp H1 \<Longrightarrow> " ^ one_group));
    (*the same where the two sources write it eta-long and eta-short, and what the trace says*)
    case_of "one instantiation from two sources, eta-long and eta-short" (fn () =>
      by_method true (st ["grp (gi_fam Kn)"] ctxt) long_and_short);
    case_of "the trace, one instantiation, eta-long and eta-short" (fn () =>
      let val ctxt' = traced (st ["grp (gi_fam Kn)"] ctxt) in
        instantiation_trace (fn () => Seq.list_of (method true ctxt' 1 (init ctxt' long_and_short)))
      end);
    (*the unsafe solver in the user's simp instantiates; the option takes it out*)
    case_of "simp instantiates" (fn () =>
      let val ctxt' = st ["grp H1"] ctxt
      in first_state ctxt' (asm_full_simp_tac ctxt' 1) one_group end);
    case_of "simp, the solver switched off" (fn () =>
      let val ctxt' = st ["grp H1"] ctxt |> Config.put Concept_Fact.solver_in_simp false
      in first_state ctxt' (asm_full_simp_tac ctxt' 1) one_group end);
    (*the texts of the trace*)
    case_of "the trace, one instantiation" (fn () =>
      let val ctxt' = traced (st ["grp H1"] ctxt) in
        instantiation_trace (fn () => Seq.list_of (method true ctxt' 1 (init ctxt' one_group)))
      end);
    case_of "the trace, two instantiations" (fn () =>
      let val ctxt' = traced (st ["grp H1", "grp H2"] ctxt) in
        instantiation_trace (fn () => Seq.list_of (method true ctxt' 1 (init ctxt' one_group)))
      end);
    (*E1: the first phase of auto takes grp ?G first, and the unsafe solver gives it the newest
      group; gi_rel ?G K1 is then left at H2 (ii), or closed at H1 (iii)*)
    case_of "E1 (ii): the groups in the order H1, H2" (fn () =>
      let val ctxt' = st ["grp H1", "grp H2", "gi_rel H1 K1"] ctxt in
        leaves ctxt'
          (exI_conjI ctxt' THEN ALLGOALS (Method.insert_tac ctxt' [fact ctxt' "gi_rel H1 K1"])
            THEN auto_tac ctxt')
          "\<exists>G :: 'a grp. gi_rel G K1 \<and> grp G"
      end);
    case_of "E1 (iii): the groups in the order H2, H1" (fn () =>
      let val ctxt' = st ["grp H2", "grp H1", "gi_rel H1 K1"] ctxt in
        leaves ctxt'
          (exI_conjI ctxt' THEN ALLGOALS (Method.insert_tac ctxt' [fact ctxt' "gi_rel H1 K1"])
            THEN auto_tac ctxt')
          "\<exists>G :: 'a grp. gi_rel G K1 \<and> grp G"
      end);
    (*E3: the fact as it came in before its form, which the selector Simpset rewrote with
      okcore_eq; then what cgrp (center G) gives (the pin: the form taken in place of the written
      theorem)*)
    case_of "E3: the written term" (fn () =>
      by_method true (st ["cgrp (center G)", "grp (sub G (okcore G))"] ctxt)
        "grp (?X :: 'a grp)");
    (*E6 (i): the condition grp ?G of gi_img_big gets G2 first, and G1, which gi_sb I G1 needs,
      on backtracking*)
    case_of "E6 (i): the rule fires" (fn () =>
      let
        val ctxt' =
          st ["grp G1", "grp G2", "gi_sb I G1"] ctxt |> Simplifier.add_simp @{thm gi_img_big};
      in
        proves ctxt'
          (Method.insert_tac ctxt' [fact ctxt' "gi_sb I G1"] 1 THEN asm_full_simp_tac ctxt' 1)
          "gi_big (gi_img I)"
      end);
    case_of "E6 (i): the trace" (fn () =>
      let
        val ctxt' =
          st ["grp G1", "grp G2", "gi_sb I G1"] ctxt |> Simplifier.add_simp @{thm gi_img_big}
          |> traced;
        val tac =
          Method.insert_tac ctxt' [fact ctxt' "gi_sb I G1"] 1 THEN asm_full_simp_tac ctxt' 1;
      in instantiation_trace (fn () => Seq.pull (tac (init ctxt' "gi_big (gi_img I)"))) end);
    (*E6 (ii): HOL's unsafe solver gives G1 from the premise grp G1, and concept_fact is not
      asked: the rule does not fire*)
    case_of "E6 (ii): the rule does not fire" (fn () =>
      let val ctxt' = st ["grp G2"] ctxt |> Simplifier.add_simp @{thm gi_img_big} in
        proves ctxt' (asm_full_simp_tac ctxt' 1)
          "grp G1 \<Longrightarrow> gi_sb I G2 \<Longrightarrow> gi_big (gi_img I)"
      end);
    (*E10 (ii): a fact of the context that the theory has too stays a source*)
    case_of "E10 (ii): a fact that the theory has too" (fn () =>
      by_method true (st ["grp (gi_lib :: 'a grp)"] ctxt) one_group);
    (*E10 (iii), before gi_in_grp is an extraction rule*)
    case_of "E10 (iii): before the extraction rule" (fn () =>
      by_method true (st ["gi_in H4"] ctxt) one_group);
    (*E11: resolution lifts over the parameter*)
    case_of "E11: a parameter" (fn () =>
      by_method true (st ["grp H"] ctxt) "\<And>y::nat. grp (?G y :: 'a grp)");
    case_of "E11: a fact with a variable of its own" (fn () =>
      by_method true (st ["\<forall>i. grp (Kn i)"] ctxt) "\<And>y::nat. grp (?G y :: 'a grp)")
  end;

val claim = "\<exists>M :: 'a mon. mon M \<and> gi_qq M";

(*case 3 by the method in the block of grp*)
fun block_method label ctxt =
  case_of label (fn () =>
    let val ctxt' = stating ["gi_qq (grp.mon \<S>)"] ctxt in
      Seq.list_of ((exI_conjI ctxt' THEN method true ctxt' 1) (init ctxt' claim))
      |> map (subgoals ctxt') |> space_implode " | "
    end);

(*case 3, E2: in the block of grp, monoid ?M from the axiom grp \<S> along the view of its major
  parent*)
fun run_block ctxt =
  let
    val ctxt' = stating ["gi_qq (grp.mon \<S>)"] ctxt;
    val qq = fact ctxt' "gi_qq (grp.mon \<S>)";
    (*a second monoid, after the axiom of the block*)
    val ctxt'' = stating ["grp (gi_quot \<S>)"] ctxt';
  in
    case_of "case 3: auto" (fn () =>
      proves ctxt' (Method.insert_tac ctxt' [qq] 1 THEN auto_tac ctxt') claim);
    block_method "case 3: the method" ctxt;
    case_of "case 3: the trace" (fn () =>
      let val ctxt''' = traced ctxt' in
        instantiation_trace (fn () =>
          Seq.list_of (method true ctxt''' 1 (init ctxt''' "mon (?M :: 'a mon)")))
      end);
    case_of "case 3: blast" (fn () =>
      proves ctxt' (Method.insert_tac ctxt' [qq] 1 THEN blast_tac ctxt' 1) claim);
    case_of "case 3: clarsimp" (fn () =>
      proves ctxt' (Method.insert_tac ctxt' [qq] 1 THEN clarsimp_tac ctxt' 1) claim);
    (*the newer monoid first*)
    case_of "case 3, a second monoid: the method" (fn () =>
      Seq.list_of ((exI_conjI ctxt'' THEN method true ctxt'' 1) (init ctxt'' claim))
      |> map (subgoals ctxt'') |> space_implode " | ");
    (*auto opens the existential itself and backtracks into the second instantiation*)
    case_of "case 3, a second monoid: auto" (fn () =>
      proves ctxt'' (Method.insert_tac ctxt'' [qq] 1 THEN auto_tac ctxt'') claim);
    (*the conjunction split before auto, the fact chained: the first phase of auto works from
      the last subgoal and keeps the first instantiation of each.  With gi_qq ?M last, HOL's
      unsafe solver instantiates ?M from the chained fact, and mon of that is proved; with
      mon ?M last, concept_fact instantiates ?M to the newer monoid, and gi_qq of it is left*)
    case_of "case 3, a second monoid: the conjunction split first" (fn () =>
      leaves ctxt''
        (exI_conjI ctxt'' THEN ALLGOALS (Method.insert_tac ctxt'' [qq]) THEN auto_tac ctxt'')
        claim);
    case_of "case 3, a second monoid: the conjunction split first, the concept fact last"
      (fn () =>
        leaves ctxt''
          (exI_conjI ctxt'' THEN ALLGOALS (Method.insert_tac ctxt'' [qq]) THEN auto_tac ctxt'')
          "\<exists>M :: 'a mon. gi_qq M \<and> mon M")
  end;

(*E10 (i) and (iii): after a rule and an instance of a library, and an extraction rule*)
fun run_after ctxt =
  (case_of "E10 (i): two facts, newest first, the library grown" (fn () =>
    by_method true (stating ["grp H1", "grp H2"] ctxt) one_group);
   case_of "E10 (iii): after the extraction rule" (fn () =>
    by_method true (stating ["gi_in H4"] ctxt) one_group));

(*the checks: every case gave what is expected of it; a failed one fails the theory*)
fun check () =
  let
    fun trace_line goal items =
      "concept_fact: the goal \"" ^ goal ^
      "\" is proved by instantiating its schematic variables; " ^ items;
    val expected =
     [("two facts, newest first", "[grp H2 | grp H1]"),
      ("fewer rules first", "[mon M | mon (grp.mon H)]"),
      ("the goal as it stands", "[grp (gi_kt ?G)]"),
      ("a fact of a theory", "[]"),
      ("no instantiation below a rule", "[]"),
      ("the second instantiation", "proved"),
      ("clarsimp keeps the variable", "grp ?G [grp ?G]"),
      ("E8: clarsimp with the safe solver", "proved"),
      ("E8: clarsimp without the safe solver", "open"),
      ("the attribute keeps the variable", "failed"),
      ("instantiate false", "[]"),
      ("instantiate false, the goal as it stands", "[grp (gi_kt ?G)]"),
      ("clarsimp proves the goal as it stands", "grp (gi_kt ?G)"),
      ("the cache keeps the order of arrival",
        "the same; the premise registrations: done,worked; cgrp H2; grp H1; grp H3"),
      ("one instantiation from two sources", "[grp H1 \<Longrightarrow> grp H1]"),
      ("one instantiation from two sources, eta-long and eta-short",
        "[grp (gi_fam Kn) \<Longrightarrow> grp (gi_fam Kn)]"),
      ("the trace, one instantiation, eta-long and eta-short",
        trace_line "grp (gi_fam ?F)"
          "1 instantiation is found: \"?F := Kn\" from the fact \"grp (gi_fam Kn)\""),
      ("simp instantiates", "grp H1"),
      ("simp, the solver switched off", "grp ?G [grp ?G]"),
      ("the trace, one instantiation",
        trace_line "grp ?G" "1 instantiation is found: \"?G := H1\" from the fact \"grp H1\""),
      ("the trace, two instantiations",
        trace_line "grp ?G"
          ("2 instantiations are found, in this order: \"?G := H2\" from the fact \"grp H2\"; " ^
            "\"?G := H1\" from the fact \"grp H1\"")),
      ("E1 (ii): the groups in the order H1, H2",
        "open [gi_rel H1 K1 \<Longrightarrow> gi_rel H2 K1]"),
      ("E1 (iii): the groups in the order H2, H1", "proved"),
      ("E3: the written term",
        "[grp (sub G (okcore G)) | grp (sub G (mon.carrier (grp.mon G))) | grp (center G)]"),
      ("E6 (i): the rule fires", "proved"),
      ("E6 (i): the trace",
        trace_line "grp ?G"
          ("2 instantiations are found, in this order: \"?G := G2\" from the fact \"grp G2\"; " ^
            "\"?G := G1\" from the fact \"grp G1\"")),
      ("E6 (ii): the rule does not fire", "open"),
      ("E10 (ii): a fact that the theory has too", "[grp gi_lib]"),
      ("E10 (iii): before the extraction rule", "[]"),
      ("E11: a parameter", "[\<And>y. grp H]"),
      ("E11: a fact with a variable of its own", "[\<And>y. grp (Kn ?x)]"),
      ("case 3: auto", "proved"),
      ("case 3: the method", "[gi_qq (grp.mon \<S>)]"),
      ("case 3: the trace",
        trace_line "mon ?M"
          "1 instantiation is found: \"?M := grp.mon \<S>\" from the fact \"grp \<S>\""),
      ("case 3: blast", "failed"),
      ("case 3: clarsimp", "open"),
      ("case 3, a second monoid: the method",
        "[gi_qq (grp.mon (gi_quot \<S>))] | [gi_qq (grp.mon \<S>)]"),
      ("case 3, a second monoid: auto", "proved"),
      ("case 3, a second monoid: the conjunction split first", "proved"),
      ("case 3, a second monoid: the conjunction split first, the concept fact last",
        "open [gi_qq (grp.mon \<S>) \<Longrightarrow> gi_qq (grp.mon (gi_quot \<S>))]"),
      ("E10 (i): two facts, newest first, the library grown", "[grp H2 | grp H1]"),
      ("E10 (i): case 3, the method, the library grown", "[gi_qq (grp.mon \<S>)]"),
      ("E10 (iii): after the extraction rule", "[grp H4]")];
    fun shown label =
      (case AList.lookup (op =) (! results) label of
        SOME text => text
      | NONE => "no result");
  in
    (case filter (fn (label, text) => shown label <> text) expected of
      [] => ()
    | bad =>
        error (cat_lines (maps (fn (label, _) =>
          ["Failed check: " ^ label ^ ":", "  " ^ shown label]) bad)))
  end;

end
\<close>

text \<open>The cases outside a block, in one proof.\<close>

ML \<open>
structure GR =
struct

open GI;

(*the goal grp (gi_two G ?z) under a premise C (gi_two ?z ?z)*)
fun two_premise C = C ^ " (gi_two ?z ?z) \<Longrightarrow> grp (gi_two (G :: 'a grp) ?z)";

(*a premise with a variable that the goal does not have*)
val own_premise = "grp (?M :: 'a grp) \<Longrightarrow> grp (gi_two (G :: 'a grp) ?N)";

(*every state of assumption on the goal s*)
fun by_assumption ctxt s = states ctxt (Seq.list_of (assume_tac ctxt 1 (init ctxt s)));

(*the cases that the code review of the merged instantiation asked for, and premises with
  schematic variables*)
fun run ctxt =
  let val st = stating in
    (*the goal is tried through its form: the fact is written with mon.carrier (grp.mon G), the
      goal with okcore G, which the selector Simpset makes the same once cgrp (center G) is
      known*)
    case_of "review: the goal through its form" (fn () =>
      by_method true
        (st ["cgrp (center G)", "grp (sub H (mon.carrier (grp.mon G)))"] ctxt)
        "grp (sub (?Y :: 'a grp) (okcore G))");
    (*the source comes first, the writing of the goal last: the premise of the subgoal fits the
      goal through its form only, the fact of the context as the goal is written; the premise
      gives the first instantiation all the same*)
    case_of "review: a premise through the form before the context as written" (fn () =>
      by_method true (st ["cgrp (center G)", "grp (sub K1 (okcore G))"] ctxt)
        "grp (sub H (mon.carrier (grp.mon G))) \<Longrightarrow> grp (sub (?X :: 'a grp) (okcore G))");
    (*a premise of the subgoal before a fact of the context, though the fact gives the goal by
      fewer rules*)
    case_of "review: a premise before the context" (fn () =>
      by_method true (st ["mon M"] ctxt) "grp H \<Longrightarrow> mon (?S :: 'a mon)");
    (*a premise whose form the context has already is passed over when the premises are taken
      apart: the premise as it is written comes from the premises of the subgoal alone*)
    case_of "review: a premise as it is written" (fn () =>
      by_method true
        (st ["cgrp (center G)", "grp (sub G (mon.carrier (grp.mon G)))"] ctxt)
        "grp (sub G (okcore G)) \<Longrightarrow> grp (?X :: 'a grp)");
    (*the premises of the simplifier are a source at a solver, before the context: grp H, which
      simp has assumed, gives mon (grp.mon H) by one rule, and comes before mon M of the context,
      which is the goal at no rule*)
    case_of "review: the premises of the simplifier" (fn () =>
      let
        val ctxt' = traced (st ["mon M"] ctxt |> Simplifier.add_simp @{thm gi_mimg_big});
        val goal = "grp H \<Longrightarrow> gi_msb I (grp.mon H) \<Longrightarrow> gi_mbig (gi_mimg I)";
        val closed = Unsynchronized.ref "";
        val line =
          instantiation_trace (fn () =>
            closed :=
              (case Seq.pull (asm_full_simp_tac ctxt' 1 (init ctxt' goal)) of
                SOME (st', _) => if Thm.no_prems st' then "proved" else "open"
              | NONE => "failed"));
      in ! closed ^ "; " ^ line end);
    (*the part of a premise that simp assumes: grp H1 is there as a masked fact of the premise
      alone, and simp instantiates the goal with it*)
    case_of "review: the part of a premise that simp assumes" (fn () =>
      first_state ctxt (asm_full_simp_tac ctxt 1)
        "grp H1 \<and> gi_q H2 \<Longrightarrow> grp (?G :: 'a grp)");
    (*two variables in one instantiation: separated by a comma*)
    case_of "review: two variables in one instantiation" (fn () =>
      let val ctxt' = traced (st ["grp (gi_two H1 H2)"] ctxt) in
        instantiation_trace (fn () =>
          Seq.list_of
            (method true ctxt' 1
              (init ctxt' "grp (gi_two (?A :: 'a grp) (?B :: 'a grp))")))
      end);
    (*one fact with two unifiers: ?F n against gi_fn n has the unifiers gi_fn and %x. gi_fn n;
      the states differ, since ?F stands in the other subgoal too, and each item of the trace
      says the instantiation of its own state*)
    case_of "review: two unifiers of one fact" (fn () =>
      let val ctxt' = traced (st ["grp (gi_fn n :: 'a grp)"] ctxt) in
        instantiation_trace (fn () =>
          Seq.list_of
            ((exI_conjI ctxt' THEN method true ctxt' 1)
              (init ctxt' "\<exists>F :: nat \<Rightarrow> 'a grp. grp (F n) \<and> gi_all F")))
      end);
    (*a premise of the subgoal that has schematic variables is resolved with the goal in the
      variables of the state, as assumption resolves it: a variable that both have, along no rule
      and along a parent edge, where assumption gives nothing; before a fact of the context; and a
      variable that the premise alone has*)
    case_of "a premise with a variable of the goal" (fn () =>
      by_method true ctxt (two_premise "grp"));
    case_of "a premise with a variable of the goal: assumption" (fn () =>
      by_assumption ctxt (two_premise "grp"));
    case_of "a premise with a variable of the goal, a parent edge" (fn () =>
      by_method true ctxt (two_premise "cgrp"));
    case_of "a premise with a variable of the goal, a parent edge: assumption" (fn () =>
      by_assumption ctxt (two_premise "cgrp"));
    case_of "a premise with a variable of the goal before the context" (fn () =>
      by_method true (st ["grp (gi_two G H1)"] ctxt) (two_premise "cgrp"));
    case_of "a premise with a variable of its own" (fn () =>
      by_method true ctxt own_premise);
    (*the trace says the value of that variable, which the goal does not have*)
    case_of "a premise with a variable of its own, the trace" (fn () =>
      let val ctxt' = traced ctxt in
        instantiation_trace (fn () =>
          Seq.list_of (method true ctxt' 1 (init ctxt' own_premise)))
      end);
    (*the unsafe solver of simp takes the value too, where HOL's has no rule for a parent edge*)
    case_of "a premise with a variable of the goal, a parent edge, by simp" (fn () =>
      first_state ctxt (asm_full_simp_tac ctxt 1) (two_premise "cgrp"))
  end;

(*the checks of these cases.  merged: the changes after the review are in the code (for each
  candidate the goal as written, then its form; each item of the trace read off its own state);
  without them the two cases that need them are written out and not checked*)
fun check {merged} =
  let
    fun trace_line goal items =
      "concept_fact: the goal \"" ^ goal ^
      "\" is proved by instantiating its schematic variables; " ^ items;
    val premise = "grp (sub H (mon.carrier (grp.mon G)))";
    val written = "grp (sub G (okcore G))";
    fun at_G C = "[" ^ C ^ " (gi_two G G) \<Longrightarrow> grp (gi_two G G)]";
    val now =
     [("review: the goal through its form", "[grp (sub H (okcore G))]"),
      ("review: a premise before the context",
        "[grp H \<Longrightarrow> mon (grp.mon H) | grp H \<Longrightarrow> mon M]"),
      ("review: a premise as it is written",
        "[" ^ written ^ " \<Longrightarrow> grp (sub G (okcore G)) | " ^
          written ^ " \<Longrightarrow> grp (sub G (mon.carrier (grp.mon G))) | " ^
          written ^ " \<Longrightarrow> grp (center G)]"),
      ("review: the premises of the simplifier",
        "proved; " ^
          trace_line "mon ?M"
            ("2 instantiations are found, in this order: \"?M := grp.mon H\" from the fact " ^
              "\"grp H\"; \"?M := M\" from the fact \"mon M\"")),
      ("review: the part of a premise that simp assumes",
        "grp H1 \<and> gi_q H2 \<Longrightarrow> grp H1"),
      ("review: two variables in one instantiation",
        trace_line "grp (gi_two ?A ?B)"
          ("1 instantiation is found: \"?A := H1\", \"?B := H2\" from the fact " ^
            "\"grp (gi_two H1 H2)\"")),
      ("a premise with a variable of the goal", at_G "grp"),
      ("a premise with a variable of the goal: assumption", at_G "grp"),
      ("a premise with a variable of the goal, a parent edge", at_G "cgrp"),
      ("a premise with a variable of the goal, a parent edge: assumption", "[]"),
      ("a premise with a variable of the goal before the context",
        "[cgrp (gi_two G G) \<Longrightarrow> grp (gi_two G G) | " ^
          "cgrp (gi_two H1 H1) \<Longrightarrow> grp (gi_two G H1)]"),
      ("a premise with a variable of its own",
        "[grp (gi_two G ?N) \<Longrightarrow> grp (gi_two G ?N)]"),
      ("a premise with a variable of its own, the trace",
        trace_line "grp (gi_two G ?N)"
          "1 instantiation is found: \"?M := gi_two G ?N\" from the fact \"grp ?M\""),
      ("a premise with a variable of the goal, a parent edge, by simp",
        "cgrp (gi_two G G) \<Longrightarrow> grp (gi_two G G)")];
    val after_merge =
     [("review: a premise through the form before the context as written",
        "[" ^ premise ^ " \<Longrightarrow> grp (sub H (okcore G)) | " ^
          premise ^ " \<Longrightarrow> grp (sub K1 (okcore G))]"),
      ("review: two unifiers of one fact",
        trace_line "grp (?F n)"
          ("2 instantiations are found, in this order: \"?F := gi_fn\" from the fact " ^
            "\"grp (gi_fn n)\"; \"?F := \<lambda>a. gi_fn n\" from the fact \"grp (gi_fn n)\""))];
    fun shown label =
      (case AList.lookup (op =) (! results) label of
        SOME text => text
      | NONE => error ("Failed check: no result for " ^ label));
    fun one (label, expected) =
      if shown label = expected then ()
      else error ("Failed check: " ^ label ^ ":\n  " ^ shown label);
  in List.app one (now @ (if merged then after_merge else [])) end;

end;
\<close>

lemma
  fixes G H H1 H2 K1 :: "'a grp" and M :: "'a mon" and I :: "'a set" and n :: nat
  shows True
proof -
  ML_val \<open>GR.run \<^context>\<close>
  show ?thesis ..
qed

lemma
  fixes G G1 G2 H H1 H2 H3 H4 K1 :: "'a grp" and M :: "'a mon" and I :: "'a set"
    and Kn :: "nat \<Rightarrow> 'a grp"
  shows True
proof -
  ML_val \<open>GI.run_main \<^context>\<close>
  show ?thesis ..
qed

text \<open>Case 3 and E2: the block of grp, whose axiom is grp \<S>.\<close>

context grp begin
lemma shows True
proof -
  ML_val \<open>GI.run_block \<^context>\<close>
  show ?thesis ..
qed
end

text \<open>E10: the library grows by an instance and a rule; gi_in_grp becomes an extraction rule.
  The values from facts stay; the extraction rule adds one.\<close>

axiomatization gi_int :: "'a grp" and gi_prod :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
  where gi_int_grp: "grp gi_int"
    and gi_prod_grp: "grp A \<Longrightarrow> grp B \<Longrightarrow> grp (gi_prod A B)"

declare gi_int_grp [concept_intro] and gi_prod_grp [concept_intro]
declare gi_in_grp [concept_extraction]

lemma
  fixes H1 H2 H4 :: "'a grp"
  shows True
proof -
  ML_val \<open>GI.run_after \<^context>\<close>
  show ?thesis ..
qed

context grp begin
lemma shows True
proof -
  ML_val \<open>GI.block_method "E10 (i): case 3, the method, the library grown" \<^context>\<close>
  show ?thesis ..
qed
end

text \<open>The method in Isar: the second instantiation reached by backtracking; a schematic goal;
  the argument (no_inst), alone and before distance.\<close>

lemma
  fixes H1 H2 :: "'a grp"
  assumes h1: "grp H1" and h2: "grp H2" and q1: "gi_q H1"
  shows "\<exists>G :: 'a grp. grp G \<and> gi_q G"
  by (rule exI, rule conjI, concept_fact, rule q1)

schematic_goal
  fixes H1 :: "'a grp"
  assumes "grp H1"
  shows "grp (?G :: 'a grp)"
  by concept_fact

lemma
  fixes H :: "'a grp"
  assumes "grp H"
  shows "mon (grp.mon H)"
  by (concept_fact (no_inst))

lemma
  fixes H :: "'a grp"
  assumes "grp H"
  shows "mon (grp.mon H)"
  by (concept_fact (no_inst) distance: 2)

text \<open>(no_inst) on a goal that has a schematic variable: the method leaves the condition of pc
  with the variable, which the fact pv H2 then instantiates; without (no_inst) it would close
  the goal with the fact cgrp (wc H1), and the second step would have no subgoal.\<close>

schematic_goal
  fixes H1 H2 :: "'a grp"
  assumes "cgrp (wc H1)" and p2: "pv H2"
  shows "cgrp (wc (?K :: 'a grp))"
  apply (concept_fact (no_inst))
  by (rule p2)

text \<open>The checks, at the end.\<close>

ML \<open>GI.check ()\<close>

ML \<open>GR.check {merged = true}\<close>

end
