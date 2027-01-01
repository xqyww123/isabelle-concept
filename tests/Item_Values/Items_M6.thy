(*The eleven cases of M6 (CONCEPT_ITEM_RULES_PLAN.md 6 and test 6 of 13): the values that
  concept_fact gives goals with schematic variables after facts are handed over in various
  orders, and their order; the same under parallelism.  Each case's result is compared with the
  value pinned here, once with the cases run in sequence and once with them run concurrently;
  a case that differs fails the build.  The results go to items_m6.out next to this theory*)
theory Items_M6
  imports Concept_Item_Rules_Test.Items_Base
begin

text \<open>The constants that the cases name, beside pair and units of Items_Base: csb, a predicate
  that is no concept; Fu, an ordinary constant giving a twin (case 4); Fi, a family of twins
  (case 8); rr, a predicate (case 10); hold2 and its instance hinst2 (case 5, as in Items_Side3);
  trg and gxg (case 11, as in Items_More); T0 and t0 (case 6, as in Items_T2).\<close>

axiomatization csb :: "'a set \<Rightarrow> 'a group \<Rightarrow> bool"
  and Fu :: "'a group \<Rightarrow> 'a twin" and Fi :: "nat \<Rightarrow> 'a twin" and rr :: "'a group \<Rightarrow> bool"

concept 'a hold2 = h: "'a twin"

setup \<open>IT.inst "hinst2" ["'a"] "hold2" [("T", "'a twin")] [("h", "T")] ["twin T"]\<close>
setup \<open>IT.inst_facts "hinst2" [("hostt", "concept (hinst2 T) \<Longrightarrow> twin T")]
  "concept (hinst2 T) \<Longrightarrow> hold2 (hinst2 T)" "twin T \<Longrightarrow> hold2 (hinst2 T)"\<close>

axiomatization trg :: "'a group \<Rightarrow> 'a group"
concept 'a gxg = "'a group" + assumes gs: "Items_Base.monoid (group.monoid (trg \<S>))"

axiomatization T0 :: "nat twin" where t0: "twin T0"
declare t0 [concept_intro]

ML \<open>
structure M6 =
struct

structure R = Concept_Reasoner;

val vars =
  [("T", "'a twin"), ("H", "'a group"), ("G", "'a group"), ("K", "'a group"), ("I", "'a set"),
   ("M", "'a monoid"), ("D", "'a dec"), ("Qd", "'a quad"), ("Gr", "'a graded"), ("Hn", "nat group"),
   ("In", "nat set")];
fun fix ctxt =
  let val Ts = map (Syntax.read_typ ctxt o snd) vars in
    #2 (Proof_Context.add_fixes
      (map2 (fn (x, _) => fn T => (Binding.name x, SOME T, NoSyn)) vars Ts) ctxt)
  end;
val c0 = fix (Proof_Context.init_global \<^theory>);

fun assume facts ctxt =
  fold_map (fn s => fn c =>
    let val ([th], c') = Assumption.add_assumes [Thm.cterm_of c (IT.prop c s)] c
    in (th, c') end) facts ctxt;
(*the facts handed over together (extract_concepts), in the order given*)
fun hand facts ctxt = let val (ths, c) = assume facts ctxt in R.extract_concepts ths c end;
(*groups of facts handed over one group after the other*)
fun hands groups = fold hand groups;
(*a fact entered as Isar's assume enters it, with the option auto_concept_extraction*)
fun assumed auto s ctxt =
  ctxt |> Config.put R.auto_extraction auto |> Proof_Context.set_stmt true
  |> (fn c => #2 (Proof_Context.add_assms Assumption.assume_export
       [((Binding.name "f0", []), [(IT.prop c s, [])])] c))
  |> Proof_Context.restore_stmt ctxt;

fun init ctxt s = Goal.init (Thm.cterm_of ctxt (IT.prop ctxt s));
fun cf_tac ctxt =
  Concept_Fact.concept_fact_tac
    {instantiate = true, conditions = true, max_distance = NONE, warn_goal_limit = false} ctxt 1;
(*every state of concept_fact on the goal: the conclusions, in order*)
fun by_cf ctxt s =
  "result | concept_fact | " ^ s ^ " | " ^
    space_implode " ; " (map (IT.show ctxt o Thm.prop_of o Goal.conclude) (Seq.list_of (cf_tac ctxt (init ctxt s))));
(*the first state of a tactic: proved, or the subgoals it leaves, or failed*)
fun first ctxt label tacf s =
  "result | " ^ label ^ " | " ^ s ^ " | " ^
    (case Seq.pull (tacf ctxt (init ctxt s)) of
      SOME (st, _) =>
        if Thm.no_prems st then "proved: " ^ IT.show ctxt (Thm.prop_of (Goal.conclude st))
        else "open: " ^ space_implode " ; " (map (IT.show ctxt) (Thm.prems_of st))
    | NONE => "failed");
fun exI_conjI ctxt =
  resolve_tac ctxt (Proof_Context.get_thms ctxt "HOL.exI") 1 THEN
  resolve_tac ctxt (Proof_Context.get_thms ctxt "HOL.conjI") 1;
fun e1 ctxt = exI_conjI ctxt THEN auto_tac ctxt;
fun simp ctxt = asm_full_simp_tac ctxt 1;

val cg = "comm_group (?G :: 'a group)";

(*the cases, each with the result lines it gives*)
val cases: (string * (unit -> string list)) list =
 [("1: one theorem, twin T \<and> comm_group H", fn () =>
    let val c = hand ["twin T \<and> comm_group H"] c0
    in [by_cf c cg, first c "e1" e1 "csb I (twin.b T) \<Longrightarrow> \<exists>G. comm_group G \<and> csb I G"] end),
  ("2a: twin T and comm_group (twin.a T), handed over together", fn () =>
    [by_cf (hand ["twin T", "comm_group (twin.a T)"] c0) cg]),
  ("2b: comm_group (twin.a T) and twin T, handed over together", fn () =>
    [by_cf (hand ["comm_group (twin.a T)", "twin T"] c0) cg]),
  ("2c: twin T, then comm_group (twin.a T) restated", fn () =>
    [by_cf (hands [["twin T"], ["comm_group (twin.a T)"]] c0) cg]),
  ("2d: comm_group (twin.a T), then twin T", fn () =>
    [by_cf (hands [["comm_group (twin.a T)"], ["twin T"]] c0) cg]),
  ("3: comm_group G, comm_group K, then twin (pair G K)", fn () =>
    let val c = hands [["comm_group G", "comm_group K"], ["twin (pair G K)"]] c0
    in [by_cf c "comm_group (?X :: 'a group)", first c "e1" e1 "csb I K \<Longrightarrow> \<exists>X. comm_group X \<and> csb I X"] end),
  ("4: twin (Fu (units M)), Fu an ordinary constant", fn () =>
    [by_cf (hand ["twin (Fu (units M))"] c0) cg]),
  ("5a: hold2 (hinst2 T) (a moved item)", fn () =>
    [by_cf (hand ["hold2 (hinst2 T)"] c0) cg]),
  ("5b: twin T, then hold2 (hinst2 T)", fn () =>
    [by_cf (hands [["twin T"], ["hold2 (hinst2 T)"]] c0) cg]),
  ("5c: comm_group (twin.a T), then hold2 (hinst2 T)", fn () =>
    [by_cf (hands [["comm_group (twin.a T)"], ["hold2 (hinst2 T)"]] c0) cg]),
  ("6a: comm_group Hn, then twin T0 (a concept_intro fact of the theory)", fn () =>
    let val c = hands [["comm_group Hn"], ["twin T0"]] c0
    in [by_cf c "comm_group (?G :: nat group)", first c "e1" e1 "csb In (twin.b T0) \<Longrightarrow> \<exists>G. comm_group G \<and> csb In G"] end),
  ("6b: the subgoal twin T0 \<Longrightarrow> comm_group ?G", fn () =>
    [by_cf c0 "twin T0 \<Longrightarrow> comm_group (?G :: nat group)"]),
  ("6c: no fact handed over, comm_group ?G on nat", fn () =>
    [by_cf c0 "comm_group (?G :: nat group)"]),
  ("7a: twin T \<Longrightarrow> comm_group ?G by simp (the premise taken apart in the run)", fn () =>
    [first c0 "simp" simp "twin T \<Longrightarrow> comm_group (?G :: 'a group)"]),
  ("7b: the same, twin T entered with the premise work registered", fn () =>
    [first (assumed false "twin T" c0) "simp" simp "twin T \<Longrightarrow> comm_group (?G :: 'a group)"]),
  (*8a to 8a'': the type of Fi i is written; read alone, it gets a type variable of its own, not
    the 'a of the goal, which no context declares*)
  ("8a: \<And>i. twin (Fi i)", fn () =>
    [by_cf (hand ["\<And>i. twin (Fi i :: 'a twin)"] c0) "\<And>y::nat. comm_group (?G y :: 'a group)"]),
  ("8a': \<forall>i. twin (Fi i)", fn () =>
    [by_cf (hand ["\<forall>i. twin (Fi i :: 'a twin)"] c0) "\<And>y::nat. comm_group (?G y :: 'a group)"]),
  ("8a'': \<And>i. twin (Fi i), entered as Isar's assume enters it (auto_concept_extraction on)", fn () =>
    let val c = assumed true "\<And>i. twin (Fi i :: 'a twin)" c0
    in [by_cf c cg, by_cf c "\<And>y::nat. comm_group (?G y :: 'a group)"] end),
  ("8b: graded Gr, comm_group (graded.comp Gr ?i)", fn () =>
    let val c = hand ["graded Gr"] c0
    in [by_cf c "comm_group (graded.comp Gr ?i)", by_cf c cg] end),
  ("9: dec D, then quad Qd, field ?F", fn () =>
    [by_cf (hands [["dec D"], ["quad Qd"]] c0) "field (?F :: 'a ring)"]),
  ("10: apply (rule exI, rule conjI) apply concept_fact apply (rule r), r: rr (twin.b T)", fn () =>
    let
      val c = hand ["twin T"] c0;
      val (r, c') = assume ["rr (twin.b T)"] c;
      val tac = exI_conjI c' THEN cf_tac c' THEN resolve_tac c' r 1;
    in [first c' "the apply script" (K tac) "\<exists>G :: 'a group. comm_group G \<and> rr G"] end),
  ("11: gxg G, concept ?x (the base fact)", fn () =>
    [by_cf (hand ["gxg G"] c0) "concept (?x :: 'a group)"])];

(*a case's result lines, or the error it raised*)
fun run (label, f) =
  (label,
    (case Exn.result f () of
      Exn.Res lines => lines
    | Exn.Exn exn => ["ERROR | " ^ IT.clean (Runtime.exn_message exn)]));

end
\<close>

text \<open>The values pinned.  They differ from those of the library of the measurements in case 9
  alone: dec has two parts here and quad two decs.\<close>

ML \<open>
val pinned =
 [("1: one theorem, twin T \<and> comm_group H",
   ["result | concept_fact | comm_group (?G :: 'a group) | comm_group H ; comm_group (twin.b T) ; comm_group (twin.a T)",
    "result | e1 | csb I (twin.b T) \<Longrightarrow> \<exists>G. comm_group G \<and> csb I G | proved: csb I (twin.b T) \<Longrightarrow> \<exists>G. comm_group G \<and> csb I G"]),
  ("2a: twin T and comm_group (twin.a T), handed over together",
   ["result | concept_fact | comm_group (?G :: 'a group) | comm_group (twin.a T) ; comm_group (twin.b T)"]),
  ("2b: comm_group (twin.a T) and twin T, handed over together",
   ["result | concept_fact | comm_group (?G :: 'a group) | comm_group (twin.a T) ; comm_group (twin.b T)"]),
  ("2c: twin T, then comm_group (twin.a T) restated",
   ["result | concept_fact | comm_group (?G :: 'a group) | comm_group (twin.a T) ; comm_group (twin.b T)"]),
  ("2d: comm_group (twin.a T), then twin T",
   ["result | concept_fact | comm_group (?G :: 'a group) | comm_group (twin.a T) ; comm_group (twin.b T)"]),
  ("3: comm_group G, comm_group K, then twin (pair G K)",
   ["result | concept_fact | comm_group (?X :: 'a group) | comm_group K ; comm_group G ; comm_group (twin.b (pair G K)) ; comm_group (twin.a (pair G K))",
    "result | e1 | csb I K \<Longrightarrow> \<exists>X. comm_group X \<and> csb I X | proved: csb I K \<Longrightarrow> \<exists>X. comm_group X \<and> csb I X"]),
  ("4: twin (Fu (units M)), Fu an ordinary constant",
   ["result | concept_fact | comm_group (?G :: 'a group) | comm_group (twin.b (Fu (units M))) ; comm_group (twin.a (Fu (units M)))"]),
  ("5a: hold2 (hinst2 T) (a moved item)",
   ["result | concept_fact | comm_group (?G :: 'a group) | comm_group (twin.b T) ; comm_group (twin.a T) ; comm_group (twin.b (hold2.h (hinst2 T))) ; comm_group (twin.a (hold2.h (hinst2 T)))"]),
  ("5b: twin T, then hold2 (hinst2 T)",
   ["result | concept_fact | comm_group (?G :: 'a group) | comm_group (twin.b (hold2.h (hinst2 T))) ; comm_group (twin.a (hold2.h (hinst2 T))) ; comm_group (twin.b T) ; comm_group (twin.a T)"]),
  ("5c: comm_group (twin.a T), then hold2 (hinst2 T)",
   ["result | concept_fact | comm_group (?G :: 'a group) | comm_group (twin.a T) ; comm_group (twin.b T) ; comm_group (twin.b (hold2.h (hinst2 T))) ; comm_group (twin.a (hold2.h (hinst2 T)))"]),
  ("6a: comm_group Hn, then twin T0 (a concept_intro fact of the theory)",
   ["result | concept_fact | comm_group (?G :: nat group) | comm_group Hn ; comm_group (twin.b T0) ; comm_group (twin.a T0)",
    "result | e1 | csb In (twin.b T0) \<Longrightarrow> \<exists>G. comm_group G \<and> csb In G | proved: csb In (twin.b T0) \<Longrightarrow> \<exists>G. comm_group G \<and> csb In G"]),
  ("6b: the subgoal twin T0 \<Longrightarrow> comm_group ?G",
   ["result | concept_fact | twin T0 \<Longrightarrow> comm_group (?G :: nat group) | twin T0 \<Longrightarrow> comm_group (twin.b T0) ; twin T0 \<Longrightarrow> comm_group (twin.a T0)"]),
  ("6c: no fact handed over, comm_group ?G on nat",
   ["result | concept_fact | comm_group (?G :: nat group) | "]),
  ("7a: twin T \<Longrightarrow> comm_group ?G by simp (the premise taken apart in the run)",
   ["result | simp | twin T \<Longrightarrow> comm_group (?G :: 'a group) | proved: twin T \<Longrightarrow> comm_group (twin.b T)"]),
  ("7b: the same, twin T entered with the premise work registered",
   ["result | simp | twin T \<Longrightarrow> comm_group (?G :: 'a group) | proved: twin T \<Longrightarrow> comm_group (twin.b T)"]),
  ("8a: \<And>i. twin (Fi i)",
   ["result | concept_fact | \<And>y::nat. comm_group (?G y :: 'a group) | \<And>y. comm_group (twin.b (Fi (?i1 y))) ; \<And>y. comm_group (twin.a (Fi (?i1 y)))"]),
  ("8a': \<forall>i. twin (Fi i)",
   ["result | concept_fact | \<And>y::nat. comm_group (?G y :: 'a group) | \<And>y. comm_group (twin.b (Fi (?x1 y))) ; \<And>y. comm_group (twin.a (Fi (?x1 y)))"]),
  ("8a'': \<And>i. twin (Fi i), entered as Isar's assume enters it (auto_concept_extraction on)",
   ["result | concept_fact | comm_group (?G :: 'a group) | comm_group (twin.b (Fi ?i1)) ; comm_group (twin.a (Fi ?i1))",
    "result | concept_fact | \<And>y::nat. comm_group (?G y :: 'a group) | \<And>y. comm_group (twin.b (Fi (?i1 y))) ; \<And>y. comm_group (twin.a (Fi (?i1 y)))"]),
  ("8b: graded Gr, comm_group (graded.comp Gr ?i)",
   ["result | concept_fact | comm_group (graded.comp Gr ?i) | comm_group (graded.comp Gr ?i)",
    "result | concept_fact | comm_group (?G :: 'a group) | comm_group (graded.comp Gr ?i1)"]),
  ("9: dec D, then quad Qd, field ?F",
   ["result | concept_fact | field (?F :: 'a ring) | field (dec.d1 (quad.q Qd)) ; field (dec.d0 (quad.q Qd)) ; field (dec.d1 (quad.p Qd)) ; field (dec.d0 (quad.p Qd)) ; field (dec.d1 D) ; field (dec.d0 D)"]),
  ("10: apply (rule exI, rule conjI) apply concept_fact apply (rule r), r: rr (twin.b T)",
   ["result | the apply script | \<exists>G :: 'a group. comm_group G \<and> rr G | proved: \<exists>G. comm_group G \<and> rr G"]),
  ("11: gxg G, concept ?x (the base fact)",
   ["result | concept_fact | concept (?x :: 'a group) | concept G"])];
\<close>

text \<open>The cases in sequence and concurrently, each compared with its pinned value.  The session
  runs with more than one thread whatever the build is given (its options in ROOT).\<close>

ML \<open>
local
  val out = Path.append (Resources.master_directory \<^theory>) (Path.basic "items_m6.out");
  val _ = File.write out "";
  fun note s = File.append out (s ^ "\n");
  val threads = Multithreading.max_threads ();
  val _ = note ("threads: " ^ string_of_int threads);
  val _ = threads > 1 orelse error ("M6: one thread only; the session needs more than one");

  val sequential = map M6.run M6.cases;
  val concurrent =
    Future.joins
      (Future.forks {name = "M6", group = NONE, deps = [], pri = 0, interrupts = true}
        (map (fn c => fn () => M6.run c) M6.cases));

  fun write (label, lines) = (note ("case | " ^ label); List.app note lines);
  val _ = List.app write sequential;
  fun differ how results =
    results |> map_filter (fn (label, lines) =>
      if AList.lookup (op =) pinned label = SOME lines then NONE
      else (note ("differs, " ^ how ^ " | " ^ label); List.app (note o prefix "  ") lines; SOME label));
  val wrong = differ "in sequence" sequential @ differ "concurrently" concurrent;
in
  val _ =
    if null wrong then note "all cases as pinned"
    else error ("M6: " ^ string_of_int (length wrong) ^ " results differ from the pinned values: " ^
      commas wrong)
end
\<close>

end
