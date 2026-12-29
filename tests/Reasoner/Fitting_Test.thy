(*The field fitting of Concept.template_rules (CONCEPT_TEMPLATE_RULES_RECORD_PLAN.md 2.3, 4): for a
  part that is a concept fact, the rules to the concept facts on its major chain and to the
  predicate concept, in one order, each part resolved with them by the package
  (Template_Store.dest_results); the cache of the rules across theories, commands, merges and the
  registration and deletion of an entailment; and through the package, the instance that
  fill_concept_premise gives is among those that the templates make.  The theories of the cache
  are made here (theory_of_text, as in Inner_Attribute_Test).  Each check is an assertion; what
  is checked goes to fitting_test.out next to this theory*)
theory Fitting_Test
  imports Concept.Concept
begin

ML \<open>
structure FT =
struct

val out = Path.append (Resources.master_directory \<^theory>) (Path.basic "fitting_test.out");
val _ = File.write out "";
fun note s = File.append out (s ^ "\n");
fun check name b = (note ((if b then "PASS " else "FAIL ") ^ name); \<^assert> b);

fun str ctxt t =
  Syntax.string_of_term (Config.put show_types false ctxt) t
  |> YXML.parse_body |> XML.content_of |> split_lines |> map Symbol.trim_blanks
  |> space_implode " ";

(*the type variables that the context does not fix made schematic*)
fun read ctxt =
  singleton (Variable.polymorphic ctxt) o
    Syntax.read_term (Proof_Context.set_mode Proof_Context.mode_schematic ctxt);

(*equal up to the names of the schematic variables*)
fun same_prop thy (t, u) = Pattern.matches thy (t, u) andalso Pattern.matches thy (u, t);

val fitting = Concept_Reasoner.fitting;
fun results ctxt part =
  Template_Store.dest_results (Context.Proof ctxt) part (fitting ctxt part) |> map #2;

(*the part resolved with the rules: the conclusions of the results in their order, as expected;
  pairwise distinct, none the part's own, the same at a second call*)
fun row ctxt name part expected =
  let
    val thy = Proof_Context.theory_of ctxt;
    val rules = fitting ctxt part;
    val concls = map Thm.concl_of (results ctxt part);
    val expected' = map (HOLogic.mk_Trueprop o read ctxt) expected;
    val _ = List.app (fn t => note ("  " ^ name ^ " gives " ^ str ctxt t)) concls;
  in
    check (name ^ ": " ^ commas expected)
      (length rules = length expected' andalso length concls = length expected' andalso
        forall (same_prop thy) (concls ~~ expected'));
    check (name ^ ": pairwise distinct, none the part's own")
      (not (has_duplicates (op aconv) concls) andalso
        not (member (op aconv) concls (Thm.concl_of part)));
    check (name ^ ": the same rules in the same order at a second call")
      (eq_list Thm.eq_thm_prop (rules, fitting ctxt part))
  end;

(*the propositions of two lists of rules are the same objects*)
fun same_objects (ths, ths') =
  eq_list (fn (th, th') => pointer_eq (Thm.prop_of th, Thm.prop_of th')) (ths, ths');

(*a theory of these commands on the parents*)
fun theory_of_text name parents text =
  let
    val thy = Theory.begin_theory (name, Position.none) parents;
    fun run [] st = st
      | run (tr :: trs) st =
          (case Toplevel.command_errors tr st of
            ([], SOME st') => run trs st'
          | (errs, _) => error (cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs)));
  in
    Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text
    |> (fn trs => run trs (Toplevel.make_state (SOME (Context.Theory thy))))
    |> Toplevel.theory_of |> Theory.end_theory
  end;

(*the rules for the fact of this name, asked in the theory*)
fun fitting_in thy name = fitting (Proof_Context.init_global thy) (Global_Theory.get_thm thy name);

(*the package's resolution in the theory gives no error*)
fun resolves thy name rules =
  (case
    Exn.result (Template_Store.dest_results (Context.Theory thy) (Global_Theory.get_thm thy name))
      rules
   of
    Exn.Res _ => true
  | Exn.Exn exn => if Exn.is_interrupt_proper exn then Exn.reraise exn else false);

val early = Unsynchronized.ref (NONE: theory option);

end
\<close>

text \<open>The chain grp < mon < sg, with the major views grp.mon and mon.sg; two refinements of grp;
  a concept with a qualified view\<close>

concept 'a sg = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a mon = "'a sg" + one :: 'a
concept 'a grp = "'a mon" + inv :: "'a \<Rightarrow> 'a"
concept 'a cgrp = "'a grp" + assumes cgrp_triv: "True"
concept 'a xgrp = "'a grp" + assumes xgrp_triv: "True"
concept 'a qgrp = "'a grp" + q: "'a sg"

axiomatization G0 :: "'a grp" and Gn :: "nat grp" and Gf :: "nat \<Rightarrow> nat grp" and I0 :: "nat set"
  and Q0 :: "'a qgrp" and S0 :: "'a sg" and M1 :: "'a mon" and C0 :: "'a cgrp"
  and pq :: "nat \<Rightarrow> bool"
  where aG: "grp G0" and nG: "grp Gn" and fG: "grp (Gf i)" and iG: "i \<in> I0 \<Longrightarrow> grp (Gf i)"
    and qQ: "qgrp Q0" and sS: "concept S0" and mM: "mon M1" and cC: "cgrp C0" and p0: "pq 0"
    and mG: "mon (grp.mon G0)" and cG: "concept (grp.mon G0)" and sM: "sg (mon.sg (grp.mon G0))"
    and ent: "cgrp S \<Longrightarrow> xgrp S"

ML \<open>FT.early := SOME \<^theory>\<close>


section \<open>The rules at each part\<close>

ML \<open>
  val ctxt = \<^context>;
  val _ = FT.row ctxt "1 grp G0" @{thm aG}
    ["mon (grp.mon G0)", "concept G0", "sg (mon.sg (grp.mon G0))", "concept (grp.mon G0)",
     "concept (mon.sg (grp.mon G0))"];
  val _ = FT.row ctxt "2 mon (grp.mon G0)" @{thm mG}
    ["concept G0", "sg (mon.sg (grp.mon G0))", "concept (grp.mon G0)",
     "concept (mon.sg (grp.mon G0))"];
  val _ = FT.row ctxt "3 concept (grp.mon G0)" @{thm cG}
    ["concept G0", "concept (mon.sg (grp.mon G0))"];
  val _ = FT.row ctxt "3' sg (mon.sg (grp.mon G0))" @{thm sM}
    ["concept G0", "concept (grp.mon G0)", "concept (mon.sg (grp.mon G0))"];
  val _ = FT.row ctxt "4 grp (Gf ?i)" @{thm fG}
    ["mon (grp.mon (Gf ?i))", "concept (Gf ?i)", "sg (mon.sg (grp.mon (Gf ?i)))",
     "concept (grp.mon (Gf ?i))", "concept (mon.sg (grp.mon (Gf ?i)))"];
  val premised = FT.results ctxt @{thm iG};
  val _ = List.app (fn th => FT.note ("  4 ?i \<in> I0 \<Longrightarrow> grp (Gf ?i) gives " ^
    FT.str ctxt (Thm.prop_of th))) premised;
  val _ = FT.check "4 ?i \<in> I0 \<Longrightarrow> grp (Gf ?i): the results of row 4, the premise kept"
    (length premised = 5 andalso
      forall (FT.same_prop \<^theory>)
        (map Thm.prop_of premised ~~
          map (fn s => FT.read ctxt ("?i \<in> I0 \<Longrightarrow> " ^ s))
            ["mon (grp.mon (Gf ?i))", "concept (Gf ?i)", "sg (mon.sg (grp.mon (Gf ?i)))",
             "concept (grp.mon (Gf ?i))", "concept (mon.sg (grp.mon (Gf ?i)))"]));
  val _ = FT.row ctxt "5 a part at a concrete type, grp Gn" @{thm nG}
    ["mon (grp.mon Gn)", "concept Gn", "sg (mon.sg (grp.mon Gn))", "concept (grp.mon Gn)",
     "concept (mon.sg (grp.mon Gn))"];
  val _ = FT.row ctxt "6 qgrp Q0, the fact of the qualified view qgrp.q absent" @{thm qQ}
    ["grp (qgrp.grp Q0)", "concept Q0", "mon (grp.mon (qgrp.grp Q0))", "concept (qgrp.grp Q0)",
     "sg (mon.sg (grp.mon (qgrp.grp Q0)))", "concept (grp.mon (qgrp.grp Q0))",
     "concept (mon.sg (grp.mon (qgrp.grp Q0)))"];
  val _ = FT.check "7 concept x, x of a type variable: no rule, no error"
    (null (FT.fitting ctxt (Thm.assume (Thm.cterm_of ctxt
      (HOLogic.mk_Trueprop (Syntax.read_term ctxt "concept (x :: 'b :: concept)"))))));
  val _ = FT.check "7 concept S0, S0 of a concept type without a major parent: no rule"
    (null (FT.fitting ctxt @{thm sS}));
  val _ = FT.check "7 a part that is no concept fact: no rule" (null (FT.fitting ctxt @{thm p0}));
\<close>


section \<open>The cache\<close>

text \<open>A merge: the entailment cgrp \<longrightarrow> xgrp registered in one parent, a concept dgrp with the
  ancestor cgrp declared in the other; asked there first\<close>

ML \<open>
  val ctxt = \<^context>;
  val thy = \<^theory>;
  fun to_xgrp rules =
    exists (fn th => (case Concept_Reasoner.dest_fact thy (Thm.concl_of th) of
      SOME (C, _, _) => C = \<^const_name>\<open>xgrp\<close> | NONE => false)) rules;
  val ta = FT.theory_of_text "Fitting_Test_A" [thy] "declare ent [concept_intro]";
  val tb =
    FT.theory_of_text "Fitting_Test_B" [thy]
      "concept 'a dgrp = \"'a cgrp\" + assumes dgrp_triv: \"True\"\n\
      \axiomatization D0 :: \"'a dgrp\" where dD: \"dgrp D0\"";
  val _ = FT.check "the cache: dgrp D0 where no entailment is registered: no rule to xgrp"
    (not (to_xgrp (FT.fitting_in tb "dD")));
  val tm = FT.theory_of_text "Fitting_Test_M" [ta, tb] "";
  val merged = FT.fitting_in tm "dD";
  val _ = FT.check "the cache: at the merge with the parent that registers it, the rule to xgrp"
    (to_xgrp merged andalso FT.resolves tm "dD" merged);
  val tm' = FT.theory_of_text "Fitting_Test_M2" [ta, tb] "";
  val _ = FT.check "the cache: the same rules as made anew in another merge"
    (eq_list Thm.eq_thm_prop (merged, FT.fitting_in tm' "dD"));

  (*kept in one theory, asked in a sibling*)
  val s1 = FT.theory_of_text "Fitting_Test_S1" [thy] "";
  val s2 = FT.theory_of_text "Fitting_Test_S2" [thy] "";
  val r1 = FT.fitting_in s1 "sS";
  val r1' = FT.fitting_in s1 "mM";
  val r2' = FT.fitting_in s2 "mM";
  val _ = FT.check "the cache: kept in a theory, asked in a sibling: made anew"
    (not (null r1') andalso not (FT.same_objects (r1', r2')) andalso
      eq_list Thm.eq_thm_prop (r1', r2'));
  val _ = FT.check "the cache: they transfer without error" (FT.resolves s2 "mM" r2');
  val _ = FT.check "the cache: a key without rules" (null r1);
\<close>

ML \<open>
  val ctxt = \<^context>;
  val thy = \<^theory>;
  val early = the (! FT.early);
  (*kept by this theory first, then asked by an earlier state of it*)
  val later = FT.fitting ctxt @{thm cC};
  val earlier = FT.fitting_in early "cC";
  val _ = FT.check "the cache: an earlier state asked after a later one kept: made anew"
    (not (FT.same_objects (later, earlier)) andalso eq_list Thm.eq_thm_prop (later, earlier) andalso
      FT.resolves early "cC" earlier);

  (*reuse in a child theory and at a later command*)
  val here = FT.fitting ctxt @{thm aG};
  val child = FT.fitting_in (FT.theory_of_text "Fitting_Test_C" [thy] "") "aG";
  val _ = FT.check "the cache: reused in a child theory" (FT.same_objects (here, child));
  val _ = Unsynchronized.change FT.early (K (SOME thy));
\<close>

ML \<open>
  val ctxt = \<^context>;
  val at_earlier_command = FT.fitting_in (the (! FT.early)) "aG";
  val _ = FT.check "the cache: reused at a later command"
    (FT.same_objects (at_earlier_command, FT.fitting ctxt @{thm aG}));
\<close>

text \<open>An entailment registered, then deleted\<close>

ML \<open>
  val ctxt = \<^context>;
  val thy = \<^theory>;
  fun to_xgrp rules =
    exists (fn th => (case Concept_Reasoner.dest_fact thy (Thm.concl_of th) of
      SOME (C, _, _) => C = \<^const_name>\<open>xgrp\<close> | NONE => false)) rules;
  val none = FT.fitting ctxt @{thm cC};
  val tr = FT.theory_of_text "Fitting_Test_R" [thy] "declare ent [concept_intro]";
  val registered = FT.fitting_in tr "cC";
  val td = FT.theory_of_text "Fitting_Test_D" [tr] "declare ent [concept_intro del]";
  val deleted = FT.fitting_in td "cC";
  val _ = FT.check "the entailment registered: the rule to xgrp appears"
    (not (to_xgrp none) andalso to_xgrp registered andalso FT.resolves tr "cC" registered);
  val _ = FT.check "the entailment deleted: the rule goes, the rules equal those made anew"
    (not (to_xgrp deleted) andalso eq_list Thm.eq_thm_prop (deleted, none));
\<close>

declare ent [concept_intro]

ML \<open>
  val ctxt = \<^context>;
  val _ = FT.row ctxt "6 cgrp C0, the rule through the registered entailment present" @{thm cC}
    ["grp C0", "concept C0", "xgrp C0", "mon (grp.mon C0)", "sg (mon.sg (grp.mon C0))",
     "concept (grp.mon C0)", "concept (mon.sg (grp.mon C0))"];
\<close>


section \<open>Through the package: fill_concept_premise's instance is among those of the templates\<close>

axiomatization QA :: "'a grp \<Rightarrow> bool" and QB :: "'a mon \<Rightarrow> bool" and QC :: "'a grp \<Rightarrow> bool"
  and QD :: "'a mon \<Rightarrow> bool" and QE :: "'a grp \<Rightarrow> bool" and QF :: "'b :: concept \<Rightarrow> bool"
  where qa: "grp S \<Longrightarrow> QA S" and qb: "mon M \<Longrightarrow> QB M" and qc: "xgrp S \<Longrightarrow> QC S"
    and qd: "concept (M :: 'a mon) \<Longrightarrow> QD M" and qe: "concept (grp.mon S) \<Longrightarrow> QE S"
    and qf: "concept X \<Longrightarrow> QF X"

lemmas qa_t [template] = qa
lemmas qb_t [template] = qb
lemmas qc_t [template] = qc
lemmas qd_t [template] = qd
lemmas qe_t [template] = qe
lemmas qf_t [template] = qf

ML \<open>
structure FT_Made =
struct
  val made = Unsynchronized.ref ([]: (string * thm) list);
  fun take () = rev (! made) before made := [];
end
\<close>

setup \<open>
  Context.theory_map
    (Template_Rules.observe_instances (fn insts =>
      FT_Made.made := rev insts @ ! FT_Made.made))
\<close>

notepad
begin
  fix G :: "nat grp" and C :: "nat cgrp"
  assume g [apply_templates]: "grp G"
  ML_val \<open>
    val ctxt = \<^context>;
    val thy = Proof_Context.theory_of ctxt;
    val made = map #2 (FT_Made.take ());
    val _ = List.app (fn th => FT.note ("  made at grp G: " ^ FT.str ctxt (Thm.prop_of th))) made;
    fun among name rule =
      let val inst = the (Concept_Package.fill_concept_premise ctxt 1 rule @{thm g}) in
        FT.note ("  " ^ name ^ ": fill_concept_premise gives " ^ FT.str ctxt (Thm.prop_of inst));
        FT.check (name ^ ": among the instances of the templates")
          (exists (fn th => FT.same_prop thy (Thm.prop_of th, Thm.prop_of inst)) made)
      end;
    val _ = among "the same concept" @{thm qa};
    val _ = among "across a major view" @{thm qb};
    val _ = among "concept ?S with a concept type" @{thm qd};
    val _ = among "concept (V ?S)" @{thm qe};
    val _ = FT.check "the trigger concept ?X, ?X of no concept type: one instance per view level"
      (forall (fn s => exists (fn th => Thm.prop_of th aconv
          HOLogic.mk_Trueprop (FT.read ctxt s)) made)
        ["QF G", "QF (grp.mon G)", "QF (mon.sg (grp.mon G))"]);
  \<close>
  assume c [apply_templates]: "cgrp C"
  ML_val \<open>
    val ctxt = \<^context>;
    val thy = Proof_Context.theory_of ctxt;
    val made = map #2 (FT_Made.take ());
    val _ = List.app (fn th => FT.note ("  made at cgrp C: " ^ FT.str ctxt (Thm.prop_of th))) made;
    fun among name rule =
      let val inst = the (Concept_Package.fill_concept_premise ctxt 1 rule @{thm c}) in
        FT.note ("  " ^ name ^ ": fill_concept_premise gives " ^ FT.str ctxt (Thm.prop_of inst));
        FT.check (name ^ ": among the instances of the templates")
          (exists (fn th => FT.same_prop thy (Thm.prop_of th, Thm.prop_of inst)) made)
      end;
    val _ = among "an ancestor" @{thm qa};
    val _ = among "through a registered entailment" @{thm qc};
  \<close>
end

end
