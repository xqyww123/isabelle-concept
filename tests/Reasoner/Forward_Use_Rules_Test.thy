(*Forward-use rules (28 of CONCEPT_DESIGN_B_REASONING.md; part_d_plan.md 3.1, and the record of
  3.3): what the attributes concept_extraction and concept_intro make of a rule whose first
  premise is a concept fact, and what they say, in both modes.  What such a rule does in a
  traversal is in Forward_Use_Items_Test (session Concept_Item_Rules_Test); the texts that a
  registration in a local context takes no effect are in Local_Context_Warn_Test.  Each check
  is an assertion; what is checked goes to forward_use_rules_test.out next to this theory*)
theory Forward_Use_Rules_Test
  imports Concept.Concept
begin

ML_file "../thread_messages.ML"

concept 'a mon = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a cmon = "'a mon"
concept 'a grp = "'a mon" + inv :: "'a \<Rightarrow> 'a"
concept 'a cgrp = "'a grp" + assumes cm: "cmon (grp.mon \<S>)"
concept 'a rng = "'a mon" + add: "'a cgrp" where carrier = carrier

text \<open>pg and cr act forward only; center_comm, rc and rc2 are accepted by concept_intro as
  well (C ?S ==> D (C.q ?S) for rc and rc2).  sub G H is a structure made of a group and a
  set, as the library's subgroup is.  tower, tower_inner and pv leave a variable without value,
  and make no fact larger; tower_block is tower with the group first; nrm_sub leaves no
  variable; seq_drop is about no concept fact; orbit_step and inclusion can make a fact larger;
  cgrp_prod is an introduction rule about an arbitrary structure that leaves a variable\<close>

axiomatization gprod :: "'a grp \<Rightarrow> 'b grp \<Rightarrow> ('a \<times> 'b) grp"
  and center :: "'a grp \<Rightarrow> 'a grp" and relc :: "'a grp \<Rightarrow> bool"
  and qm :: "'a mon \<Rightarrow> bool"
  and sub :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" and twd :: "'a set \<Rightarrow> 'a grp"
  and nrm :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" and seq :: "'a grp list \<Rightarrow> bool"
  and orbit :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> bool" and subrel :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
  where pg: "grp (gprod G H) \<Longrightarrow> grp G"
    and cr: "cgrp G \<Longrightarrow> relc G"
    and center_comm: "grp G \<Longrightarrow> cgrp (center G)"
    and rc: "rng R \<Longrightarrow> cmon (rng.mon R)"
    and rc2: "rng R \<Longrightarrow> qm (rng.mon R) \<Longrightarrow> cmon (rng.mon R)"

axiomatization
  where tower: "grp (sub (sub G H) K) \<Longrightarrow> grp (sub G K)"
    and tower_inner: "grp (sub (sub G H) K) \<Longrightarrow> cgrp (sub G H)"
    and tower_block: "grp G \<Longrightarrow> grp (sub (sub G H) K) \<Longrightarrow> grp (sub G K)"
    and nrm_sub: "grp (nrm G N) \<Longrightarrow> grp (sub G N)"
    and seq_drop: "seq (G # L # Gs) \<Longrightarrow> seq (G # Gs)"
    and pv: "grp (sub M H) \<Longrightarrow> cgrp (twd H)"
    and orbit_step: "orbit f x \<Longrightarrow> orbit f (f x)"
    and inclusion: "subrel G L \<Longrightarrow> grp (sub G (mon.carrier (grp.mon L)))"
    and cgrp_prod: "grp G \<Longrightarrow> cgrp (gprod G L) \<Longrightarrow> cgrp G"

ML \<open>
structure FR =
struct

structure R = Concept_Reasoner;
val clean = Protocol_Message.clean_output;
val out = \<^master_dir> + \<^path>\<open>forward_use_rules_test.out\<close>;
val _ = File.write out "";
fun note s = File.append out (s ^ "\n");
fun check_is name actual expected =
  (note ((if actual = expected then "PASS " else "FAIL ") ^ name ^ ": " ^ actual);
   if actual = expected then ()
   else error ("forward-use rules test, " ^ name ^ ": " ^ quote actual ^ ", expected " ^
     quote expected));

(*the theory before any rule of this theory is declared, and its theorems*)
val base = \<^theory>;
fun thm name = Global_Theory.get_thm base name;

(*the theory that the attribute text, as "concept_intro" or "concept_extraction", gives on th*)
fun declared text th thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val toks =
      Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
    val src =
      Attrib.check_src ctxt (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
  in #2 (Thm.theory_attributes [Attrib.attribute_global thy src] th thy) end;

(*f on x: its result or its error, and the warnings that it gives in this thread*)
fun said f x =
  Thread_Messages.warnings (fn () =>
    Exn.Res (f x) handle ERROR msg => Exn.Exn (ERROR (clean msg)));

(*what the theory has of th: an entry of the intro table, a recorded forward-use rule*)
fun kinds thy th =
  [("table", R.theory_propositions thy), ("forward-use rule", R.forward_use_rules thy)]
  |> map_filter (fn (kind, props) =>
      if member (op aconv) props (R.rule_prop th) then SOME kind else NONE)
  |> (fn [] => "neither" | ks => commas ks);

(*a theory in strict mode or in flex mode*)
fun in_mode strict = Config.put_global Concept_Package.strict_mode strict;

(*the report of a loop that the late pass of a declaration (32.5) prints at an entry that it
  walks: left out of the outcome, and counted below*)
val is_loop_report = String.isSubstring "of rules after one round";

(*an outcome as one text: what the theory has of the rule, or the error; and the warnings*)
fun shown (result, "") = result
  | shown (result, warnings) = result ^ "; warned: " ^ warnings;

(*the declaration by the attribute text on th in thy*)
fun outcome text th thy =
  (case said (declared text th) thy of
    (Exn.Res thy', warnings) =>
      shown (kinds thy' th, space_implode " | " (filter_out is_loop_report warnings))
  | (Exn.Exn (ERROR msg), warnings) => shown (msg, space_implode " | " warnings)
  | (Exn.Exn exn, _) => Exn.reraise exn);

(*a check of the declaration in both modes, against what each should give*)
fun check_both name text th (flex, strict) =
  (check_is (text ^ ", " ^ name ^ ", flex mode") (outcome text th (in_mode false base))
     (shown flex);
   check_is (text ^ ", " ^ name ^ ", strict mode") (outcome text th (in_mode true base))
     (shown strict));

(*C as it is printed*)
fun printed C = quote (Proof_Context.extern_const \<^context> (Sign.intern_const \<^theory> C));

end
\<close>


section \<open>What the two attributes make of the rules, and say (3.1)\<close>

text \<open>Catches: sentence 4 still printed; a rule that only acts forward refused, warned of or
  not recorded; the variant first sentence missing for C ?S ==> D (C.q ?S), or printed for
  center_comm; the sentence of concept_intro that points to concept_extraction missing, or
  printed where concept_extraction does not accept the rule without a word; tower, which
  concept_intro cannot use, warned of, refused or not recorded.\<close>

ML \<open>
  val _ = FR.note "== the two attributes";
  fun intro_to_extraction C =
    "A concept_intro rule cannot have a conclusion about an arbitrary " ^ FR.printed C ^
      " structure. Please declare your rule [concept_extraction] instead";
  val not_fact =
    "A concept_intro rule cannot have a conclusion that is not a concept fact. The conclusion \
    \of your rule must have the form \"concept_predicate structure\"";
  fun extraction_text verb what =
    "A concept_extraction rule " ^ verb ^ " have " ^ what ^
      ". Please declare your rule [concept_intro] instead";
  val term_not_in = "a conclusion containing a term that its premise does not contain";
  fun variant premise =
    "a concept fact as its " ^ premise ^
      " and a concept fact about the structure \"rng.mon ?R\" as its conclusion";
  (*pg and cr: accepted without a word, recorded; concept_intro points to concept_extraction
    where it refuses the conclusion about an arbitrary structure*)
  val _ =
    FR.check_both "pg" "concept_extraction" (FR.thm "pg")
      (("forward-use rule", ""), ("forward-use rule", ""));
  val _ =
    FR.check_both "pg" "concept_intro" (FR.thm "pg")
      ((intro_to_extraction "grp", ""), (intro_to_extraction "grp", ""));
  val _ =
    FR.check_both "cr: a relation as the conclusion" "concept_extraction" (FR.thm "cr")
      (("forward-use rule", ""), ("forward-use rule", ""));
  val _ =
    FR.check_both "cr: a relation as the conclusion" "concept_intro" (FR.thm "cr")
      ((not_fact, ""), (not_fact, ""));
  (*center_comm: the ordinary first sentence*)
  val _ =
    FR.check_both "center_comm" "concept_extraction" (FR.thm "center_comm")
      (("forward-use rule", extraction_text "should not" term_not_in),
       (extraction_text "cannot" term_not_in, ""));
  (*its late pass walks the one entry that reaches it, rng ?R ==> cgrp (rng.add ?R), and is
    stopped after one round there*)
  val _ =
    FR.check_is "center_comm, concept_extraction: reports of loops"
      (string_of_int (length (filter FR.is_loop_report
        (#2 (FR.said (FR.declared "concept_extraction" (FR.thm "center_comm"))
          (FR.in_mode false FR.base)))))) "1";
  val _ =
    FR.check_both "center_comm" "concept_intro" (FR.thm "center_comm")
      (("table", ""), ("table", ""));
  (*rc and rc2, C ?S ==> D (C.q ?S): the variant first sentence (F7)*)
  val _ =
    FR.check_both "rc" "concept_extraction" (FR.thm "rc")
      (("forward-use rule", extraction_text "should not" (variant "premise")),
       (extraction_text "cannot" (variant "premise"), ""));
  val _ =
    FR.check_both "rc2: two premises" "concept_extraction" (FR.thm "rc2")
      (("forward-use rule", extraction_text "should not" (variant "first premise")),
       (extraction_text "cannot" (variant "first premise"), ""));
  val _ = FR.check_both "rc" "concept_intro" (FR.thm "rc") (("table", ""), ("table", ""));
  (*tower: it leaves ?H without value and makes no fact larger*)
  val _ =
    FR.check_both "tower" "concept_extraction" (FR.thm "tower")
      (("forward-use rule", ""), ("forward-use rule", ""));
  val _ = FR.check_both "tower" "concept_intro" (FR.thm "tower") (("table", ""), ("table", ""));
\<close>


section \<open>The answer to a tool (check_extraction)\<close>

text \<open>Catches: a tool told to declare a forward-use rule otherwise; the variant not offered as
  concept_intro.\<close>

ML \<open>
  val _ = FR.note "== check_extraction";
  fun verdict ctxt th =
    (case Concept_Reasoner.check_extraction ctxt th of
      Concept_Reasoner.Accepted => "accepted"
    | Concept_Reasoner.Refused msg => "refused: " ^ FR.clean msg
    | Concept_Reasoner.Not_Accepted {intro, ...} =>
        "not accepted" ^ (if intro then ", concept_intro" else ""));
  val flex = Proof_Context.init_global FR.base;
  val strict = Config.put Concept_Package.strict_mode true flex;
  val _ =
    [("pg", "accepted"), ("cr", "accepted"), ("center_comm", "not accepted, concept_intro"),
     ("rc", "not accepted, concept_intro")]
    |> List.app (fn (name, expected) =>
      (FR.check_is ("flex mode, " ^ name) (verdict flex (FR.thm name)) expected;
       FR.check_is ("strict mode, " ^ name) (verdict strict (FR.thm name)) expected));
\<close>

text \<open>A rule that concept_intro cannot use, for it leaves a variable without value (tower,
  tower_inner, pv) or check_rule refuses it (seq_drop), and that makes no fact larger, is
  accepted; one that concept_intro can use (nrm_sub), or that can make a fact larger and has a
  term in its conclusion that its premise lacks (tower_block, inclusion), is not, as before;
  orbit_step can grow, but has no such term: accepted, as before.  Catches: tower, pv or
  seq_drop not accepted, can_grow not asked; tower_inner not accepted, the conclusion that the
  premise contains judged by check_rule alone; nrm_sub or inclusion accepted, or offered
  otherwise than as concept_intro; tower_block accepted, can_grow not asked or not believed;
  orbit_step not accepted.\<close>

ML \<open>
  val _ = FR.note "== check_extraction, rules that concept_intro cannot use";
  val _ =
    [("tower", "accepted"), ("tower_inner", "accepted"), ("pv", "accepted"),
     ("seq_drop", "accepted"), ("nrm_sub", "not accepted, concept_intro"),
     ("tower_block", "not accepted, concept_intro"), ("orbit_step", "accepted"),
     ("inclusion", "not accepted, concept_intro")]
    |> List.app (fn (name, expected) =>
      (FR.check_is ("flex mode, " ^ name) (verdict flex (FR.thm name)) expected;
       FR.check_is ("strict mode, " ^ name) (verdict strict (FR.thm name)) expected));
\<close>

text \<open>rule_attribute answers concept_extraction for a rule that check_rule accepts and
  concept_intro cannot use, where the check accepts it (tower, tower_inner, pv), and
  concept_intro where the check does not (tower_block) or concept_intro can use the rule
  (nrm_sub).  An introduction rule about an arbitrary structure is answered concept_intro, for
  both attributes register it alike, also where it leaves a variable without value, as the form
  of cgrp_prod does.  Catches: a tower answered concept_intro, so that a tool declares it
  backwards, where its goals fail; tower_block answered concept_extraction without the check;
  nrm_sub answered concept_extraction; an introduction rule about an arbitrary structure
  answered by whether it leaves a variable.\<close>

ML \<open>
  val _ = FR.note "== rule_attribute";
  fun attribute ctxt th =
    (case Concept_Reasoner.rule_attribute ctxt th of
      NONE => "none"
    | SOME Concept_Reasoner.Concept_Intro => "concept_intro"
    | SOME Concept_Reasoner.Concept_Extraction => "concept_extraction");
  val _ =
    [("tower", "concept_extraction"), ("tower_inner", "concept_extraction"),
     ("pv", "concept_extraction"), ("tower_block", "concept_intro"),
     ("nrm_sub", "concept_intro"), ("cgrp_prod", "concept_intro")]
    |> List.app (fn (name, expected) =>
      (FR.check_is ("rule_attribute, flex mode, " ^ name) (attribute flex (FR.thm name)) expected;
       FR.check_is ("rule_attribute, strict mode, " ^ name) (attribute strict (FR.thm name))
         expected));
  (*the form of cgrp_prod, as concept_intro registers it: the one rule about an arbitrary
    structure that the declaration adds*)
  fun rules thy =
    map #rule (Concept_Reasoner.arbitrary_structure_rules (Proof_Context.init_global thy));
  val cgrp_prod_forms =
    rules (FR.declared "concept_intro" (FR.thm "cgrp_prod") FR.base)
    |> filter_out (member (op aconv) (map Thm.prop_of (rules FR.base)) o Thm.prop_of);
  val _ =
    FR.check_is "cgrp_prod: its form leaves a variable without value"
      (Bool.toString (length cgrp_prod_forms = 1 andalso
        Concept_Reasoner.leaves_variable_without_value FR.base (hd cgrp_prod_forms)))
      "true";
\<close>

text \<open>A free variable of the rule named as the check names an opened binder (:000, as in a
  focused subgoal) is none: the rule is judged as one with c.  An opened binder is named apart
  from the free variables of the rule, so that a term below it is not the free variable's.  A
  variable fixed in a proof body (c__) is no opened binder either.  Catches: an opened binder
  told by its name alone; a binder opened with the name of a free variable of the rule.\<close>

axiomatization ob_p :: "nat \<Rightarrow> bool" and ob_q :: "nat \<Rightarrow> nat \<Rightarrow> bool" and ob_g :: "nat \<Rightarrow> nat"

ML \<open>
  val _ = FR.note "== check_extraction, a free variable named as an opened binder";
  val ctxt = \<^context>;
  val x = Var (("x", 0), \<^typ>\<open>nat\<close>);
  fun with_free c prop_of =
    verdict ctxt (Skip_Proof.make_thm \<^theory> (prop_of (Free (c, \<^typ>\<open>nat\<close>))));
  (*ob_p ?x \<Longrightarrow> ob_q ?x (ob_g c)*)
  fun plain c =
    Logic.mk_implies (HOLogic.mk_Trueprop (\<^Const>\<open>ob_p\<close> $ x),
      HOLogic.mk_Trueprop (\<^Const>\<open>ob_q\<close> $ x $ (\<^Const>\<open>ob_g\<close> $ c)));
  (*ob_q ?x (ob_g c) \<Longrightarrow> \<forall>y. ob_p (ob_g y)*)
  fun binder c =
    Logic.mk_implies (HOLogic.mk_Trueprop (\<^Const>\<open>ob_q\<close> $ x $ (\<^Const>\<open>ob_g\<close> $ c)),
      HOLogic.mk_Trueprop (HOLogic.mk_all ("y", \<^typ>\<open>nat\<close>,
        \<^Const>\<open>ob_p\<close> $ (\<^Const>\<open>ob_g\<close> $ Bound 0))));
  (*all six noted, then the first that failed raised*)
  val _ =
    [("c", "no binder", plain, "accepted"), ("c__", "no binder", plain, "accepted"),
     (":000", "no binder", plain, "accepted"), ("c", "a binder", binder, "not accepted"),
     ("c__", "a binder", binder, "not accepted"), (":000", "a binder", binder, "not accepted")]
    |> map (fn (c, kind, prop_of, expected) =>
      let val name = "a free variable " ^ c ^ ", " ^ kind and actual = with_free c prop_of
      in Exn.result (FR.check_is name actual) expected end)
    |> List.app Exn.release;
\<close>


section \<open>The record (3.3, 2.5)\<close>

text \<open>Catches: a forward-use rule that the record keeps under the name of a rule of section
  31, among those rules, or outside the index of forward-acting rules; center_comm with both
  attributes losing one of the two, in either order; concept_intro del taking the forward-use
  rule away with the rule of the table.\<close>

ML \<open>
  val _ = FR.note "== the record";
  val pg = FR.thm "pg" and center_comm = FR.thm "center_comm";
  val with_pg = FR.declared "concept_extraction" pg FR.base;
  val _ =
    FR.check_is "pg: recorded as a forward-use rule, not as a rule of 31"
      (Bool.toString
        (member (op aconv) (Concept_Reasoner.forward_use_rules with_pg)
            (Concept_Reasoner.rule_prop pg) andalso
          null (Concept_Reasoner.arbitrary_structure_rules (Proof_Context.init_global with_pg))))
      "true";
  val _ =
    FR.check_is "pg: the index of forward-acting rules agrees with the record"
      (Bool.toString (Concept_Reasoner.index_agrees with_pg)) "true";
  fun both first second =
    FR.base |> #1 o FR.said (FR.declared first center_comm) |> Exn.release
    |> #1 o FR.said (FR.declared second center_comm) |> Exn.release;
  val _ =
    FR.check_is "center_comm: concept_intro, then concept_extraction"
      (FR.kinds (both "concept_intro" "concept_extraction") center_comm)
      "table, forward-use rule";
  val _ =
    FR.check_is "center_comm: concept_extraction, then concept_intro"
      (FR.kinds (both "concept_extraction" "concept_intro") center_comm)
      "table, forward-use rule";
  val _ =
    FR.check_is "center_comm with both: the index agrees"
      (Bool.toString (Concept_Reasoner.index_agrees (both "concept_intro" "concept_extraction")))
      "true";
  val _ =
    FR.check_is "center_comm with both, then concept_intro del"
      (FR.outcome "concept_intro del" center_comm (both "concept_intro" "concept_extraction"))
      "forward-use rule";
\<close>


section \<open>A premise that is no formula of HOL (3.5, 28)\<close>

text \<open>Both attributes refuse such a rule and quote the premise: a variable of type prop, one
  inside a premise, and an equation on propositions.  An equation on a type of HOL is a
  formula.  The attribute extract_concepts takes nothing of such a theorem and says so, as in a
  proof; so too of a theorem whose conclusion is about an arbitrary structure, a bare schematic
  variable or one applied to terms, and in a theory it names the attribute that declares the
  rule, where there is one.\<close>

axiomatization gn :: "nat \<Rightarrow> int grp" and g0 :: "int grp"
  where meta: "PROP P \<Longrightarrow> grp g0"
    and meta_inside: "(\<And>n. PROP P \<Longrightarrow> grp (gn n)) \<Longrightarrow> grp g0"
    and meta_eq: "(PROP P \<equiv> PROP Q) \<Longrightarrow> grp g0"
    and hol_eq: "n \<equiv> Suc m \<Longrightarrow> grp (gn n)"
    and meta_first: "(PROP P \<Longrightarrow> relc G) \<Longrightarrow> grp G"
    and meta_later: "grp (gprod G H) \<Longrightarrow> PROP P \<Longrightarrow> grp G"
    and hol_eq_later: "grp (gprod G H) \<Longrightarrow> n \<equiv> Suc m \<Longrightarrow> grp G"
    and bare_intro: "grp G \<Longrightarrow> cmon (grp.mon G) \<Longrightarrow> cgrp G"
    and applied_head: "relc (F n) \<Longrightarrow> grp (F (n :: nat))"
    and below_view: "grp G \<Longrightarrow> concept (grp.mon G)"

ML \<open>
fun meta_text kind prem =
  "A " ^ kind ^ " rule cannot have a meta premise falling out of HOL: " ^ quote prem;
(*what extract_concepts says of a theorem that it does nothing with*)
fun nothing_text text = "extract_concepts does nothing with a theorem " ^ text;
fun arbitrary_text C fact =
  nothing_text ("whose conclusion is about an arbitrary " ^ quote C ^ " structure: " ^ quote fact);
fun method_proves ctxt goal =
  let
    val tac =
      Concept_Fact.concept_fact_tac
        {instantiate = false, conditions = true, max_distance = NONE, warn_goal_limit = false}
        ctxt 1;
  in
    if is_some (Seq.pull (tac (Goal.init (Thm.cterm_of ctxt goal)))) then "proved"
    else "not proved"
  end;
local
  val _ = FR.note "== a premise that is no formula of HOL";
  fun check text name expected =
    FR.check_is (text ^ ", " ^ name)
      (FR.outcome text (Global_Theory.get_thm \<^theory> name) \<^theory>) expected;
  fun refused text name prem = check text name (meta_text text prem);
in
  val _ = refused "concept_intro" "meta" "PROP ?P";
  val _ = refused "concept_intro" "meta_inside" "\<And>n. PROP ?P \<Longrightarrow> grp (gn n)";
  val _ = refused "concept_intro" "meta_eq" "PROP ?P \<equiv> PROP ?Q";
  val _ = check "concept_intro" "hol_eq" "table";
  val _ = refused "concept_extraction" "meta" "PROP ?P";
  val _ = refused "concept_extraction" "meta_first" "PROP ?P \<Longrightarrow> relc ?G";
  val _ = refused "concept_extraction" "meta_later" "PROP ?P";
  val _ = check "concept_extraction" "hol_eq_later" "forward-use rule";
  fun nothing name text =
    check "extract_concepts" name (FR.shown ("neither", nothing_text text));
  fun meta_nothing name prem =
    nothing name ("that has a meta premise falling out of HOL: " ^ quote prem);
  fun instead name C fact attribute =
    check "extract_concepts" name (FR.shown ("neither",
      arbitrary_text C fact ^ ". Please declare your rule [" ^ attribute ^ "] instead"));
  (*no rule about an arbitrary structure either*)
  fun no_rule name =
    let
      (*its warning is checked above*)
      val thy' =
        Exn.release (#1 (FR.said (FR.declared "extract_concepts"
          (Global_Theory.get_thm \<^theory> name)) \<^theory>));
      fun rules thy =
        length (Concept_Reasoner.arbitrary_structure_rules (Proof_Context.init_global thy));
    in FR.check_is ("extract_concepts, " ^ name ^ ": rules about an arbitrary structure")
      (string_of_int (rules thy')) (string_of_int (rules \<^theory>)) end;
  val _ = meta_nothing "meta" "PROP ?P";
  val _ = meta_nothing "meta_inside" "\<And>n. PROP ?P \<Longrightarrow> grp (gn n)";
  val _ = meta_nothing "meta_eq" "PROP ?P \<equiv> PROP ?Q";
  val _ = check "extract_concepts" "hol_eq" "table";
  val _ = instead "bare_intro" "cgrp" "cgrp ?G" "concept_intro";
  val _ = instead "pg" "grp" "grp ?G" "concept_extraction";
  val _ = check "extract_concepts" "applied_head"
    (FR.shown ("neither", arbitrary_text "grp" "grp (?F ?n)"));
  (*its form is concept ?G*)
  val _ = instead "below_view" "concept" "concept (grp.mon ?G)" "concept_intro";
  val _ = List.app no_rule ["bare_intro", "pg", "applied_head", "below_view"];
end
\<close>

text \<open>In a proof concept_intro refuses it too.  Without a declaration, a fact with such a premise
  is no rule and no error, whether it is taken apart by name or as a premise of the goal: the
  attribute and the method then prove nothing.\<close>

notepad
begin
  fix P :: "prop"
  ML_val \<open>
    (*before r, which would let the premise pass as already taken apart*)
    FR.check_is "a premise of the goal: the method"
      (method_proves \<^context> \<^prop>\<open>(PROP P \<Longrightarrow> grp g0) \<Longrightarrow> grp g0\<close>) "not proved"
  \<close>
  assume r [extract_concepts]: "PROP P \<Longrightarrow> grp g0"
  ML_val \<open>
    val goal = \<^prop>\<open>grp g0\<close>;
    fun message f =
      (case FR.said f () of (Exn.Exn (ERROR msg), _) => msg | (res, _) => Exn.release res);
    val concept_intro =
      Attrib.attribute \<^context>
        (Attrib.check_src \<^context> (Token.make_src ("concept_intro", Position.none) []));
    val _ =
      FR.check_is "concept_intro in a proof"
        (message (fn () => (Thm.proof_attributes [concept_intro] @{thm r} \<^context>; "declared")))
        (meta_text "concept_intro" "PROP P");
    val _ =
      FR.check_is "a fact of a proof: the attribute"
        (message (fn () =>
          Thm.string_of_thm \<^context> (Concept_Fact.prove_prop \<^context> (goal, Position.none))))
        "concept_fact could not prove \"grp g0\"";
    val _ =
      FR.check_is "a fact of a proof: the method" (method_proves \<^context> goal) "not proved";
  \<close>
end

text \<open>In a proof the attribute says the same without naming another attribute.  The hook, a
  premise of the goal and Minilang's notes say nothing, and nothing is proved from such a fact.\<close>

notepad
begin
  ML_val \<open>
    val bare = \<^prop>\<open>\<And>G. grp G \<Longrightarrow> cmon (grp.mon G) \<Longrightarrow> cgrp G\<close>;
    val applied = \<^prop>\<open>\<And>F n. relc (F n) \<Longrightarrow> grp (F (n :: nat))\<close>;
    val goal = \<^prop>\<open>cgrp g0\<close>;
    (*the assumption of prop, in the context that assumes it*)
    fun assumed prop =
      Assumption.add_assumes [Thm.cterm_of \<^context> prop] \<^context> |>> the_single;
    val extract =
      Attrib.attribute \<^context>
        (Attrib.check_src \<^context> (Token.make_src ("extract_concepts", Position.none) []));
    fun warnings f =
      (case FR.said f () of
        (Exn.Res _, ws) => space_implode " | " ws
      | (Exn.Exn exn, _) => Exn.reraise exn);
    fun applied_to atts prop =
      let val (th, ctxt) = assumed prop
      in warnings (fn () => Thm.proof_attributes atts th ctxt) end;
    val _ = FR.check_is "extract_concepts in a proof, a bare variable, not visible"
      (let val (th, ctxt) = assumed bare
       in warnings (fn () => Thm.proof_attributes [extract] th (Context_Position.set_visible false ctxt))
       end) "";
    val _ = FR.check_is "extract_concepts in a proof, a bare variable"
      (applied_to [extract] bare) (arbitrary_text "cgrp" "cgrp ?G");
    val _ = FR.check_is "extract_concepts in a proof, a variable applied"
      (applied_to [extract] applied) (arbitrary_text "grp" "grp (?F ?n)");
    (*not in normal form: relc g0 \<Longrightarrow> cgrp ?G*)
    val _ = FR.check_is "extract_concepts in a proof, a parameter inside"
      (let
         val ct = \<^cprop>\<open>relc g0 \<Longrightarrow> (\<And>G. cgrp G)\<close>;
         val ctxt = #2 (Assumption.add_assumes [ct] \<^context>);
       in warnings (fn () => Thm.proof_attributes [extract] (Thm.assume ct) ctxt) end)
      (arbitrary_text "cgrp" "cgrp ?G");
    val _ = FR.check_is "extract_concepts in a proof, a meta premise"
      (applied_to [extract] \<^prop>\<open>PROP Q \<Longrightarrow> grp g0\<close>)
      (nothing_text ("that has a meta premise falling out of HOL: " ^ quote "PROP Q"));
    val _ = FR.check_is "the hook"
      (let val (th, ctxt) = assumed bare
       in warnings (fn () => Concept_Reasoner.extract_concepts [th] ctxt) end) "";
    val minilang = Concept_Reasoner.extract_concepts_for_minilang;
    val _ = FR.check_is "Minilang's value, auto_concept_extraction off and on"
      (commas (map (Bool.toString o is_some o minilang)
        [\<^context>, Config.put Concept_Reasoner.auto_extraction true \<^context>]))
      "true, false";
    val _ = FR.check_is "Minilang's notes" (applied_to (the_list (minilang \<^context>)) bare) "";
    (*grp (gn 0) would be proved, its premise left as a condition, had the fact been a rule*)
    val witness = \<^prop>\<open>grp (gn 0)\<close>;
    val _ =
      FR.check_is "a rule of a proof that is taken: the method"
        (let val (th, ctxt) = assumed \<^prop>\<open>\<And>n. relc (gn n) \<Longrightarrow> grp (gn n)\<close>
         in method_proves (#2 (Thm.proof_attributes [extract] th ctxt)) witness end)
        "proved";
    val _ =
      FR.check_is "extract_concepts in a proof, a variable applied: the method"
        (let val (th, ctxt) = assumed applied
         in method_proves (#2 (Thm.proof_attributes [extract] th ctxt)) witness end)
        "not proved";
    val _ =
      FR.check_is "the hook, a variable applied: the method"
        (let val (th, ctxt) = assumed applied
         in method_proves (Concept_Reasoner.extract_concepts [th] ctxt) witness end)
        "not proved";
    val _ = FR.check_is "a premise of the goal, a bare variable" (warnings (fn () =>
      FR.check_is "a premise of the goal, a bare variable: the method"
        (method_proves \<^context> (Logic.mk_implies (bare, goal))) "not proved")) "";
  \<close>
end

section \<open>Where extract_concepts says that it does nothing (3.5)\<close>

text \<open>Where the user wrote it: on the working context of a locale too, and once more on the
  theory for each interpretation that the locale has there; not at an activation of what holds
  it, nor while the arguments of a method or the assumptions of a locale or class are read.  In
  the theory the line names another attribute ("named"), elsewhere not ("plain").\<close>

ML \<open>
local
  (*the commands of text on this theory, and the lines that extract_concepts gives while they
    run, sorted*)
  fun said text =
    let
      val thy = \<^theory>;
      val trs =
        Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text;
      fun run [] _ = ()
        | run (tr :: trs) st =
            (case Toplevel.command_errors tr st of
              ([], SOME st') => run trs st'
            | (errs, _) => error (cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs)));
      val ((), ws) =
        Thread_Messages.warnings (fn () => run trs (Toplevel.make_state (SOME (Context.Theory thy))));
    in
      ws |> filter (String.isPrefix "extract_concepts does nothing")
      |> map (fn w => if String.isSubstring "Please declare" w then "named" else "plain")
      |> sort_strings |> commas
    end;
  fun lines name text expected = FR.check_is ("extract_concepts says, " ^ name) (said text) expected;
  val rule = "\<And>G. grp G \<Longrightarrow> cmon (grp.mon G) \<Longrightarrow> cgrp G";
  fun in_proof text = "lemma True proof - " ^ text ^ " show True .. qed";
in
  val _ = lines "a theorem of the theory" "declare bare_intro [extract_concepts]" "named";
  val _ = lines "a lemma of a locale, then its interpretations"
    ("locale lw1 = fixes c :: nat begin lemmas r = bare_intro [extract_concepts] end " ^
     "interpretation lw1 0 . " ^ in_proof "interpret lw1 1 .") "plain";
  val _ = lines "a lemma of a locale, then a sublocale"
    ("locale lw5 = fixes c :: nat begin lemmas r = bare_intro [extract_concepts] end " ^
     "locale lw5' = fixes d :: nat sublocale lw5' \<subseteq> lw5 d .") "plain";
  val _ = lines "a lemma of a locale interpreted before"
    ("locale lw2 = fixes c :: nat interpretation lw2 0 . " ^
     "context lw2 begin lemmas r = bare_intro [extract_concepts] end") "named, plain";
  val _ = lines "a lemma of a class"
    "class lwc = fixes cc :: 'a begin lemmas r = bare_intro [extract_concepts] end" "named, plain";
  val _ = lines "an assumption of a locale"
    ("locale lw6 = fixes c :: nat assumes a [extract_concepts]: \"" ^ rule ^ "\"") "plain";
  val _ = lines "an assumption of a lemma"
    ("lemma assumes a [extract_concepts]: \"" ^ rule ^ "\" shows True ..") "plain";
  val _ = lines "assume" (in_proof ("{ assume a [extract_concepts]: \"" ^ rule ^ "\" }")) "plain";
  val _ = lines "have" (in_proof ("have r [extract_concepts]: \"" ^ rule ^ "\" by (fact bare_intro)"))
    "plain";
  val _ = lines "note" (in_proof "note bare_intro [extract_concepts]") "plain";
  val _ = lines "using" (in_proof "have True using bare_intro [extract_concepts] by simp") "plain";
  val _ = lines "simp add" (in_proof "have True by (simp add: bare_intro [extract_concepts])")
    "plain";
  val inner = "axiomatization where inner: \"relc g0 \<Longrightarrow> (\<And>G. cgrp G)\" and relc_g0: \"relc g0\" ";
  val _ = lines "a parameter inside" (inner ^ "declare inner [extract_concepts]") "plain";
  val _ = lines "use_concept"
    (inner ^ in_proof "use_concept \"\<And>K. cgrp K\" by (rule inner) (rule relc_g0)") "plain";
  val _ = lines "a bundle: its definition" "bundle lw3 = bare_intro [extract_concepts]" "";
  val _ = lines "a bundle: included in a proof, then into the theory"
    ("bundle lw4 = bare_intro [extract_concepts] lemma True including lw4 by simp unbundle lw4")
    "named, plain";
end
\<close>

section \<open>The record that Minilang requests (INDEX 5.5)\<close>

text \<open>Requested as Minilang requests it, with the type of INDEX 5.5 word for word; a type that
  differs stops this theory with "Cannot connect dynamic feature"\<close>

ML \<open>
local
  val minilang =
    @{dynamic_feature Concept.minilang ::
      \<open>{extract_concepts: Proof.context -> attribute option,
        import_facts: (binding option * Position.T * thm) list -> Proof.context ->
          (string * thm list) list * Proof.context,
        is_concept_fact: theory -> term -> bool,
        xOF:
          {prove_premise: Proof.context -> thm -> term -> thm option,
           too_many: Proof.context -> {rule: thm, premises: int, facts: int} -> string,
           unfilled: Proof.context ->
             {rule: thm, read: thm, facts: (thm * Position.T) option list, i: int, fact: thm,
              pos: Position.T, current: thm, at: int} -> string} ->
          Proof.context -> (thm * Position.T) option list -> thm -> thm,
        concept_fact_tac: Proof.context -> int -> tactic}\<close>}
      (Context.the_global_context ());
  val thy = Context.the_global_context ();
in
  val _ = FR.check_is "Concept.minilang is provided" (Bool.toString (is_some minilang)) "true";
  val _ = FR.check_is "is_concept_fact on a concept fact and on another proposition"
    (commas (map (Bool.toString o #is_concept_fact (the minilang) thy)
      [\<^prop>\<open>grp g0\<close>, \<^prop>\<open>relc g0\<close>]))
    "true, false";
end
\<close>

end
