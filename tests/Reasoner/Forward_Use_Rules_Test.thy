(*Forward-use rules (28 of CONCEPT_DESIGN_B_REASONING.md; part_d_plan.md 3.1, and the record of
  3.3): what the attributes concept_extraction and concept_intro make of a rule whose first
  premise is a concept fact, and what they say, in both modes.  What such a rule does in a
  traversal is in Forward_Use_Items_Test (session Concept_Item_Rules_Test); the texts in proofs
  and locales are in Local_Context_Warn_Test.  Each check is an assertion; what is checked goes
  to forward_use_rules_test.out next to this theory*)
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
  well (C ?S ==> D (C.q ?S) for rc and rc2)\<close>

axiomatization gprod :: "'a grp \<Rightarrow> 'b grp \<Rightarrow> ('a \<times> 'b) grp"
  and center :: "'a grp \<Rightarrow> 'a grp" and relc :: "'a grp \<Rightarrow> bool"
  and qm :: "'a mon \<Rightarrow> bool"
  where pg: "grp (gprod G H) \<Longrightarrow> grp G"
    and cr: "cgrp G \<Longrightarrow> relc G"
    and center_comm: "grp G \<Longrightarrow> cgrp (center G)"
    and rc: "rng R \<Longrightarrow> cmon (rng.mon R)"
    and rc2: "rng R \<Longrightarrow> qm (rng.mon R) \<Longrightarrow> cmon (rng.mon R)"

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
  printed where concept_extraction does not accept the rule without a word.\<close>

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
  formula.  The attribute extract_concepts takes nothing of such a theorem and says nothing, as
  in a proof.\<close>

axiomatization gn :: "nat \<Rightarrow> int grp" and g0 :: "int grp"
  where meta: "PROP P \<Longrightarrow> grp g0"
    and meta_inside: "(\<And>n. PROP P \<Longrightarrow> grp (gn n)) \<Longrightarrow> grp g0"
    and meta_eq: "(PROP P \<equiv> PROP Q) \<Longrightarrow> grp g0"
    and hol_eq: "n \<equiv> Suc m \<Longrightarrow> grp (gn n)"
    and meta_first: "(PROP P \<Longrightarrow> relc G) \<Longrightarrow> grp G"
    and meta_later: "grp (gprod G H) \<Longrightarrow> PROP P \<Longrightarrow> grp G"
    and hol_eq_later: "grp (gprod G H) \<Longrightarrow> n \<equiv> Suc m \<Longrightarrow> grp G"

ML \<open>
fun meta_text kind prem =
  "A " ^ kind ^ " rule cannot have a meta premise falling out of HOL: " ^ quote prem;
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
  val _ = check "extract_concepts" "meta" "neither";
  val _ = check "extract_concepts" "meta_inside" "neither";
  val _ = check "extract_concepts" "meta_eq" "neither";
  val _ = check "extract_concepts" "hol_eq" "table";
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

end
