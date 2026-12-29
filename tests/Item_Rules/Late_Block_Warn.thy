(*Test 11 of the plan of part c (32.7 of CONCEPT_DESIGN_B_REASONING.md): the limit line of a
  layer's completion is printed on the declaration in the block.  Lf, registered in a block of cg
  at the limit 5, begins at cg \<S> the chain of FCS \<S>, which only the limit ends.  The same
  declaration is run at the theory and in the block; in the block one more limit line is printed.
  A rule that the theory has completed is not walked for again: on a theory with cg zw, Lf
  declared twice prints the limit line of its walk once.  Then what a late pass prints: one limit
  line and one message of loops for all the entries that it walks (13.4, 15.3), at the declaration
  of a rule, at the beginning of a theory, at the item rules of a concept, at completions and in
  a layer.  Last, the context of an instance opens without a warning of the intro rules.  The
  commands run inside one ML command, whose thread alone the warnings are taken from*)
theory Late_Block_Warn
  imports Late_FG_World
begin

ML_file "../thread_messages.ML"

ML \<open>S1.start \<^theory>\<close>

declare hc [concept_intro]
setup \<open>S1.feed (Concept_Reasoner.Concept_Definition "fc_eq") @{thms dfc}\<close>

ML \<open>
structure LW =
struct

(*the theory that the commands of text give on thy; one that fails is an error*)
fun run text thy =
  let
    fun go [] st = Toplevel.theory_of st
      | go (tr :: trs) st =
          (case Toplevel.command_errors tr st of
            ([], SOME st') => go trs st'
          | _ => error ("Late_Block_Warn: a command failed in " ^ quote text));
  in
    go (Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text)
      (Toplevel.make_state (SOME (Context.Theory thy)))
  end;
(*a theory on base that the commands of text make, ended*)
fun child base name text =
  Theory.begin_theory (name, Position.none) [base] |> run text |> Theory.end_theory;

(*the messages among these warnings that tell of loops*)
val loop_messages = filter (String.isSubstring "of rules after one round");
(*how many places such a message counts*)
fun places msg =
  (case
    try (unprefix "concept extraction stopped loops of rules after one round, at ") msg
   of
    SOME rest => #1 (read_int (raw_explode rest))
  | NONE => 1);
(*its lines that name a fact, and how many rounds it shows*)
val facts = filter (String.isPrefix "  fact: ") o split_lines;
val rounds = length o filter (fn line => line = "  the round:") o split_lines;
(*k places, more than three: three shown, on f facts, each named once; the others counted*)
fun counts k f msg =
  places msg = k andalso rounds msg = 3 andalso
  length (facts msg) = f andalso not (has_duplicates (op =) (facts msg)) andalso
  List.last (split_lines msg) =
    "  and " ^ string_of_int (k - 3) ^ (if k = 4 then " more place" else " more places");
(*each fact stands directly above the round that begins at it*)
val facts_above_rounds =
  let
    fun ok [] = true
      | ok (line :: lines) =
          (case try (unprefix "  fact: ") line of
            SOME fact => is_prefix (op =) ["  the round:", "    " ^ fact] lines
          | NONE => true) andalso ok lines;
  in ok o split_lines end;

end
\<close>

ML \<open>
local
  val line = "concept extraction stopped at its limit (concept_extraction_limit = 5)";
  val is_line = String.isSubstring line;
  (*the limit lines that the commands of text print on the theory*)
  fun limit_lines text =
    length (filter is_line (#2 (Thread_Messages.warnings (fn () => LW.run text \<^theory>))));
  val at_theory = limit_lines
    "declare [[concept_extraction_limit = 5]]\ndeclare Lf [concept_intro]";
  val in_block = limit_lines
    "declare [[concept_extraction_limit = 5]]\ncontext cg\nbegin\ndeclare Lf [concept_intro]\nend";
  val zw =
    "axiomatization zw :: \"int group\" where cg_zw: \"cg zw\"\ndeclare cg_zw [concept_intro]\n" ^
    "declare [[concept_extraction_limit = 5]]\ndeclare Lf [concept_intro]";
  val once_ = limit_lines zw;
  val twice = limit_lines (zw ^ "\ndeclare Lf [concept_intro]");
in
  val _ = S1.pass \<^theory> (in_block = at_theory + 1)
    ["Block warning", "limit lines at the theory " ^ string_of_int at_theory,
     "in a block of cg " ^ string_of_int in_block];
  val _ = S1.pass \<^theory> (once_ >= 1 andalso twice = once_)
    ["Declared twice", "limit lines with Lf declared once " ^ string_of_int once_,
     "twice " ^ string_of_int twice];
end
\<close>

text \<open>A rule declared after group g1, ..., group g4 stops a loop at each of them, and at each
  entry of the world that reaches it: the message counts four places more than without them.  The
  three kinds: hd is a rule about an arbitrary structure, hd_all an entailment, and grow a
  forward-use rule.  Where the theory is not visible, the same is stored and nothing is
  printed\<close>

ML \<open>
  val groups =
    "axiomatization g1 :: \"int group\" and g2 :: \"int group\" and g3 :: \"int group\" " ^
      "and g4 :: \"int group\"\n" ^
    "  where h1: \"group g1\" and h2: \"group g2\" and h3: \"group g3\" and h4: \"group g4\"\n" ^
    "declare h1 [concept_intro] and h2 [concept_intro] and h3 [concept_intro] " ^
      "and h4 [concept_intro]\n";
  val _ =
    [("hd", "declare hd [concept_intro]"), ("hd_all", "declare hd_all [concept_intro]"),
     ("grow", "axiomatization where grow: \"group G \<Longrightarrow> group (derived G)\"\n" ^
        "declare grow [concept_extraction]")]
    |> List.app (fn (name, rule) =>
      let
        (*how many entries the theory has then, and the messages that tell of loops*)
        fun declared text thy =
          Thread_Messages.warnings (fn () => LW.run text thy)
          |> apfst (length o Concept_Reasoner.theory_propositions) |> apsnd LW.loop_messages;
        val (_, without) = declared rule \<^theory>;
        val (stored, found) = declared (groups ^ rule) \<^theory>;
        val (stored', hidden) =
          declared (groups ^ rule) (Context_Position.set_visible_global false \<^theory>);
        val k = fold (fn msg => fn n => LW.places msg + n) without 0;
      in
        List.app (S1.note \<^theory>) found;
        S1.pass \<^theory> (length without <= 1 andalso length found = 1)
          ["Loops, " ^ name, "one message for all the entries"];
        S1.pass \<^theory> (forall (LW.counts (k + 4) 3) found)
          ["Loops, " ^ name, "at " ^ string_of_int (k + 4) ^ " places, " ^ string_of_int k ^
            " without the four facts; three shown, the others counted"];
        S1.pass \<^theory> (null hidden andalso stored' = stored)
          ["Loops, " ^ name, "not visible: no message, and as many entries"]
      end);
\<close>

text \<open>The limit stops Lf at cg zw1 and at cg zw2, as the pieces that the theory keeps say: one
  line\<close>

ML \<open>
  val low = "declare [[concept_extraction_limit = 5]]\n";
  val is_line = String.isSubstring "concept extraction stopped at its limit";
  val cgs =
    "axiomatization zw1 :: \"int group\" and zw2 :: \"int group\"\n" ^
    "  where cg_zw1: \"cg zw1\" and cg_zw2: \"cg zw2\"\n" ^
    "declare cg_zw1 [concept_intro] and cg_zw2 [concept_intro]\n";
  (*whether the theory keeps work that the limit has stopped at a fact on the constant x*)
  fun stopped_on thy x =
    #pieces (Concept_Reasoner.stored_work thy)
    |> exists (fn {key, ...} => Term.exists_Const (fn (c, _) => Long_Name.base_name c = x) key);
  val (thy_low, ws) =
    Thread_Messages.warnings (fn () =>
      LW.run (low ^ cgs ^ "declare Lf [concept_intro]") \<^theory>);
  val _ = List.app (S1.note \<^theory>) ws;
  val _ = S1.pass \<^theory> (forall (stopped_on thy_low) ["zw1", "zw2"])
    ["Limit", "the late pass of Lf is stopped at cg zw1 and at cg zw2"];
  val _ = S1.pass \<^theory> (length (filter is_line ws) = 1) ["Limit", "one line for the two"];
\<close>

text \<open>The beginning of a theory: hd_all and Lf in one parent, the facts in the other.  With the
  four groups the message counts four places, for the parent has walked the entries of the world;
  with the cg facts beside them, and the limit 5, a message and a limit line are printed.  With
  one fact the text is the one that the fact gives where it is declared after the rule\<close>

ML \<open>
  fun merged name parents =
    #2 (Thread_Messages.warnings (fn () => Theory.begin_theory (name, Position.none) parents));
  val rules = low ^ "declare hd_all [concept_intro] and Lf [concept_intro]";
  val with_rules = LW.child \<^theory> "Warn_Rules" rules;
  val with_groups = LW.child \<^theory> "Warn_Facts" (low ^ groups);
  val with_all = LW.child \<^theory> "Warn_All" (low ^ groups ^ cgs);
  val at_groups = merged "Warn_Groups" [with_groups, with_rules];
  val _ = List.app (S1.note \<^theory>) at_groups;
  val _ = S1.pass \<^theory>
    (map (LW.counts 4 3) (LW.loop_messages at_groups) = [true] andalso
      not (exists is_line at_groups))
    ["Beginning of a theory", "one message, at 4 places, and no limit line"];
  val _ = S1.pass \<^theory> (forall LW.facts_above_rounds (LW.loop_messages at_groups))
    ["Beginning of a theory", "each fact stands directly above its own round"];
  val at_both = merged "Warn_Both" [with_all, with_rules];
  val _ = List.app (S1.note \<^theory>) at_both;
  val _ = S1.pass \<^theory>
    (length (LW.loop_messages at_both) = 1 andalso length (filter is_line at_both) = 1)
    ["Beginning of a theory", "loops and the limit: one message and one limit line"];
  val one_fact =
    "axiomatization g0 :: \"int group\" where h0: \"group g0\"\ndeclare h0 [concept_intro]";
  val with_one = LW.child \<^theory> "Warn_Fact" (low ^ one_fact);
  val at_one = LW.loop_messages (merged "Warn_One" [with_one, with_rules]);
  val at_fact =
    LW.loop_messages
      (#2 (Thread_Messages.warnings (fn () =>
        Theory.begin_theory ("Warn_After", Position.none) [with_rules] |> LW.run one_fact)));
  val _ = S1.pass \<^theory> (length at_one = 1 andalso at_one = at_fact)
    ["Beginning of a theory", "one entry: the text of the fact declared after the rule"];
\<close>

text \<open>An entry that two declarations of equations complete to one entry: uv, with the equation
  u_eq and with v_eq, for the form of the one step takes the other equation too.  The completion
  is walked once: one place\<close>

ML \<open>
  val uv =
    "axiomatization pr :: \"int group \<Rightarrow> int group \<Rightarrow> int group\"\n" ^
    "  and u1 :: \"nat \<Rightarrow> int group\" and u2 :: \"nat \<Rightarrow> int group\"\n" ^
    "  and v1 :: \"nat \<Rightarrow> int group\" and v2 :: \"nat \<Rightarrow> int group\"\n" ^
    "  where u_eq: \"u1 (Suc n) = u2 n\" and v_eq: \"v1 (Suc n) = v2 n\"\n" ^
    "    and uv: \"group (pr (u1 n) (v1 n))\"\n" ^
    "declare hd_all [concept_intro]";
  fun feed name thy =
    S1.feed (Concept_Reasoner.Concept_Definition name) [Global_Theory.get_thm thy name] thy;
  val with_equations = LW.run uv \<^theory> |> feed "u_eq" |> feed "v_eq";
  val (thy_uv, ws_uv) =
    Thread_Messages.warnings (fn () => LW.run "declare uv [concept_intro]" with_equations);
  val at_uv = LW.loop_messages ws_uv;
  val _ = List.app (S1.note \<^theory>) at_uv;
  val walked =
    S4.with_conclusion thy_uv (Proof_Context.init_global thy_uv) "group (pr (u2 ?n) (v2 ?n))"
      (Concept_Reasoner.theory_propositions thy_uv)
    |> map (fn p =>
        (case Concept_Reasoner.entry_note thy_uv p of
          SOME (SOME {walked, ...}, _) => sort_strings walked
        | _ => []));
  val _ = S1.pass \<^theory> (walked = [["concept u_eq", "concept v_eq"]])
    ["Completions", "one entry, which both declarations complete"];
  val _ = S1.pass \<^theory> (map LW.places at_uv = [1, 1])
    ["Completions", "one place at uv, and one at the entry that it is completed to"];
\<close>

text \<open>The item rules of a concept declared after hd_all: one message for the four, and one for
  the fact of the block that the command opens, with a loop at that fact and at each of its four
  items.  A layer: hd_all declared in a block that has four facts with a loop each, or two facts
  with two each, at the fact and at its item; the rule that the theory gets has the assumptions
  of the block as premises, and the message of the theory's own pass names none of them\<close>

ML \<open>
  val constants =
    "consts e1 :: \"'a group \<Rightarrow> 'a group\" e2 :: \"'a group \<Rightarrow> 'a group\" " ^
      "e3 :: \"'a group \<Rightarrow> 'a group\" e4 :: \"'a group \<Rightarrow> 'a group\"\n";
  val header =
    "concept 'a four = \"'a group\" + assumes i1: \"group (e1 \<S>)\" " ^
      "and i2: \"group (e2 \<S>)\" and i3: \"group (e3 \<S>)\" and i4: \"group (e4 \<S>)\"";
  val with_rule = LW.run (constants ^ "declare hd_all [concept_intro]") \<^theory>;
  val at_items =
    LW.loop_messages (#2 (Thread_Messages.warnings (fn () => LW.run header with_rule)));
  val _ = List.app (S1.note \<^theory>) at_items;
  (*the facts of the item rules have the premise four \<S>, the fact of the block has none*)
  fun of_items msg = forall (String.isSubstring "\<Longrightarrow>") (LW.facts msg);
  val _ = S1.pass \<^theory>
    (map of_items at_items = [true, false] andalso LW.counts 4 3 (hd at_items))
    ["Item rules", "one message for the four, at 4 places, then that of the block's fact"];
  val _ = S1.pass \<^theory> (LW.counts 5 1 (nth at_items 1))
    ["Item rules", "the block's fact: 5 places on one fact, three shown"];
  (*the messages that a block on thy with these assumptions gives at them, hd_all declared in it*)
  fun in_layer thy assumptions =
    let
      val text =
        "context notes [[auto_concept_extraction]] fixes A B C D :: \"int group\"\n" ^
        "  assumes " ^ space_implode " and " (map quote assumptions) ^ "\n" ^
        "begin\ndeclare hd_all [concept_intro]\nend";
      fun on_assumption fact =
        not (String.isSubstring "\<Longrightarrow>" fact) andalso
        exists (fn a => String.isSuffix a fact) assumptions;
      val found =
        LW.loop_messages (#2 (Thread_Messages.warnings (fn () => LW.run text thy)))
        |> filter (exists on_assumption o LW.facts);
    in List.app (S1.note \<^theory>) found; found end;
  val _ = S1.pass \<^theory>
    (map (LW.counts 4 3) (in_layer \<^theory> ["group A", "group B", "group C", "group D"]) = [true])
    ["Layer", "one message for the four facts of the block, at 4 places"];
  val with_single =
    LW.run (constants ^ "concept 'a single = \"'a group\" + assumes j1: \"group (e1 \<S>)\"")
      \<^theory>;
  val _ = S1.pass \<^theory>
    (map (LW.counts 4 2) (in_layer with_single ["single A", "single B"]) = [true])
    ["Layer", "two facts with two loops each: 4 places, three shown on the two facts"];
\<close>

text \<open>The traversal's own intro! additions print nothing (CONCEPT_STRENGTHEN_FIRST_PLAN.md 1.2): the
  context of zp opens without a warning, though the declaration of zp has made its fact a safe
  intro rule already\<close>

concept 'a pt = p1 :: 'a + p2 :: 'a
concept_instance zp: pt where p1 = "0 :: nat"  p2 = "1"
  done

ML \<open>
  val (_, at_zp) = Thread_Messages.warnings (fn () => LW.run "context zp\nbegin" \<^theory>);
  val _ = List.app (S1.note \<^theory>) at_zp;
  val _ = S1.pass \<^theory> (null at_zp) ["Intro rules", "context zp begin: no warning"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
