(*What a tool asks of a proposition: the rules of the theory that the search would use on it as a
  goal (Concept_Search.backward_rules), and those that assumption destruction would use on it as a
  fact (Concept_Search.forward_rules), with their recorded names.  The proposition is a pattern:
  its schematic variables stand for anything.  The lists expected are those that TAT's plan says
  (QUERY_TOOLS_PLAN.md 3.2, 6, D16), in its order.  Each check is an assertion; what is checked
  goes to rules_of_test.out next to this theory*)
theory Rules_Of_Test
  imports Concept.Concept
begin

ML_file "../thread_messages.ML"

concept 'a mon = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a cmon = "'a mon"
concept 'a grp = "'a mon" + inv :: "'a \<Rightarrow> 'a"
concept 'a cgrp = "'a grp" + assumes cm: "cmon (grp.mon \<S>)"
concept 'a agrp = "'a grp" + assumes agrp_triv: "True"
concept 'a ngrp = "'a grp" + assumes ngrp_triv: "True"
concept 'a sgrp = "'a grp" + assumes sgrp_triv: "True"

consts
  center :: "'a grp \<Rightarrow> 'a grp"
  quot :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
  gprod :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
  subgroup :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
  normal :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
  fin :: "'a grp \<Rightarrow> bool"

text \<open>The lemmas, none of them declared: each test declares those that it names in a theory of
  its own.\<close>

lemma center_cgrp: "grp G \<Longrightarrow> cgrp (center G)" sorry
lemma center_grp: "fin G \<Longrightarrow> grp (center G)" sorry
lemma center_agrp: "fin G \<Longrightarrow> agrp (center G)" sorry
lemma center_int: "fin G \<Longrightarrow> cgrp (center (G :: int grp))" sorry
lemma quot_cgrp: "cgrp G \<Longrightarrow> normal N G \<Longrightarrow> cgrp (quot G N)" sorry
lemma quot_center: "fin G \<Longrightarrow> cgrp (quot G (center G))" sorry

lemma cgrp_fin: "cgrp S \<Longrightarrow> fin S \<Longrightarrow> agrp S" sorry
lemma grp_fin: "grp S \<Longrightarrow> fin S \<Longrightarrow> agrp S" sorry
lemma conc_fin: "concept S \<Longrightarrow> fin S \<Longrightarrow> agrp S" sorry
lemma conc_mon_fin: "concept (grp.mon S) \<Longrightarrow> fin S \<Longrightarrow> agrp S" sorry
lemma cgrp_agrp: "cgrp S \<Longrightarrow> agrp S" sorry
lemma cgrp_ngrp: "cgrp S \<Longrightarrow> ngrp S" sorry
lemma ngrp_sgrp: "ngrp S \<Longrightarrow> sgrp S" sorry

lemma sub_grp: "subgroup H G \<Longrightarrow> grp H" sorry
lemma sub_cgrp: "subgroup H G \<Longrightarrow> cgrp G \<Longrightarrow> cgrp H" sorry
lemma sub_center: "subgroup (center G) G \<Longrightarrow> grp G" sorry
lemma prod_grp: "grp (gprod G H) \<Longrightarrow> grp G" sorry
lemma prod_cgrp: "cgrp (gprod G H) \<Longrightarrow> cgrp H" sorry
lemma prod_swap: "grp (gprod G H) \<Longrightarrow> grp (gprod H G)" sorry
lemma center_down: "cgrp (center G) \<Longrightarrow> grp (center G)" sorry

text \<open>What an item of the list of agrp states, which the definition of agrp does not name.\<close>

lemma agrp_mon: "agrp S \<Longrightarrow> mon (grp.mon S)" sorry

ML \<open>
structure RO =
struct

structure R = Concept_Reasoner;
val out = \<^master_dir> + \<^path>\<open>rules_of_test.out\<close>;
val _ = File.write out "";
fun note s = File.append out (s ^ "\n");
fun check_is name actual expected =
  (note ((if actual = expected then "PASS " else "FAIL ") ^ name ^ ": " ^ actual);
   if actual = expected then ()
   else error ("rules of test, " ^ name ^ ": " ^ quote actual ^ ", expected " ^ quote expected));

(*the theory with the concepts and the lemmas above, none of them declared*)
val base = \<^theory>;

(*the theory that the attribute text, as "concept_intro", gives on th*)
fun declared text th thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val toks =
      Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
    val src =
      Attrib.check_src ctxt (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
  in #2 (Thm.theory_attributes [Attrib.attribute_global thy src] th thy) end;

(*a lemma with the attribute that declares it*)
fun intro name = (name, "concept_intro");
fun extraction name = (name, "concept_extraction");

(*G, H and N fixed at one type: these stand for themselves, with their type*)
fun fixing ctxt =
  let val T = Syntax.read_typ ctxt "'a grp" in
    fold (fn x => fn c =>
        Proof_Context.add_fixes [(Binding.name x, SOME T, NoSyn)] c |> #2
        |> Variable.declare_term (Free (x, T)))
      ["G", "H", "N"] ctxt
  end;

(*thy with these lemmas declared in this order, each given with its attribute*)
fun with_rules thy rules =
  fold (fn (name, text) => declared text (Global_Theory.get_thm thy name)) rules thy
  |> Proof_Context.init_global |> fixing;

(*ctxt with these facts in hand, as the assumptions of a statement put them*)
fun handed facts ctxt =
  let
    val (ths, ctxt') =
      fold_map (fn source => fn c =>
        let val prop = Syntax.read_prop c (Syntax.implode_input source)
        in Assumption.add_assumes [Thm.cterm_of c prop] c |>> the_single end) facts ctxt;
  in R.extract_concepts ths ctxt' end;

(*a proposition as a tool reads a pattern*)
fun read ctxt source =
  Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_pattern ctxt)
    (Syntax.implode_input source);

(*the lemmas by which a rule without a name is known*)
val lemmas = ["center_cgrp", "sub_grp", "agrp_mon"];

(*a rule by its name under this theory, and whether the fact of that name states it; one without
  a name by the lemma that it states*)
fun rule ctxt {thm = th, name} =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun states th' = R.rule_prop th' aconv R.rule_prop th;
  in
    if Thm_Name.is_empty name then
      "a rule without a name that states " ^
        the_default "no lemma" (find_first (states o Global_Theory.get_thm thy) lemmas)
    else
      unprefix "Rules_Of_Test." (Thm_Name.print name) ^
        (if states (Global_Theory.get_thm_name thy (name, Position.none)) then ""
         else ", which states something else")
  end;

fun rules _ [] = "no rule"
  | rules ctxt ths = commas (map (rule ctxt) ths);

(*f (): its result, with whatever it prints in this thread*)
fun said f =
  let
    val (((x, warnings), traces), writelns) =
      Thread_Messages.writelns (fn () => Thread_Messages.tracing (fn () =>
        Thread_Messages.warnings f));
  in
    x ^
      (case warnings @ traces @ writelns of
        [] => ""
      | messages => "; printed: " ^ commas messages)
  end;

fun check kind asked what ctxt source expected =
  check_is (kind ^ " " ^ Input.string_of source ^ ", " ^ what)
    (said (fn () => rules ctxt (asked ctxt (read ctxt source)))) expected;

val backward = check "goal" Concept_Search.backward_rules;
val forward = check "fact" Concept_Search.forward_rules;

(*among the rules, the one that states the lemma a, by its name*)
fun stating ctxt rules a =
  let val th = Global_Theory.get_thm (Proof_Context.theory_of ctxt) a in
    (case filter (fn {thm = th', ...} => R.rule_prop th' aconv R.rule_prop th) rules of
      [] => "not there"
    | [r as {name, ...}] => if Thm_Name.is_empty name then "no name" else rule ctxt r
    | _ => "there more than once")
  end;

(*the rule that states the lemma a among those of the goal, by its name; where a fact is given,
  among those of the fact too: the same both ways*)
fun check_rule ctxt goal fact a expected =
  let
    fun named asked source = stating ctxt (asked ctxt (read ctxt source)) a;
    val g = named Concept_Search.backward_rules goal;
  in
    check_is
      ("goal " ^ Input.string_of goal ^
        (case fact of SOME source => " and fact " ^ Input.string_of source | NONE => "") ^
        ", the rule " ^ a)
      (case Option.map (named Concept_Search.forward_rules) fact of
        SOME f => if f = g then g else "goal: " ^ g ^ "; fact: " ^ f
      | NONE => g)
      expected
  end;

(*the lemmas in the order of their theorems, in which the table has the entries of a key*)
fun in_order names =
  commas (sort (Thm.thm_ord o apply2 (Global_Theory.get_thm base)) names);

(*entailments in the order of their propositions, in which the list has them*)
fun by_statement names =
  commas
    (sort (Term_Ord.fast_term_ord o apply2 (R.rule_prop o Global_Theory.get_thm base)) names);

(*the context in which the commands of a text, run on thy, end, inside a block that the text
  leaves open; its warnings are dropped*)
fun in_block thy text =
  let
    fun go [] st = Toplevel.context_of st
      | go (tr :: trs) st =
          (case Toplevel.command_errors tr st of
            ([], SOME st') => go trs st'
          | (errs, _) => error (cat_lines (map (#2 o #1) errs)));
    val trs =
      Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text;
  in
    #1 (Thread_Messages.warnings (fn () =>
      go trs (Toplevel.make_state (SOME (Context.Theory thy))))) |> fixing
  end;

end
\<close>


section \<open>The rules of a goal\<close>

text \<open>The entries at the key of the goal stand in the order of their theorems, whatever the
  order of the declarations; then come the rules about an arbitrary structure, and the
  entailments.  A rule of a concept that gives that of the goal is among them: cgrp gives grp by
  the definitions, and agrp by cgrp_agrp.  That entailment is no rule of a goal grp, which the
  definitions have from cgrp, nor of a goal sgrp, to which two others lead from cgrp.\<close>

ML \<open>
  val _ = RO.note "== the rules of a goal";
  local
    open RO;
    val two = [intro "center_cgrp", intro "center_grp"];
    val any = [intro "cgrp_fin", intro "center_agrp"];
    val entailed = [intro "cgrp_agrp", intro "center_cgrp"];
    val others = [intro "quot_cgrp", extraction "sub_grp"];
    val chain = [intro "cgrp_ngrp", intro "cgrp_agrp", intro "ngrp_sgrp"];
  in
    val _ = backward "one rule" (with_rules base [intro "center_cgrp"])
      \<open>cgrp (center H)\<close> "center_cgrp";
    val _ = backward "two rules" (with_rules base two) \<open>grp (center H)\<close>
      (in_order ["center_cgrp", "center_grp"]);
    val _ = backward "two rules, declared the other way round" (with_rules base (rev two))
      \<open>grp (center H)\<close> (in_order ["center_cgrp", "center_grp"]);
    val _ = backward "a rule about an arbitrary structure after that of the key"
      (with_rules base any) \<open>agrp (center H)\<close> "center_agrp, cgrp_fin";
    val _ = backward "the first alone" (with_rules base any) \<open>agrp H\<close> "cgrp_fin";
    val _ = backward "an entailment" (with_rules base entailed) \<open>agrp (center H)\<close>
      "center_cgrp, cgrp_agrp";
    val _ = backward "the entailment alone" (with_rules base entailed) \<open>agrp H\<close> "cgrp_agrp";
    val _ = backward "an entailment to a concept below" (with_rules base entailed)
      \<open>grp (center H)\<close> "center_cgrp";
    val _ = backward "two entailments on the way, a third that is not" (with_rules base chain)
      \<open>sgrp H\<close> (by_statement ["cgrp_ngrp", "ngrp_sgrp"]);
    val _ = backward "rules of other structures and of facts" (with_rules base others)
      \<open>cgrp (center H)\<close> "no rule";
    val _ = backward "no concept fact" (with_rules base others) \<open>subgroup H G\<close> "no rule";
    val _ = backward "a rule of the definition, with the name of its assumption"
      (with_rules base []) \<open>cmon (grp.mon H)\<close> "cgrp.cm";
    val _ = backward "a rule without a name hint"
      (base
        |> declared "concept_intro"
            (Thm.untag_rule Markup.nameN (Global_Theory.get_thm base "center_cgrp"))
        |> Proof_Context.init_global |> fixing)
      \<open>cgrp (center H)\<close> "a rule without a name that states center_cgrp";
  end
\<close>

text \<open>A fact at hand is no rule: the table of the context has cgrp H, and the list has not.\<close>

ML \<open>
  local
    open RO;
    val ctxt = handed [\<open>cgrp H\<close>] (with_rules base [intro "cgrp_fin"]);
    val goal = read ctxt \<open>cgrp H\<close>;
  in
    val _ = check_is "the table of the context at cgrp H"
      (if null (R.entries_for ctxt goal) then "no entry" else "an entry") "an entry";
    val _ = backward "a fact at hand" ctxt \<open>cgrp H\<close> "no rule";
    val _ = backward "a fact at hand from which a rule gives the goal" ctxt \<open>agrp H\<close>
      "cgrp_fin";
  end
\<close>


section \<open>A pattern for a goal\<close>

text \<open>A variable for the structure: every key, in the order of their names, not of the
  declarations.  A variable inside: quot_center meets quot H ?N where ?N is center H, so rule
  and pattern both get values, and it meets no quot ?K ?K.  center_int is of one type.  A
  variable applied to H is no higher-order pattern: the variables of the pattern are then
  fixed, so that only a rule about an arbitrary structure matches.\<close>

ML \<open>
  val _ = RO.note "== a pattern for a goal";
  local
    open RO;
    val keys = with_rules base [intro "quot_cgrp", intro "center_cgrp", extraction "sub_grp"];
    val inside = with_rules base [intro "quot_center"];
    val typed = with_rules base [intro "center_int"];
    val applied = with_rules base [intro "cgrp_fin", intro "center_agrp"];
  in
    val _ = backward "a variable for the structure" keys \<open>cgrp ?K\<close> "center_cgrp, quot_cgrp";
    val _ = backward "a dummy for the structure" keys \<open>cgrp _\<close> "center_cgrp, quot_cgrp";
    val _ = backward "a name for the structure" keys \<open>cgrp H\<close> "no rule";
    val _ = backward "a rule about an arbitrary structure after every key" applied
      \<open>agrp ?K\<close> "center_agrp, cgrp_fin";
    val _ = backward "a variable inside" inside \<open>cgrp (quot H ?N)\<close> "quot_center";
    val _ = backward "a name inside" inside \<open>cgrp (quot H N)\<close> "no rule";
    val _ = backward "a variable twice" inside \<open>cgrp (quot ?K ?K)\<close> "no rule";
    val _ = backward "a type that the pattern leaves open" typed \<open>cgrp (center ?K)\<close>
      "center_int";
    val _ = backward "another type" typed \<open>cgrp (center H)\<close> "no rule";
    val _ = backward "no higher-order pattern" applied \<open>agrp (?f H)\<close> "cgrp_fin";
  end
\<close>


section \<open>The rules of a fact\<close>

text \<open>For a relation the extraction rules whose first premise it matches, in the order of their
  declarations.  For a concept fact first the forward-use rules under its concept and its
  ancestors, in one order too; then the items of the list of its concept; then the rules about
  an arbitrary structure, and the entailments, with a premise on its structure.\<close>

ML \<open>
  val _ = RO.note "== the rules of a fact";
  local
    open RO;
    val subs = [extraction "sub_cgrp", extraction "sub_grp"];
    val prods = [extraction "prod_grp", extraction "prod_cgrp"];
    val all = [extraction "prod_grp", intro "cgrp_fin", intro "grp_fin"];
  in
    val _ = forward "two extraction rules" (with_rules base subs) \<open>subgroup H G\<close>
      "sub_cgrp, sub_grp";
    val _ = forward "declared the other way round" (with_rules base (rev subs))
      \<open>subgroup H G\<close> "sub_grp, sub_cgrp";
    val _ = forward "another relation" (with_rules base subs) \<open>normal H G\<close> "no rule";
    val _ = forward "a rule without a name hint"
      (base
        |> declared "concept_extraction"
            (Thm.untag_rule Markup.nameN (Global_Theory.get_thm base "sub_grp"))
        |> Proof_Context.init_global |> fixing)
      \<open>subgroup H G\<close> "a rule without a name that states sub_grp";
    val _ = forward "an assumption of the concept" (with_rules base []) \<open>cgrp H\<close> "cgrp.cm";
    val _ = forward "an item by a rule of another concept" (with_rules base []) \<open>agrp H\<close>
      "a rule without a name that states agrp_mon";
    val _ = forward "every kind, the first and the last under an ancestor"
      (with_rules base all) \<open>cgrp (gprod G H)\<close> "prod_grp, cgrp.cm, cgrp_fin, grp_fin";
    val _ = forward "two forward-use rules, that of the ancestor first"
      (with_rules base prods) \<open>cgrp (gprod G H)\<close> "prod_grp, prod_cgrp, cgrp.cm";
    val _ = forward "declared the other way round" (with_rules base (rev prods))
      \<open>cgrp (gprod G H)\<close> "prod_cgrp, prod_grp, cgrp.cm";
    val _ = forward "an entailment" (with_rules base [intro "cgrp_agrp"]) \<open>cgrp H\<close>
      "cgrp.cm, cgrp_agrp";
    val _ = forward "a rule used backwards, whose conclusion it is"
      (with_rules base [intro "center_cgrp"]) \<open>cgrp (center H)\<close> "cgrp.cm";
  end
\<close>

text \<open>The predicate concept: a rule with the premise concept S is one of every fact on a
  structure of its type, and of concept on a structure whose type is open, not of one on a
  structure of another type.  The premise of conc_mon_fin has the form of that of conc_fin: the
  two rules are one entry, with the name of the first.\<close>

ML \<open>
  local
    open RO;
    val ctxt = with_rules base [intro "conc_fin"];
    val twice = with_rules base [intro "conc_fin", intro "conc_mon_fin"];
  in
    val _ = forward "a fact of concept" ctxt \<open>concept H\<close> "conc_fin";
    val _ = forward "no rule on concept" (with_rules base []) \<open>concept H\<close> "no rule";
    val _ = forward "a fact of a concept" ctxt \<open>grp H\<close> "grp.mon, conc_fin";
    val _ = forward "a structure whose type is open" ctxt \<open>concept _\<close> "conc_fin";
    val _ = forward "a structure of another type" ctxt \<open>concept (M :: 'a mon)\<close> "no rule";
    val _ = forward "two rules with one form" twice \<open>concept H\<close> "conc_fin";
    val _ = forward "two rules with one form, on a fact of a concept" twice \<open>grp H\<close>
      "grp.mon, conc_fin";
  end
\<close>

text \<open>A rule that concludes what the definitions give of the fact is used on no instance of
  it: agrp H gives grp H and concept H, under which grp_fin and conc_fin are found, and is what
  they conclude; center_down concludes a parent of its premise.  prod_swap concludes the fact
  itself where the two parts are one, and only there.\<close>

ML \<open>
  local
    open RO;
    val ctxt = with_rules base [intro "grp_fin", intro "conc_fin"];
    val down = with_rules base [extraction "center_down"];
    val swap = with_rules base [extraction "prod_swap"];
  in
    val _ = forward "rules that conclude it" ctxt \<open>agrp H\<close>
      "a rule without a name that states agrp_mon";
    val _ = forward "a forward-use rule that concludes a parent" down \<open>cgrp (center H)\<close>
      "cgrp.cm";
    val _ = forward "a forward-use rule on two parts" swap \<open>grp (gprod G H)\<close>
      "prod_swap, grp.mon";
    val _ = forward "on one part twice" swap \<open>grp (gprod G G)\<close> "grp.mon";
    val _ = forward "on a variable and a part" swap \<open>grp (gprod ?K G)\<close> "prod_swap, grp.mon";
    val _ = forward "on a variable twice" swap \<open>grp (gprod ?K ?K)\<close> "grp.mon";
  end
\<close>

text \<open>A pattern: what a name does not match, a variable may meet.\<close>

ML \<open>
  local
    open RO;
    val ctxt = with_rules base [extraction "sub_center", extraction "prod_grp"];
  in
    val _ = forward "a name in a relation" ctxt \<open>subgroup H G\<close> "no rule";
    val _ = forward "a variable in a relation" ctxt \<open>subgroup ?K G\<close> "sub_center";
    val _ = forward "a variable twice in a relation" ctxt \<open>subgroup ?K ?K\<close> "no rule";
    val _ = forward "the same, where a failed unification is traced"
      (Config.put Pattern.unify_trace_failure true ctxt) \<open>subgroup ?K ?K\<close> "no rule";
    val _ = forward "a name for the structure" ctxt \<open>cgrp H\<close> "cgrp.cm";
    val _ = forward "a variable for the structure" ctxt \<open>cgrp ?K\<close> "prod_grp, cgrp.cm";
  end
\<close>


section \<open>In an open block\<close>

text \<open>A rule that an earlier lemma of the block declares is one of the theory: in a block
  without a name, and in that of a concept, where it has the name under the concept, and the
  fact of the block itself is at hand.  A locale keeps the rule, which takes no effect until
  the locale is interpreted.\<close>

ML \<open>
  val _ = RO.note "== in an open block";
  local
    open RO;
    val unnamed =
      in_block base
        "context begin\n\
        \lemma center_b [concept_intro]: \"grp G \<Longrightarrow> cgrp (center G)\" sorry\n\
        \lemma sub_b [concept_extraction]: \"subgroup H G \<Longrightarrow> grp H\" sorry\n";
    val of_concept =
      in_block base
        "context cgrp begin\n\
        \lemma center_c [concept_intro]: \"cgrp (center \<S>)\" sorry\n";
    val of_locale =
      in_block base
        "locale block = fixes K :: \"'a grp\"\n\
        \context block begin\n\
        \lemma center_l [concept_intro]: \"grp G \<Longrightarrow> cgrp (center G)\" sorry\n";
  in
    val _ = backward "in a block without a name" unnamed \<open>cgrp (center H)\<close> "center_b";
    val _ = forward "in a block without a name" unnamed \<open>subgroup H G\<close> "sub_b";
    val _ = backward "in the block of cgrp" of_concept \<open>cgrp (center \<S>)\<close> "cgrp.center_c";
    val _ = check_is "the table of the block of cgrp at its own fact"
      (if null (R.entries_for of_concept (read of_concept \<open>cgrp \<S>\<close>)) then "no entry"
       else "an entry") "an entry";
    val _ = backward "in the block of cgrp, its own fact" of_concept \<open>cgrp \<S>\<close> "no rule";
    val _ = forward "in the block of cgrp" of_concept \<open>cgrp \<S>\<close> "cgrp.cm";
    val _ = backward "in the block of a locale" of_locale \<open>cgrp (center H)\<close> "no rule";
  end
\<close>


section \<open>A goal and a fact written otherwise than their forms\<close>

text \<open>The form of wrap.r (mkw K) is K where concept K holds.  wr_cgrp meets the goal as it is
  written, center_cgrp its form.  A fact is taken apart in its form alone.\<close>

concept 'a wrap = r :: "'a grp" + assumes wr: "grp r"

setup \<open>fn thy =>
  let
    val G = Free ("G", Syntax.read_typ_global thy "'a grp");
    val ctxt = Variable.declare_term G (Proof_Context.init_global thy);
  in
    #2 (Concept_Type.define_instance ctxt
      {family = NONE, name = Binding.name "mkw", define = true,
       concept = ([Syntax.read_typ_global thy "'a"], Sign.intern_const thy "wrap"), params = [G],
       where_ = [(true, ([("r", Position.none)], "G"))], premises = [], conditions = NONE} thy
      |> (fn {define, ...} => define [] thy))
  end\<close>

lemma wr_cgrp: "fin (wrap.r W) \<Longrightarrow> cgrp (wrap.r W)" sorry

ML \<open>
  val _ = RO.note "== written otherwise than the form";
  local
    open RO;
    val ctxt =
      with_rules \<^theory> [intro "center_cgrp", intro "wr_cgrp", extraction "prod_grp"]
      |> handed [\<open>concept (center H)\<close>, \<open>concept (gprod G H)\<close>];
    fun form source =
      let val t = R.form_prop (the (R.form_of_goal ctxt (read ctxt source)))
      in fn source' => if t aconv read ctxt source' then Input.string_of source' else "another" end;
  in
    val _ = check_is "the form of cgrp (wrap.r (mkw (center H)))"
      (form \<open>cgrp (wrap.r (mkw (center H)))\<close> \<open>cgrp (center H)\<close>) "cgrp (center H)";
    val _ = backward "as it is written, then its form" ctxt
      \<open>cgrp (wrap.r (mkw (center H)))\<close> "wr_cgrp, center_cgrp";
    val _ = forward "its form" ctxt \<open>cgrp (wrap.r (mkw (gprod G H)))\<close> "prod_grp, cgrp.cm";
  end
\<close>


section \<open>The names of the items of an activation list\<close>

text \<open>The items that a rule of the concept itself states have its name: the parent and the part
  of rng, the assumptions of crng and of pre, the latter with a premise of its own, and the item
  rules of mixed, the first of which is the fact ta.  Those that the rule of another concept
  gives have none.  A goal finds those with a name in the table under the same name, and the
  fact concept (rng.add ?S), which is no item, under rng.add.concept.\<close>

concept 'a rng = "'a mon" + add: "'a cgrp" where carrier = carrier
concept 'a crng = "'a rng" + assumes crng_cm: "cmon (rng.mon \<S>)"
concept 'a pre = "'a grp" + assumes pre_cm: "fin \<S> \<Longrightarrow> cmon (grp.mon \<S>)"
concept 'a mixed = a :: "'a grp" + b :: "'a grp" + c :: "'a grp"
  + assumes ta: "cgrp a" and bc: "cgrp b \<and> cgrp c"

lemma rng_mon: "rng S \<Longrightarrow> mon (rng.mon S)" sorry
lemma rng_add: "rng S \<Longrightarrow> cgrp (rng.add S)" sorry
lemma rng_add_cm: "rng S \<Longrightarrow> cmon (grp.mon (rng.add S))" sorry
lemma crng_mon: "crng S \<Longrightarrow> cmon (rng.mon S)" sorry
lemma crng_add: "crng S \<Longrightarrow> cgrp (rng.add S)" sorry
lemma pre_mon: "pre S \<Longrightarrow> fin S \<Longrightarrow> cmon (grp.mon S)" sorry
lemma mixed_a: "mixed S \<Longrightarrow> cgrp (mixed.a S)" sorry
lemma mixed_b: "mixed S \<Longrightarrow> cgrp (mixed.b S)" sorry
lemma mixed_c: "mixed S \<Longrightarrow> cgrp (mixed.c S)" sorry
lemma mixed_a_cm: "mixed S \<Longrightarrow> cmon (grp.mon (mixed.a S))" sorry

ML \<open>
  val _ = RO.note "== the names of items";
  local
    open RO;
    val thy = \<^theory>;
    val ctxt = with_rules thy [];
    val asked = Concept_Search.forward_rules ctxt o read ctxt;
    (*among the rules of the fact, the one that states the lemma*)
    fun item source a = stating ctxt (asked source) a;
    fun check_item source a expected =
      check_is ("fact " ^ Input.string_of source ^ ", the item " ^ a) (item source a) expected;
    (*the rules of the fact are the items of the list, in its order*)
    fun check_list source c =
      check_is ("fact " ^ Input.string_of source ^ ", its rules")
        (if
          eq_list (op aconv o apply2 R.rule_prop)
            (map #thm (asked source), map #rule (R.activation_list thy (Sign.intern_const thy c)))
         then "the list" else "another list") "the list";
  in
    val _ = check_list \<open>rng K\<close> "rng";
    val _ = check_item \<open>rng K\<close> "rng_mon" "rng.mon";
    val _ = check_item \<open>rng K\<close> "rng_add" "rng.add";
    val _ = check_item \<open>rng K\<close> "rng_add_cm" "no name";
    val _ = check_item \<open>crng K\<close> "crng_mon" "crng.crng_cm";
    val _ = check_item \<open>crng K\<close> "crng_add" "no name";
    val _ = check_item \<open>pre K\<close> "pre_mon" "pre.pre_cm";
    val _ = check_list \<open>mixed K\<close> "mixed";
    val _ = check_item \<open>mixed K\<close> "mixed_a" "mixed.ta";
    val _ =
      check_is "fact mixed K, the items mixed_b and mixed_c"
        (commas (sort_strings (map (item \<open>mixed K\<close>) ["mixed_b", "mixed_c"])))
        "mixed.item_rules(1), mixed.item_rules(2)";
    val _ = check_item \<open>mixed K\<close> "mixed_a_cm" "no name";
    val _ = check_rule ctxt \<open>cgrp (rng.add K)\<close> (SOME \<open>rng K\<close>) "rng_add" "rng.add";
    val _ =
      check_rule ctxt \<open>cmon (rng.mon K)\<close> (SOME \<open>crng K\<close>) "crng_mon" "crng.crng_cm";
    val _ = check_rule ctxt \<open>cmon (grp.mon K)\<close> (SOME \<open>pre K\<close>) "pre_mon" "pre.pre_cm";
    val _ = check_rule ctxt \<open>cgrp (mixed.a K)\<close> (SOME \<open>mixed K\<close>) "mixed_a" "mixed.ta";
    val _ =
      check_rule ctxt \<open>cgrp (mixed.b K)\<close> (SOME \<open>mixed K\<close>) "mixed_b"
        "mixed.item_rules(1)";
    val _ =
      check_rule ctxt \<open>cgrp (mixed.c K)\<close> (SOME \<open>mixed K\<close>) "mixed_c"
        "mixed.item_rules(2)";
    val _ = check_rule ctxt \<open>concept (rng.add K)\<close> NONE "rng.add.concept" "rng.add.concept";
  end
\<close>


section \<open>Rules about an arbitrary structure with no premise on it\<close>

text \<open>The premises of add_crng are on parts of S: a fact about the part that premise 1 is on
  fetches it, and one about S itself, but crng S, which it concludes.  pw_crng is fetched by its
  first premise, a relation.\<close>

consts pw :: "'a rng \<Rightarrow> bool"

lemma add_crng: "cgrp (rng.add S) \<Longrightarrow> cmon (rng.mon S) \<Longrightarrow> crng S" sorry
lemma pw_crng: "pw S \<Longrightarrow> cgrp (rng.add S) \<Longrightarrow> crng S" sorry

ML \<open>
  val _ = RO.note "== no premise on the structure";
  local
    open RO;
    val ctxt = with_rules \<^theory> [intro "add_crng"];
    val pw = with_rules \<^theory> [intro "pw_crng"];
    (*whether the rule of this name is among those of the fact*)
    fun among ctxt source name =
      if exists (fn r => rule ctxt r = name)
          (Concept_Search.forward_rules ctxt (read ctxt source))
      then "there" else "not there";
    fun check_among ctxt source name expected =
      check_is ("fact " ^ Input.string_of source ^ ", the rule " ^ name) (among ctxt source name)
        expected;
  in
    val _ = check_among ctxt \<open>cgrp (rng.add K)\<close> "add_crng" "there";
    val _ = check_among ctxt \<open>cgrp H\<close> "add_crng" "not there";
    val _ = check_among ctxt \<open>cgrp ?K\<close> "add_crng" "there";
    val _ = check_among ctxt \<open>rng K\<close> "add_crng" "there";
    val _ = check_among ctxt \<open>crng K\<close> "add_crng" "not there";
    val _ = forward "a relation" pw \<open>pw K\<close> "pw_crng";
    val _ = backward "both" (with_rules \<^theory> [intro "add_crng", intro "pw_crng"])
      \<open>crng K\<close> (commas (sort (Thm.thm_ord o apply2 (Global_Theory.get_thm \<^theory>))
        ["add_crng", "pw_crng"]));
  end
\<close>


section \<open>Value arguments\<close>

text \<open>The second argument of vt is a set, at a value position (CONCEPT_SKELETON_MATCHING_PLAN.md
  section 0).  A goal written with pset A, as a user's simp would write Pow A, meets vt_pow at
  its structure position only, and the search reads vt_pow there through value arguments (2.3):
  the equation pset A = Pow ?A has a variable on each side.  It does not read vt_empty:
  pset A = {} has a variable on the goal's side only and goes to no closing, and the two sides
  have different numeral writings (11.4); with {} \<union> {}, which the simplified writing of the
  goal's side makes {}, it reads vt_empty.  These come after the literal entries of the key and
  the rules about an arbitrary structure; nothing is proved for the list (plan 8 item 7).  A
  goal without a value argument, and a pattern with a variable there, which meets the entries
  literally, list what they listed before.  vn_2 is read on Suc (Suc 0) through the numeral
  writing.  vn_1 has a simplified shape on Suc 0, a rule without a name: a goal in either
  writing reads the one that matches it literally, and not the other.  vh_3 is read on c where
  c = 3 is a rule of the simpset in a block, through the simplified writing of the goal's
  side.\<close>

consts
  vt :: "'a grp \<Rightarrow> 'a set set \<Rightarrow> 'a grp"
  pset :: "'a set \<Rightarrow> 'a set set"

lemma vt_pow: "grp G \<Longrightarrow> cgrp (vt G (Pow A))" sorry
lemma vt_empty: "grp G \<Longrightarrow> cgrp (vt G {})" sorry
lemma vt_agrp_pow: "fin G \<Longrightarrow> agrp (vt G (Pow A))" sorry
lemma vt_agrp_lit: "fin G \<Longrightarrow> agrp (vt G (pset A))" sorry

consts
  vn :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
  vh :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"

lemma vn_2: "grp G \<Longrightarrow> cgrp (vn G 2)" sorry
lemma vn_1: "grp G \<Longrightarrow> cgrp (vn G 1)" sorry
lemma vh_3: "grp G \<Longrightarrow> cgrp (vh G 3)" sorry

ML \<open>
  val _ = RO.note "== value arguments";
  local
    open RO;
    val thy = \<^theory>;
    fun ordered names = commas (sort (Thm.thm_ord o apply2 (Global_Theory.get_thm thy)) names);
    val values = with_rules thy [intro "vt_pow", intro "vt_empty"];
    val ordering =
      with_rules thy [intro "vt_agrp_pow", intro "cgrp_fin", intro "vt_agrp_lit"];
  in
    val _ = backward "a value argument that the user's simp has written"
      (with_rules thy [intro "vt_pow"]) \<open>cgrp (vt H (pset A))\<close> "vt_pow";
    val _ = backward "not an unequal value without a variable" values
      \<open>cgrp (vt H (pset A))\<close> "vt_pow";
    val _ = backward "a value that simp writes otherwise, in its simplified writing" values
      \<open>cgrp (vt H ({} \<union> {}))\<close> "vt_empty";
    val _ = backward "the order of the search: literally, about any structure, through values"
      ordering \<open>agrp (vt H (pset A))\<close> "vt_agrp_lit, cgrp_fin, vt_agrp_pow";
    val _ = backward "a variable at the value position, literally" values \<open>cgrp (vt H ?X)\<close>
      (ordered ["vt_pow", "vt_empty"]);
    val _ = backward "no value argument" (with_rules thy [intro "quot_center", intro "vt_pow"])
      \<open>cgrp (quot H N)\<close> "no rule";
    val _ = backward "two written with Suc over 0" (with_rules thy [intro "vn_2"])
      \<open>cgrp (vn H (Suc (Suc 0)))\<close> "vn_2";
    val _ = backward "a goal in the writing of the shape" (with_rules thy [intro "vn_1"])
      \<open>cgrp (vn H (Suc 0))\<close> "a rule without a name that states no lemma";
    val _ = backward "a goal in the writing of the source" (with_rules thy [intro "vn_1"])
      \<open>cgrp (vn H 1)\<close> "vn_1";
    val _ = backward "a rule of the simpset in a block, c = 3"
      (in_block thy
        "declare vh_3 [concept_intro]\n\
        \context fixes c :: nat assumes c3 [simp]: \"c = 3\" begin\n")
      \<open>cgrp (vh H c)\<close> "vh_3";
  end
\<close>


section \<open>An item rule in whose place strengthening puts its companion\<close>

text \<open>The item of hm has a further premise and concludes mon (grp.mon (gn (hs.k \<S>))), gn an
  instance declared as grp: strengthening puts the companion grp (gn (hs.k \<S>)) in the place of
  its item rule, as that gives the item back along parent edges.  The item has its name in the
  list, and no entry.  The list keeps the companion as an item too, under the same premises and
  without a mark, so that it is an item rule of its own, hs.item_rules, listed before hm: the
  entry that strengthening puts in the place of hm is the same entry, which a goal finds under
  that name.\<close>

concept_instance gn: "int grp"
  where carrier = "{..n}" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
    inv = "uminus" (transparent)
  for n :: int
  sorry

concept 'a hs = c :: 'a + k :: int + P :: bool + assumes hm: "P \<Longrightarrow> mon (grp.mon (gn k))"

lemma hs_hm: "hs S \<Longrightarrow> hs.P S \<Longrightarrow> mon (grp.mon (gn (hs.k S)))" sorry
lemma hs_gn: "hs S \<Longrightarrow> hs.P S \<Longrightarrow> grp (gn (hs.k S))" sorry

ML \<open>
  val _ = RO.note "== an item rule in whose place strengthening puts its companion";
  local
    open RO;
    val ctxt = with_rules \<^theory> [];
  in
    (*hm is an item rule, as its companion is, in the order of the list: its own entry is gone*)
    val _ =
      check_is "the item rules of hs"
        (commas (R.item_rules_of \<^theory> \<^const_name>\<open>hs\<close> |> map (fn th =>
          the_default "another rule" (["hs_gn", "hs_hm"] |> find_first (fn a =>
            R.rule_prop (Global_Theory.get_thm \<^theory> a) aconv R.rule_prop th)))))
        "hs_gn, hs_hm";
    val _ =
      check_rule ctxt \<open>mon (grp.mon (gn (hs.k K)))\<close> (SOME \<open>hs K\<close>) "hs_hm"
        "goal: not there; fact: hs.hm";
    val _ = check_rule ctxt \<open>grp (gn (hs.k K))\<close> (SOME \<open>hs K\<close>) "hs_gn" "hs.item_rules";
  end
\<close>


section \<open>An assumption under a view whose attribute makes another theorem of its fact\<close>

text \<open>The fact tgrp.cm states mon (grp.mon ?S), not what the rule of the assumption states: no
  fact of the declaration states that rule, and it has no name either way.\<close>

lemma cmon_mon: "cmon M \<Longrightarrow> mon M" sorry

concept 'a tgrp = "'a grp" + assumes cm [THEN cmon_mon]: "cmon (grp.mon \<S>)"

lemma tgrp_cm: "tgrp S \<Longrightarrow> cmon (grp.mon S)" sorry

ML \<open>
  val _ = RO.note "== an assumption under a view whose attribute changes its fact";
  local
    open RO;
    val ctxt = with_rules \<^theory> [];
  in
    val _ = check_rule ctxt \<open>cmon (grp.mon K)\<close> (SOME \<open>tgrp K\<close>) "tgrp_cm" "no name";
  end
\<close>

end
