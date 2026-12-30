theory Print_Test
  imports Concept.Concept
begin

text \<open>Printing: operations fold back into notation written without a structure, when reading
  that notation here at the operation's own type gives the operation (notation plan 6.4 "打印"
  step 2, 6.8 P1.1, P1.2, P1.4).  Every printed text is read back.  Every failed check fails the
  build.\<close>

ML \<open>
fun check name b = if b then () else error ("Print_Test: failed: " ^ name);

fun symbol concept name mx thy =
  let
    val {term, ...} =
      the (find_first (fn e: Concept_Notation.own => #key e = name)
        (Concept_Notation.own_entries thy concept));
  in
    Concept_Notation.declare_notation {concept = concept, name = name, term = term, mixfix = mx} thy
  end;

fun infixl_ s p = Infixl (Input.string s, p, Position.no_range);

fun print ctxt t = Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term ctxt) t);

(*t prints as s, and s reads back as t*)
fun prints ctxt s t =
  let val printed = print ctxt t in
    check ("prints " ^ quote s ^ ", got " ^ quote printed) (printed = s);
    (*read back with the types the variables have: what G1 asks for*)
    check ("reads back " ^ quote s) (Syntax.read_term (Variable.declare_term t ctxt) s aconv t)
  end;
\<close>

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"

setup \<open>
  symbol \<^const_name>\<open>monoid\<close> "mult" (infixl_ "*" 70)
  #> symbol \<^const_name>\<open>monoid\<close> "one" (Mixfix.mixfix "\<one>")
\<close>

context monoid
begin

ML \<open>
val ctxt = \<^context>;
val S = Free ("\<S>", \<^typ>\<open>'a monoid\<close>);
val x = Free ("x", \<^typ>\<open>'a\<close>);
val y = Free ("y", \<^typ>\<open>'a\<close>);
val mult = Const (\<^const_name>\<open>monoid.mult\<close>, \<^typ>\<open>'a monoid \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $ S;
val one = Const (\<^const_name>\<open>monoid.one\<close>, \<^typ>\<open>'a monoid \<Rightarrow> 'a\<close>) $ S;
val carrier = Const (\<^const_name>\<open>monoid.carrier\<close>, \<^typ>\<open>'a monoid \<Rightarrow> 'a set\<close>) $ S;

val _ = prints ctxt "x * y" (mult $ x $ y);
val show_all = Config.put Concept_View_Step.show_concepts true ctxt;
val _ = prints show_all "x *\<^bsub>\<S>\<^esub> y" (mult $ x $ y);
val _ = prints ctxt "x * \<one> * y" (mult $ (mult $ x $ one) $ y);
val _ = prints ctxt "x \<in> carrier" (HOLogic.mk_mem (x, carrier));
(*the original constant at a type that the block's operation does not have*)
val _ = check "times at nat"
  (print ctxt (Const (\<^const_name>\<open>times\<close>, \<^typ>\<open>nat \<Rightarrow> nat \<Rightarrow> nat\<close>) $ Free ("m", \<^typ>\<open>nat\<close>) $ Free ("n", \<^typ>\<open>nat\<close>))
    = "m * n");
(*fewer arguments: the section*)
(*symbols before names (6.4 "打印" step 2); read back with its type, as G1 asks*)
val _ = check "the section" (print ctxt mult = "(*)");
val _ = check "the section reads back"
  (Syntax.read_term ctxt "(*) :: 'a \<Rightarrow> 'a \<Rightarrow> 'a" aconv mult);
val _ = check "the section applied" (print ctxt (mult $ x) = "(*) x");
(*a bound variable of the name: the name is not printed bare*)
val _ = check "a bound variable named like a name"
  (print ctxt (HOLogic.all_const \<^typ>\<open>'a set\<close> $
      Abs ("carrier", \<^typ>\<open>'a set\<close>, HOLogic.mk_mem (x, carrier)))
    <> "\<forall>carrier. x \<in> carrier");
\<close>

end

ML \<open>
(*at the top of the theory no structure is in scope: the operation of a structure is not
  folded without one*)
val ctxt = \<^context>;
val M = Free ("M", \<^typ>\<open>'a monoid\<close>);
(*no structure in scope: the structure is written (6.4 "打印" step 3)*)
val mult_M = Const (\<^const_name>\<open>monoid.mult\<close>, \<^typ>\<open>'a monoid \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $ M $
  Free ("x", \<^typ>\<open>'a\<close>) $ Free ("y", \<^typ>\<open>'a\<close>);
val _ = prints ctxt "x *\<^bsub>M\<^esub> y" mult_M;
\<close>

text \<open>Several keys for one operation (6.4 "打印" step 2; 6.8 P2 "一张表之内的先后"): the key whose
  entry comes first in the table of the source: the concept's own entries by build position from
  the largest, then those from its major parent.  The parent's name sorts before the child's, so
  the order of the rows of the printing table does not give this.\<close>

concept 'a pa = pop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes pa_triv: "True"
concept 'a pz = "'a pa" + pinv :: "'a \<Rightarrow> 'a" + assumes pz_triv: "True"

context pa
begin

notation pop (infixl \<open>\<odot>\<close> 70)
notation pop (infixl \<open>\<circledcirc>\<close> 70)

ML \<open>
val ctxt = \<^context>;
val pop = Const (\<^const_name>\<open>pa.pop\<close>, \<^typ>\<open>'a pa \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $ Free ("\<S>", \<^typ>\<open>'a pa\<close>);
(*two notations of the concept's own on one operation: the later one*)
val _ = prints ctxt "x \<circledcirc> y" (pop $ Free ("x", \<^typ>\<open>'a\<close>) $ Free ("y", \<^typ>\<open>'a\<close>));
\<close>

end

context pz
begin

notation pop (infixl \<open>\<cdot>\<close> 70)

ML \<open>
val ctxt = \<^context>;
val pop =
  Const (\<^const_name>\<open>pa.pop\<close>, \<^typ>\<open>'a pa \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $
    (Const (\<^const_name>\<open>pz.pa\<close>, \<^typ>\<open>'a pz \<Rightarrow> 'a pa\<close>) $ Free ("\<S>", \<^typ>\<open>'a pz\<close>));
(*the concept's own entry before those from its major parent*)
val t = pop $ Free ("x", \<^typ>\<open>'a\<close>) $ Free ("y", \<^typ>\<open>'a\<close>);
val _ = prints ctxt "x \<cdot> y" t;
val show_all = Config.put Concept_View_Step.show_concepts true ctxt;
val shown = print show_all t;
val _ = check ("shows the major-parent view: " ^ quote shown) (String.isSubstring "pa \<S>" shown);
val _ = check ("reads back with the major-parent view: " ^ quote shown)
  (Syntax.read_term (Variable.declare_term t show_all) shown aconv t);
\<close>

notation pinv (\<open>_\<dagger>\<close> [1000] 999)

ML \<open>
val ctxt = \<^context>;
val pinv = Const (\<^const_name>\<open>pz.pinv\<close>, \<^typ>\<open>'a pz \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $ Free ("\<S>", \<^typ>\<open>'a pz\<close>);
(*a template that is no infix, its operand taken by the printer's eta-contraction: a bound
  variable of _abs again (P1.3)*)
val _ =
  prints ctxt "map (\<lambda>x. x\<dagger>) xs"
    (Const (\<^const_name>\<open>map\<close>, \<^typ>\<open>('a \<Rightarrow> 'a) \<Rightarrow> 'a list \<Rightarrow> 'a list\<close>) $
      Abs ("x", \<^typ>\<open>'a\<close>, pinv $ Bound 0) $ Free ("xs", \<^typ>\<open>'a list\<close>));
\<close>

end

ML \<open>
(*the same with a structure named x: the bound variable is named apart from it*)
val ([_], ctxt) = Proof_Context.add_fixes [(\<^binding>\<open>x\<close>, SOME \<^typ>\<open>'a pz\<close>, NoSyn)] \<^context>;
val t =
  Const (\<^const_name>\<open>map\<close>, \<^typ>\<open>('a \<Rightarrow> 'a) \<Rightarrow> 'a list \<Rightarrow> 'a list\<close>) $
    Abs ("y", \<^typ>\<open>'a\<close>,
      Const (\<^const_name>\<open>pz.pinv\<close>, \<^typ>\<open>'a pz \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $ Free ("x", \<^typ>\<open>'a pz\<close>) $ Bound 0) $
    Free ("xs", \<^typ>\<open>'a list\<close>);
val printed = print ctxt t;
val _ = check ("a structure named x, its operand taken by eta-contraction: " ^ quote printed ^ " reads back")
  (Syntax.read_term (Variable.declare_term t ctxt) printed aconv t);
\<close>

text \<open>The list of notations (8.7, 12.7): by key, symbols first; a key's candidates in the order
  of reading, what the type has of its own last, and for a symbol again under \<open>k\<^sub>\<emptyset>\<close>; with
  \<open>!\<close> the names too.  The lines are kept in a file to be read.\<close>

ML \<open>
val list_file = \<^master_dir> + \<^path>\<open>notation_list.out\<close>;
val _ = File.write list_file "";
fun listed ctxt names =
  Protocol_Message.clean_output
    (Print_Mode.setmp [] (fn () => Concept_Notation.notations_text ctxt {names = names}) ());
fun keep_list label text = File.append list_file ("== " ^ label ^ "\n" ^ text ^ "\n\n");
(*at the top of the theory there is no structure*)
val _ = check "nothing to list" (listed \<^context> false = "No concept notations in this context");
val _ = check "nothing to list, names" (listed \<^context> true = "No concept notations in this context");
(*the line of *\<^sub>\<emptyset>, after the lines of *; \<one> has no original constant and no such line*)
val emptyset_line = "infixl \<open>*\<^sub>\<emptyset>\<close> 70    ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  times";
val monoid_list = cat_lines
  ["infixl \<open>*\<close> 70",
   "  'a \<Rightarrow> 'a \<Rightarrow> 'a     \<leadsto>  monoid.mult \<S>",
   "  ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  times",
   emptyset_line,
   "\<open>\<one>\<close>    'a  \<leadsto>  monoid.one \<S>"];
\<close>

context monoid
begin

ML \<open>
val ctxt = \<^context>;
val _ = keep_list "monoid" (listed ctxt false);
val _ = keep_list "monoid, names" (listed ctxt true);
val _ = check ("the list in monoid's block: " ^ listed ctxt false) (listed ctxt false = monoid_list);
(*with the names, after the symbols*)
val _ = check ("the list with the names: " ^ listed ctxt true)
  (listed ctxt true = cat_lines
    [monoid_list,
     "carrier    'a set  \<leadsto>  monoid.carrier \<S>",
     "mult    'a \<Rightarrow> 'a \<Rightarrow> 'a  \<leadsto>  monoid.mult \<S>",
     "one    'a  \<leadsto>  monoid.one \<S>"]);
\<close>

end

context pz
begin

ML \<open>
val _ = keep_list "pz" (listed \<^context> false);
(*the symbols by their delimiters; those of the major parent through its view, which is hidden*)
val _ = check ("the list in pz's block: " ^ listed \<^context> false)
  (listed \<^context> false = cat_lines
    ["infixl \<open>\<cdot>\<close> 70    'a \<Rightarrow> 'a \<Rightarrow> 'a  \<leadsto>  pa.pop \<S>",
     "infixl \<open>\<circledcirc>\<close> 70    'a \<Rightarrow> 'a \<Rightarrow> 'a  \<leadsto>  pa.pop \<S>",
     "\<open>_\<dagger>\<close> [1000] 999    'a \<Rightarrow> 'a  \<leadsto>  pz.pinv \<S>",
     "infixl \<open>\<odot>\<close> 70    'a \<Rightarrow> 'a \<Rightarrow> 'a  \<leadsto>  pa.pop \<S>"]);
(*the exports for print_concept, the search and TAT: a key as it is written; a key's annotation
  with an index after its first delimiter, in either quotes*)
val listed_keys = Concept_Notation.notations \<^context> {names = false};
fun texts on = map (fn (key, _) => Concept_Notation.key_text \<^theory> key on) listed_keys;
val _ = check ("symbols on a structure: " ^ commas (texts (SOME "\<S>")))
  (texts (SOME "\<S>") =
    ["\<cdot>\<^bsub>\<S>\<^esub>", "\<circledcirc>\<^bsub>\<S>\<^esub>", "\<dagger>\<^bsub>\<S>\<^esub>", "\<odot>\<^bsub>\<S>\<^esub>"]);
val _ = check ("symbols without a structure: " ^ commas (texts NONE))
  (texts NONE = ["\<cdot>", "\<circledcirc>", "\<dagger>", "\<odot>"]);
val _ = check "a name on a structure, and without one"
  (Concept_Notation.key_text \<^theory> "pinv" (SOME "pz G") = "pinv\<^bsub>pz G\<^esub>" andalso
    Concept_Notation.key_text \<^theory> "pinv" NONE = "pinv");
fun annotations index quote_with =
  map (fn (key, _) => Concept_Notation.key_annotation \<^theory> key index quote_with) listed_keys;
val _ = check ("annotations with an index: " ^ commas (annotations (SOME "\<S>") quote))
  (annotations (SOME "\<S>") quote =
    ["infixl \"\<cdot>\<^bsub>\<S>\<^esub>\" 70", "infixl \"\<circledcirc>\<^bsub>\<S>\<^esub>\" 70",
     "\"_\<dagger>\<^bsub>\<S>\<^esub>\" [1000] 999", "infixl \"\<odot>\<^bsub>\<S>\<^esub>\" 70"]);
val _ = check ("annotations without an index: " ^ commas (annotations NONE cartouche))
  (annotations NONE cartouche =
    ["infixl \<open>\<cdot>\<close> 70", "infixl \<open>\<circledcirc>\<close> 70", "\<open>_\<dagger>\<close> [1000] 999",
     "infixl \<open>\<odot>\<close> 70"]);
\<close>

end

context monoid
begin

ML \<open>
val _ = check "a constant's annotation with an index"
  (map (fn (key, _) => Concept_Notation.key_annotation \<^theory> key (SOME "\<S>") quote)
      (Concept_Notation.notations \<^context> {names = false}) =
    ["infixl \"*\<^bsub>\<S>\<^esub>\" 70", "\"\<one>\<^bsub>\<S>\<^esub>\""]);
\<close>

end

print_concept_notations
print_concept_notations! monoid

ML \<open>
(*with a name: what context monoid begin lists*)
val _ = check "with the name of a concept"
  (listed (Target_Context.context_begin_named_cmd [] ("monoid", Position.none) \<^theory>) false = monoid_list);
\<close>

text \<open>The same list printed by itself in interactive mode, once for each command after which the
  context has new implicit structures (8.7); a batch build prints none.\<close>

ML_file "../thread_messages.ML"

ML \<open>
(*what the commands of a text print*)
fun outputs interactive thy text =
  Thread_Messages.writelns (fn () =>
    Interactive.setmp interactive (fn () =>
      Print_Mode.setmp [] (fn () =>
        fold Toplevel.command_exception
          (Outer_Syntax.parse_text thy (K {skip_theory = false, theory = thy}) Position.start text)
          (Toplevel.make_state (SOME (Context.Theory thy)))) ()) ()) |> #2;
val lists = filter (String.isSubstring " \<leadsto> ");
fun list_of K = cat_lines
  ["infixl \<open>*\<close> 70",
   "  'a \<Rightarrow> 'a \<Rightarrow> 'a     \<leadsto>  monoid.mult " ^ K,
   "  ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  times",
   emptyset_line,
   "\<open>\<one>\<close>    'a  \<leadsto>  monoid.one " ^ K];
(*a structure of type nat monoid before one of type 'a monoid*)
fun two_lists (H, K) = cat_lines
  ["infixl \<open>*\<close> 70",
   "  nat \<Rightarrow> nat \<Rightarrow> nat  \<leadsto>  monoid.mult " ^ H,
   "  'a \<Rightarrow> 'a \<Rightarrow> 'a     \<leadsto>  monoid.mult " ^ K,
   "  ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  times",
   emptyset_line,
   "\<open>\<one>\<close>",
   "  nat  \<leadsto>  monoid.one " ^ H,
   "  'a   \<leadsto>  monoid.one " ^ K];
val thy = \<^theory>;
fun prints_lists name text expected =
  let val got = lists (outputs true thy text) in
    keep_list ("printed: " ^ name) (cat_lines got);
    check ("printed: " ^ name ^ ":\n" ^ cat_lines got) (got = expected);
    check ("printed in a batch build: " ^ name)
      (null (filter_out (String.isPrefix "x * y") (lists (outputs false thy text))))
  end;
val G = "G :: \"'a monoid\"";
val bracket = "(structure \"G\" :: \"'a monoid\")";
val once = [list_of "G"];
fun in_proof text = "lemma fixes " ^ G ^ " assumes G: \"monoid G\" shows True proof - { " ^ text ^ " } show True .. qed";

val _ = prints_lists "context with a marked variable" ("context fixes " ^ G ^ " (structure) begin end") once;
val _ = prints_lists "context with a structure clause"
  ("context fixes " ^ G ^ " structure \"G\" :: \"'a monoid\" begin end") once;
val _ = prints_lists "lemma with a marked variable" ("lemma fixes " ^ G ^ " (structure) shows True ..") once;
val _ = prints_lists "lemma with a mark in its text"
  ("lemma \"monoid (G :: 'a monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\" ..") once;
val _ = prints_lists "lemma with a mark after a condition"
  ("lemma True if \"monoid G\" (structure) for " ^ G ^ " ..") once;
val _ = prints_lists "lemma with a pattern" ("lemma \"monoid (G :: 'a monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) * y = x * y\" (is \"_ \<Longrightarrow> ?P\") by (rule refl)") once;
val _ = prints_lists "fix" (in_proof ("fix H :: \"'a monoid\" (structure)")) [list_of "H"];
val _ = prints_lists "assume" (in_proof "assume \"monoid G\" (structure)") once;
val _ = prints_lists "define" (in_proof "define H :: \"'a monoid\" (structure) where \"H = G\"") [list_of "H"];
val _ = prints_lists "have" (in_proof "have True if \"monoid G\" (structure) ..") once;
val _ = prints_lists "have, a pattern" (in_proof "have \"monoid G \<lbrakk>structure\<rbrakk>\" (is ?P) by (rule G)") once;
val _ = prints_lists "show"
  ("lemma fixes " ^ G ^ " shows \"monoid G \<Longrightarrow> True\" proof - " ^
    "show \"monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\" by (rule TrueI) qed") once;
val _ = prints_lists "use_concept" (in_proof "use_concept \"monoid G \<lbrakk>structure\<rbrakk>\" by (rule G)") once;
(*obtain: where its proof is done*)
val obtain = "obtain H :: \"'a monoid\" (structure) where \"H = G\"";
val _ = prints_lists "obtain with its proof"
  ("lemma fixes " ^ G ^ " shows True proof - " ^ obtain ^ " by blast show True .. qed") [list_of "H"];
val _ = prints_lists "obtain alone" ("lemma fixes " ^ G ^ " shows True proof - " ^ obtain) [];

val _ = prints_lists "a bracket" ("term " ^ bracket ^ " \"(x::'a) * y = \<one>\"") once;
val _ = prints_lists "the bracket of a definition"
  ("definition " ^ bracket ^ " \"sq G (x::'a) = x * x\"") once;
val _ = prints_lists "the bracket of a command that opens a proof"
  ("function sqf :: \"'a monoid \<Rightarrow> 'a \<Rightarrow> 'a\" where " ^ bracket ^
    " \"sqf G x = x * x\" by pat_completeness auto") once;
val _ = prints_lists "a bracket with a structure that is no variable"
  ("consts pick :: \"nat \<Rightarrow> 'a monoid\" " ^
    "term (structure \"pick (if b then 0 else 1)\" :: \"'a monoid\") \"(x::'a) * y\"")
  [cat_lines
    ["infixl \<open>*\<close> 70",
     "  ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  monoid.mult (pick (if b then 0 else 1))",
     "  ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  times",
     emptyset_line,
     "\<open>\<one>\<close>    ?'a  \<leadsto>  monoid.one (pick (if b then 0 else 1))"]];
val _ = check "a bracket with a structure that types have not decided"
  (case lists (outputs true thy
      ("consts npick :: \"nat \<Rightarrow> 'a monoid\" context monoid begin " ^
        "term (structure \"npick (a * b)\" :: \"'b monoid\") \"x = x\" end")) of
    [_, got] => String.isSubstring "monoid.mult _\n" got andalso
      not (String.isSubstring "placeholder" got)
  | _ => false);
(*this command prints the list itself, also in a batch build; not twice in interactive mode*)
val _ = [true, false] |> List.app (fn interactive =>
  check "the command that prints the list, with a bracket"
    (outputs interactive thy ("print_concept_notations " ^ bracket) = once));

(*a block: after the lines of the target*)
fun block name text =
  let
    val shown = outputs true thy text;
    val expected = outputs false thy text;
  in
    keep_list ("shown: " ^ name) (cat_lines shown);
    check ("shown: " ^ name ^ ":\n" ^ cat_lines shown)
      (shown = map_index (fn (i, s) =>
        if i = length expected - 1 then cat_lines [s, list_of "\<S>"] else s) expected)
  end;
val _ = block "a concept's block" "context monoid begin end";
val _ = block "a new concept, its block not opened"
  "concept 'a monoid_again = \"'a monoid\" + assumes again: True";
val _ =
  let
    val got = outputs true thy
      ("concept_instance pn: monoid where carrier = UNIV mult = \"(+)\" one = \"0 :: nat\" by - " ^
        "context pn begin end") |> lists;
    val expected = cat_lines
      ["",
       "infixl \<open>*\<close> 70",
       "  nat \<Rightarrow> nat \<Rightarrow> nat  \<leadsto>  monoid.mult pn",
       "  ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  times",
       emptyset_line,
       "\<open>\<one>\<close>    nat  \<leadsto>  monoid.one pn"];
  in
    keep_list "shown: an instance's block" (cat_lines got);
    check ("shown: an instance's block:\n" ^ cat_lines got)
      (length got = 1 andalso String.isSuffix expected (hd got))
  end;
(*the symbols of an instance, where a structure is that instance, in its block or outside; not
  those of another instance*)
val _ =
  let
    fun instance (c, symbol) =
      "concept_instance " ^ c ^ ": monoid where carrier = UNIV mult = \"(+)\" one = \"0 :: nat\" by - " ^
      "context " ^ c ^ " begin definition op_" ^ c ^ " :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" (infixl \<open>" ^ symbol ^ "\<close> 65) " ^
      "where \"op_" ^ c ^ " x y = x\" end ";
    val two = instance ("pq", "\<oplus>") ^ instance ("pr", "\<ominus>");
    fun last_list s = List.last (lists (outputs true thy (two ^ s)));
    fun only (has, has_not) got = String.isSubstring has got andalso not (String.isSubstring has_not got);
    val pq = (" 65    nat \<Rightarrow> nat \<Rightarrow> nat  \<leadsto>  pq.op_pq", "op_pr");
  in
    check "the symbols of an instance in its block" (only pq (last_list "context pq begin end"));
    check "the symbols of an instance under a mark"
      (only pq (last_list "context structure \"pq\" :: \"nat monoid\" begin end"))
  end;
(*the views of major parents are hidden, also where the command declares the variable later*)
val _ =
  (case map (lists o outputs true thy)
      ["lemma fixes Z :: \"'a pz\" (structure) shows True ..",
       "lemma \"pz (Z :: 'a pz) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\" .."] of
    [[a], [b]] =>
      check ("a refinement, its variable declared later:\n" ^ b)
        (a = b andalso String.isSubstring "pa.pop Z\n" b)
  | _ => check "a refinement, its variable declared later" false);
val _ = check "print_context in a block"
  (case outputs true thy "context monoid begin print_context end" of
    [opened, shown] => opened = shown
  | _ => false);
val _ = prints_lists "a context with a mark in a block"
  "context monoid begin context fixes H :: \"nat monoid\" (structure) begin end end"
  [the_single (lists (outputs true thy "context monoid begin end")),
   two_lists ("H", "\<S>")];

(*an instance: once, however often its conditions are read; K without a type, so that each value is
  also read alone; then conditions that do not read alone*)
fun instance name K one conditions =
  "concept_instance " ^ name ^ ": monoid where carrier = UNIV mult = \"(+)\" one = \"" ^ one ^ "\" " ^ conditions ^ " for " ^ K;
val _ = prints_lists "an instance with a marked condition"
  (instance "pi1" "K :: \"'a monoid\"" "0 :: nat" "if k: \"monoid K\" (structure)") [list_of "K"];
val _ = prints_lists "an instance with a marked parameter"
  (instance "pi2" "K :: \"'a monoid\" (structure)" "0 :: nat" "") [list_of "K"];
val _ = prints_lists "an instance, the parameter without a type"
  (instance "pi3" "K" "0 :: nat" "if k: \"monoid K\" (structure)") [list_of "K"];
val _ = prints_lists "an instance, its condition not read alone"
  (instance "pi4" "K :: \"'a monoid\" and x" "x :: nat"
    "if k: \"monoid K \<lbrakk>structure\<rbrakk> \<and> x * x = x\"") [list_of "K"];
(*a bracket and marks of the command's own: the bracket's list, then the whole, the bracket first*)
val _ = prints_lists "an instance with a bracket and a marked condition"
  ("concept_instance pi6: monoid where " ^ bracket ^ " carrier = UNIV mult = \"(+)\" one = \"0 :: nat\" " ^
    "if k: \"monoid K\" (structure) for " ^ G ^ " and K :: \"nat monoid\"")
  [list_of "G",
   cat_lines
    ["infixl \<open>*\<close> 70",
     "  'a \<Rightarrow> 'a \<Rightarrow> 'a     \<leadsto>  monoid.mult G",
     "  nat \<Rightarrow> nat \<Rightarrow> nat  \<leadsto>  monoid.mult K",
     "  ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  times",
     emptyset_line,
     "\<open>\<one>\<close>",
     "  'a   \<leadsto>  monoid.one G",
     "  nat  \<leadsto>  monoid.one K"]];
(*the same, both structures at one type: the whole list names what the command reads, the bracket's*)
val _ = prints_lists "an instance with a bracket and a marked condition, one type"
  ("concept_instance pi7: monoid where (structure \"G\" :: \"nat monoid\") carrier = UNIV mult = \"(+)\" " ^
    "one = \"0 :: nat\" if k: \"monoid K\" (structure) for G K :: \"nat monoid\"")
  (replicate 2 (cat_lines
    ["infixl \<open>*\<close> 70",
     "  nat \<Rightarrow> nat \<Rightarrow> nat  \<leadsto>  monoid.mult G",
     "  ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  times",
     emptyset_line,
     "\<open>\<one>\<close>    nat  \<leadsto>  monoid.one G"]));
val _ = prints_lists "a mark in a value of an instance"
  ("concept_instance pi5: monoid where carrier = \"{x. monoid (K :: nat monoid) \<lbrakk>structure\<rbrakk> \<and> x * x = x}\" " ^
    "mult = \"(+)\" one = \"0 :: nat\" for K") [];

(*marks that end with the check that reads them, and commands without new marks*)
val _ = prints_lists "term with a mark in its text"
  "term \"monoid (G :: 'a monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) * y = z\"" [];
val _ = prints_lists "a mark of one clause"
  "inductive Rt :: \"'a \<Rightarrow> bool\" where \"monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> Rt ((x::'a) * y)\"" [];
val _ = prints_lists "a mark after a premise of if"
  "inductive Ri :: \"'a monoid \<Rightarrow> 'a \<Rightarrow> bool\" for G where \"Ri G (x * y)\" if \"monoid G\" (structure)" [];
val _ = prints_lists "an annotation"
  "term \"((x::'a) * y) \<lbrakk>structure: monoid G\<rbrakk>\"" [];
val _ = prints_lists "a mark under a binder"
  "lemma \"\<forall>G :: 'a monoid. monoid G \<lbrakk>structure\<rbrakk> \<longrightarrow> (x::'a) * y = x * y\" by blast" [];
val _ = prints_lists "commands of a proof without marks"
  ("lemma fixes " ^ G ^ " shows \"True \<and> True\" proof show True .. next { have True .. } show True .. qed") [];
val _ = prints_lists "a concept without symbols"
  "concept 'a bare = bop :: \"'a \<Rightarrow> 'a\" lemma fixes B :: \"'a bare\" (structure) shows True .." [];

(*the hook of Pure: a context that has its marks, and no call where none is added*)
local
  val ctxt = #2 (Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a monoid\<close>, NoSyn)] \<^context>);
  val mark = Proof_Context.read_structure_mark ctxt ("G", SOME "'a monoid");
  fun calls f =
    let
      val seen = Unsynchronized.ref [];
      fun observe c () =
        let val {block, ...} = Proof_Context.marks_of c
        in seen := (length block, length (Proof_Context.bracket_of c)) :: ! seen end;
      val _ = f (Context.proof_map (Proof_Context.New_Marks.add ~1 observe) ctxt);
    in rev (! seen) end;
in
  val _ = check "marks added" (calls (Proof_Context.add_marks [mark]) = [(1, 0)]);
  val _ = check "no marks added" (null (calls (Proof_Context.add_marks [])));
  val _ = check "marks only stored" (null (calls (Proof_Context.store_marks [mark])));
  val _ = check "an empty bracket" (null (calls (Proof_Context.read_bracket [])));
  val _ = check "a bracket" (calls (Proof_Context.read_bracket [("G", SOME "'a monoid")]) = [(0, 1)]);
  val _ = check "marks moved"
    (calls (Proof_Context.add_marks [mark] #> Proof_Context.merge_marks) = [(1, 0)] andalso
     calls (Proof_Context.read_bracket [("G", SOME "'a monoid")] #> Proof_Context.merge_bracket) = [(0, 1)]);
  val _ = check "a context that is not visible"
    (null (lists (#2 (Thread_Messages.writelns (fn () =>
      Interactive.setmp true (Proof_Context.add_marks [mark]) (Context_Position.set_visible false ctxt))))));
end;
\<close>


section \<open>Original constants (design D 8.4)\<close>

text \<open>An operation that prints without a structure and reads back as what its type has of its
  own stays its original constant, which zone D's print translation of the constant prints in
  the notation; so a print translation of a library that looks for the constant still applies
  (HOL's \<open>\<forall>x\<le>y. P\<close>).  Where no form reads back, the constant prints by its name, and so
  where folding is off.  A constant that is the original constant of two keys becomes a trigger,
  as before.\<close>

consts
  apg :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  apn :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  tw :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

notation apg (infix \<open>\<lessapprox>\<close> 50) and apn (infix \<open>\<lessapprox>\<close> 50)
notation tw (infix \<open>\<lhd>\<close> 50) and tw (infix \<open>\<rhd>\<close> 50)

concept 'a ordp = ple :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<le>\<close> 50)
  + plt :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open><\<close> 50)
  + padd :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>+\<close> 65)
  + papx :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<lessapprox>\<close> 50)
  + plhd :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<lhd>\<close> 50)
  + prhd :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<rhd>\<close> 50)
  + assumes ordp_triv: "True"

consts mkp :: "(nat \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> nat ordp"
  mkn :: "nat \<Rightarrow> nat ordp"

ML \<open>
val ctxt = \<^context>;
fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));
val nat = \<^typ>\<open>nat\<close>;
val [m, n] = map (fn x => Free (x, nat)) ["m", "n"];
val P = Free ("P", nat --> HOLogic.boolT);
fun rel c T = Const (c, T --> T --> HOLogic.boolT);
val le = rel \<^const_name>\<open>less_eq\<close> nat;
val less = rel \<^const_name>\<open>less\<close> nat;
val plus = Const (\<^const_name>\<open>plus\<close>, nat --> nat --> nat);
(*\<forall>x\<le>n. P x and \<exists>x<n. P x as HOL reads them*)
val all_le =
  HOLogic.all_const nat $ Abs ("x", nat, HOLogic.mk_imp (le $ Bound 0 $ n, P $ Bound 0));
val ex_less =
  HOLogic.exists_const nat $ Abs ("x", nat, HOLogic.mk_conj (less $ Bound 0 $ n, P $ Bound 0));

(*outside a block: the type's own stays its constant, and HOL's bounded forms print*)
val _ = check "the type's own stays its constant"
  (eq_list (op aconv) (Syntax.uncheck_terms ctxt [le $ m $ n], [le $ m $ n]));
val _ = prints ctxt "m \<le> n" (le $ m $ n);
val _ = prints ctxt "\<forall>x\<le>n. P x" all_le;
val _ = prints ctxt "\<exists>x<n. P x" ex_less;
(*the operation and its section as before*)
val _ = prints ctxt "m + n" (plus $ m $ n);
val _ = check "the section of the type's own" (print ctxt plus = "(+)");
val _ = check "the section of the type's own reads back"
  (Syntax.read_term ctxt "(+) :: nat \<Rightarrow> nat \<Rightarrow> nat" aconv plus);
val _ = prints ctxt "(+) m" (plus $ m);
(*the structure written prints as the rest of the term (8.4): there the type's own + is the one
  candidate, put in on the spot*)
fun ple_on K = Const (\<^const_name>\<open>ordp.ple\<close>, \<^typ>\<open>nat ordp \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool\<close>) $ K;
val mkn = Const (\<^const_name>\<open>mkn\<close>, \<^typ>\<open>nat \<Rightarrow> nat ordp\<close>);
val n_plus_1 = plus $ n $ \<^term>\<open>1::nat\<close>;
val _ = prints ctxt "m \<le>\<^bsub>mkn (n + 1)\<^esub> n" (ple_on (mkn $ n_plus_1) $ m $ n);
(*folding off: by its name*)
val _ = check "folding off: by its name"
  (print (Config.put Concept_Notation.folding false ctxt) (le $ m $ n) = "less_eq m n");

(*two original constants of \<lessapprox>: at nat the more specific apn reads back, so no form reads
  back as apg, which prints by its name (8.4 step 4); at bool only apg fits*)
val _ = prints ctxt "apg m n" (rel \<^const_name>\<open>apg\<close> nat $ m $ n);
val _ = prints ctxt "m \<lessapprox> n" (rel \<^const_name>\<open>apn\<close> nat $ m $ n);
val _ = prints ctxt "p \<lessapprox> q"
  (rel \<^const_name>\<open>apg\<close> HOLogic.boolT $ Free ("p", HOLogic.boolT) $ Free ("q", HOLogic.boolT));

(*the original constant of two keys: a trigger, printed in one of them*)
val tw_mn = rel \<^const_name>\<open>tw\<close> nat $ m $ n;
val _ = check "the original constant of two keys becomes a trigger"
  (Term.exists_Const (fn (c, _) => c = Concept_Notation.trigger_head)
    (singleton (Syntax.uncheck_terms ctxt) tw_mn));
val printed_tw = print ctxt tw_mn;
val _ = check ("the original constant of two keys prints in one of them: " ^ printed_tw)
  (member (op =) ["m \<lhd> n", "m \<rhd> n"] printed_tw);
val _ = prints ctxt printed_tw tw_mn;

(*text as parsed, whose constants have no type: no form was chosen, and an original constant
  prints by its name*)
fun parsed s = Type.strip_constraints (Syntax.parse_term ctxt s);
val printed_parsed = print ctxt (parsed "less_eq a b \<and> x \<le> y");
val _ = check ("parsed text: " ^ printed_parsed) (printed_parsed = "less_eq a b \<and> x \<le> y");
val unparsed =
  Protocol_Message.clean_output (Print_Mode.setmp []
    (Pretty.string_of o Syntax.unparse_term ctxt) (parsed "less_eq a b"));
val _ = check ("unparsed: " ^ unparsed) (unparsed = "less_eq a b");
\<close>

context ordp
begin

ML \<open>
val ctxt = \<^context>;
val a = \<^typ>\<open>'a\<close>;
val ple =
  Const (\<^const_name>\<open>ordp.ple\<close>, \<^typ>\<open>'a ordp \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool\<close>) $
    Free ("\<S>", \<^typ>\<open>'a ordp\<close>);
val y = Free ("y", a);
val Q = Free ("Q", a --> HOLogic.boolT);
(*the block takes \<le> and < at 'a: at nat they are the type's own, and the bounded forms print*)
val _ = prints ctxt "\<forall>x\<le>n. P x" all_le;
val _ = prints ctxt "\<exists>x<n. P x" ex_less;
(*one subterm, two printings (section 14 item 118): outside a subscript, the type's own + at nat;
  inside, reading has two candidates for + at stage -200, so \<emptyset> is written (8.4)*)
val _ = prints ctxt "n + 1" n_plus_1;
val _ = prints ctxt "m \<le>\<^bsub>mkn (n +\<^sub>\<emptyset> 1)\<^esub> n" (ple_on (mkn $ n_plus_1) $ m $ n);
(*the block's own \<le> folds as before; HOL's bounded form would read back as less_eq*)
val _ = prints ctxt "\<forall>x. x \<le> y \<longrightarrow> Q x"
  (HOLogic.all_const a $ Abs ("x", a, HOLogic.mk_imp (ple $ Bound 0 $ y, Q $ Bound 0)));
(*the type's own in a candidate line and in the list of notations: by its name*)
val no_fit = message (fn () => Syntax.read_term ctxt "(u::'b) \<le> v");
val _ = check ("a candidate line of the type's own: " ^ the_default "(none)" no_fit)
  (exists (fn l => String.isPrefix "  less_eq " l andalso String.isSuffix "(without a structure)" l)
    (split_lines (the_default "" no_fit)));
val _ = keep_list "ordp" (listed ctxt false);
(*each symbol with its k\<^sub>\<emptyset> lines: the two original constants of \<lessapprox> on two rows; tw, the
  original constant of two keys, under each*)
val _ = check ("the list in ordp's block: " ^ listed ctxt false)
  (listed ctxt false = cat_lines
    ["infixl \<open>+\<close> 65",
     "  'a \<Rightarrow> 'a \<Rightarrow> 'a     \<leadsto>  ordp.padd \<S>",
     "  ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  plus",
     "infixl \<open>+\<^sub>\<emptyset>\<close> 65    ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  plus",
     "infix \<open><\<close> 50",
     "  'a \<Rightarrow> 'a \<Rightarrow> bool    \<leadsto>  ordp.plt \<S>",
     "  ?'a \<Rightarrow> ?'a \<Rightarrow> bool  \<leadsto>  less",
     "infix \<open><\<^sub>\<emptyset>\<close> 50    ?'a \<Rightarrow> ?'a \<Rightarrow> bool  \<leadsto>  less",
     "infix \<open>\<le>\<close> 50",
     "  'a \<Rightarrow> 'a \<Rightarrow> bool    \<leadsto>  ordp.ple \<S>",
     "  ?'a \<Rightarrow> ?'a \<Rightarrow> bool  \<leadsto>  less_eq",
     "infix \<open>\<le>\<^sub>\<emptyset>\<close> 50    ?'a \<Rightarrow> ?'a \<Rightarrow> bool  \<leadsto>  less_eq",
     "infix \<open>\<lessapprox>\<close> 50",
     "  'a \<Rightarrow> 'a \<Rightarrow> bool    \<leadsto>  ordp.papx \<S>",
     "  ?'a \<Rightarrow> ?'a \<Rightarrow> bool  \<leadsto>  apg",
     "  nat \<Rightarrow> nat \<Rightarrow> bool  \<leadsto>  apn",
     "infix \<open>\<lessapprox>\<^sub>\<emptyset>\<close> 50",
     "  ?'a \<Rightarrow> ?'a \<Rightarrow> bool  \<leadsto>  apg",
     "  nat \<Rightarrow> nat \<Rightarrow> bool  \<leadsto>  apn",
     "infix \<open>\<lhd>\<close> 50",
     "  'a \<Rightarrow> 'a \<Rightarrow> bool    \<leadsto>  ordp.plhd \<S>",
     "  ?'a \<Rightarrow> ?'a \<Rightarrow> bool  \<leadsto>  tw",
     "infix \<open>\<lhd>\<^sub>\<emptyset>\<close> 50    ?'a \<Rightarrow> ?'a \<Rightarrow> bool  \<leadsto>  tw",
     "infix \<open>\<rhd>\<close> 50",
     "  'a \<Rightarrow> 'a \<Rightarrow> bool    \<leadsto>  ordp.prhd \<S>",
     "  ?'a \<Rightarrow> ?'a \<Rightarrow> bool  \<leadsto>  tw",
     "infix \<open>\<rhd>\<^sub>\<emptyset>\<close> 50    ?'a \<Rightarrow> ?'a \<Rightarrow> bool  \<leadsto>  tw"]);
(*a message while a placeholder is in the term: the original constant beside it prints by its
  name, as m + n would read as the block's*)
val beside = message (fn () => Syntax.read_term ctxt "True (u + v = w \<and> plus (m::nat) n = m)");
val _ = check ("an original constant beside a placeholder: " ^ the_default "(none)" beside)
  (String.isSubstring "plus m n" (the_default "" beside));
\<close>

end

context fixes R :: "nat ordp" (structure)
begin

ML \<open>
val ctxt = \<^context>;
(*the structure takes \<le> and < at nat: the type's own prints with \<emptyset>, without a bounded form*)
val _ = prints ctxt "\<forall>x. x \<le>\<^sub>\<emptyset> n \<longrightarrow> P x" all_le;
val _ = prints ctxt "\<exists>x. x <\<^sub>\<emptyset> n \<and> P x" ex_less;
(*in a written structure, the forms that reading puts in on the spot (8.4): + has two candidates
  here, R's and the type's own, so the type's own is written with \<emptyset>*)
val _ = prints ctxt "m \<le>\<^bsub>mkp (+\<^sub>\<emptyset>)\<^esub> n"
  (ple_on (Const (\<^const_name>\<open>mkp\<close>, \<^typ>\<open>(nat \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> nat ordp\<close>) $ plus) $ m $ n);
val _ = prints ctxt "m \<le>\<^bsub>mkn (n +\<^sub>\<emptyset> 1)\<^esub> n" (ple_on (mkn $ n_plus_1) $ m $ n);
\<close>

end


section \<open>Original constants at concept types (8.4, 8.5)\<close>

text \<open>A view stands next to an operation only where the operation's type mentions a concept type;
  there an original constant takes the trigger path, so the views on its operands and directly
  above it stay where reading would not insert them.\<close>

concept 'a vmon = vcarrier :: "'a set" + assumes vmon_triv: "True"
concept 'a vgrp = "'a vmon" + vinv :: "'a \<Rightarrow> 'a" + assumes vgrp_triv: "True"

consts
  sg :: "'a vmon \<Rightarrow> 'a vmon \<Rightarrow> bool"
  sgg :: "'a vgrp \<Rightarrow> 'a vgrp \<Rightarrow> bool"
  sgn :: "nat vmon \<Rightarrow> nat vmon \<Rightarrow> bool"
  jn :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  jm :: "'a vgrp \<Rightarrow> 'a vgrp \<Rightarrow> 'a vmon"
  vunits :: "'a vmon \<Rightarrow> 'a set"

notation sg (infix \<open>\<unlhd>\<close> 50) and sgg (infix \<open>\<unlhd>\<close> 50) and sgn (infix \<open>\<unlhd>\<close> 50)
notation jn (infixl \<open>\<oplus>\<close> 65) and jm (infixl \<open>\<oplus>\<close> 65)

concept 'a vreg = vle :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<unlhd>\<close> 50)
  + vj :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<oplus>\<close> 65)
  + assumes vreg_triv: "True"

context
  fixes G H :: "'b vgrp" and S T :: "'b vgrp set" and G' H' :: "nat vgrp"
begin

ML \<open>
val ctxt = \<^context>;
fun vmon A = Type (\<^type_name>\<open>vmon\<close>, [A]);
fun vgrp A = Type (\<^type_name>\<open>vgrp\<close>, [A]);
val b = TFree ("'b", \<^sort>\<open>type\<close>);
val nat = \<^typ>\<open>nat\<close>;
fun view A t = Const (\<^const_name>\<open>vgrp.vmon\<close>, vgrp A --> vmon A) $ t;
fun rel c A = Const (c, vmon A --> vmon A --> HOLogic.boolT);
fun units A t = Const (\<^const_name>\<open>vunits\<close>, vmon A --> HOLogic.mk_setT A) $ t;
val [G, H] = map (fn x => Free (x, vgrp b)) ["G", "H"];
val [S, T] = map (fn x => Free (x, HOLogic.mk_setT (vgrp b))) ["S", "T"];
val [G', H'] = map (fn x => Free (x, vgrp nat)) ["G'", "H'"];
fun jn A = Const (\<^const_name>\<open>jn\<close>, A --> A --> A);
val n = Free ("n", nat);
val P = Free ("P", nat --> HOLogic.boolT);
val all_le =
  HOLogic.all_const nat $ Abs ("x", nat,
    HOLogic.mk_imp (Const (\<^const_name>\<open>less_eq\<close>, nat --> nat --> HOLogic.boolT) $ Bound 0 $ n, P $ Bound 0));
val cases =
  [("1 views on the operands", rel \<^const_name>\<open>sg\<close> b $ view b G $ view b H),
   ("2 the view directly above", units b (view b (jn (vgrp b) $ G $ H))),
   ("3 a concept type inside the type",
     units b (view b (Const (\<^const_name>\<open>the_elem\<close>, HOLogic.mk_setT (vgrp b) --> vgrp b) $
       (jn (HOLogic.mk_setT (vgrp b)) $ S $ T)))),
   ("4 the bounded form beside a hidden view",
     HOLogic.mk_conj (all_le, HOLogic.mk_eq (units b (view b G), Const (\<^const_name>\<open>bot\<close>, HOLogic.mk_setT b)))),
   ("5 step 4 at a concept type", rel \<^const_name>\<open>sg\<close> nat $ view nat G' $ view nat H')];
val _ = prints ctxt "vgrp.vmon G \<unlhd> vgrp.vmon H" (#2 (nth cases 0));
val _ = prints ctxt "vunits (vgrp.vmon (G \<oplus> H))" (#2 (nth cases 1));
val _ = prints ctxt "vunits (vgrp.vmon (the_elem (S \<oplus> T)))" (#2 (nth cases 2));
val _ = prints ctxt "(\<forall>x\<le>n. P x) \<and> vunits G = {}" (#2 (nth cases 3));
val _ = prints ctxt "sg G' H'" (#2 (nth cases 4));
\<close>

end

section \<open>A row of an inherited entry with a type variable of its own (P1.2; audit N11)\<close>

text \<open>The entry's own type variable has the name of the child's argument: in the row they stay
  apart, so that the row folds the operation at any index type, as at the carrier's.\<close>

context monoid
begin
definition lfold :: "('b \<Rightarrow> 'a) \<Rightarrow> 'b list \<Rightarrow> 'a" where "lfold f xs = monoid.one \<S>"
end

concept 'b sgrp = "'b monoid" + sinv :: "'b \<Rightarrow> 'b" + assumes sgrp_triv: "True"

ML \<open>
val ctxt = \<^context>;
val _ = prints ctxt "lfold\<^bsub>sgrp G\<^esub> f xs"
  (Syntax.read_term ctxt "monoid.lfold (sgrp.monoid (G :: int sgrp)) (f :: nat \<Rightarrow> int) xs");
val _ = prints ctxt "lfold\<^bsub>sgrp G\<^esub> g xs"
  (Syntax.read_term ctxt "monoid.lfold (sgrp.monoid (G :: int sgrp)) (g :: int \<Rightarrow> int) xs");
\<close>


section \<open>The block's term abbreviations in the list (8.7, 12.7)\<close>

text \<open>The list ends with the term abbreviations that the block's header gives, for either value
  of names, each where the context still binds its name to the block's term: one line each, by
  name, the first after abbrevs, the others aligned under its name; the term as it prints there.
  No term of the list, the key lines included, is written through a term binding.\<close>

concept 'a amon = acar :: "'a set" + amul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<otimes>\<close> 70) + aone :: 'a
  + abbrevs ?N = "{x \<in> acar. x \<noteq> aone}" and ?C = acar

ML \<open>
fun abbrev_lines ctxt bs =
  map Protocol_Message.clean_output
    (Print_Mode.setmp [] (fn () => Concept_Notation.abbrevs_lines ctxt bs) ());
fun listed_abbrevs ctxt = abbrev_lines ctxt (Concept_Notation.abbrevs ctxt);
(*the right-hand side of a line, read in ctxt, is the term of the abbreviation*)
fun reads_back ctxt (line, (_, t)) =
  let val rhs = Substring.string (#2 (Substring.position " = " (Substring.full line)))
  in Syntax.read_term ctxt (unprefix " = " rhs) aconv t end;
val amon_key = "infixl \<open>\<otimes>\<close> 70    'a \<Rightarrow> 'a \<Rightarrow> 'a  \<leadsto>  amon.amul \<S>";
val amon_abbrevs =
  ["abbrevs ?C = acar",
   "        ?N = {x \<in> acar. x \<noteq> aone}"];
val rebound = ["abbrevs ?N = {x \<in> acar. x \<noteq> aone}"];

(*outside a block: none, also on a structure of the concept*)
val _ = check "outside a block: no term abbreviations" (null (Concept_Notation.abbrevs \<^context>));
val ([_], ctxt) =
  Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a amon\<close>, NoSyn)] \<^context>;
val ctxt = Proof_Context.read_bracket [("G", SOME "'a amon")] ctxt;
val _ = check ("outside a block, a structure of amon: " ^ listed ctxt false)
  (listed ctxt false = "infixl \<open>\<otimes>\<close> 70    'a \<Rightarrow> 'a \<Rightarrow> 'a  \<leadsto>  amon.amul G");
\<close>

context amon
begin

ML \<open>
val ctxt = \<^context>;
val _ = keep_list "amon, term abbreviations" (listed ctxt false);
val _ = keep_list "amon, term abbreviations, names" (listed ctxt true);
(*after the key lines, by name, for either value of names*)
val _ = check ("the list in amon's block: " ^ listed ctxt false)
  (listed ctxt false = cat_lines (amon_key :: amon_abbrevs));
val _ = check ("the list in amon's block, names: " ^ listed ctxt true)
  (listed ctxt true = cat_lines
    ([amon_key,
      "acar    'a set  \<leadsto>  amon.acar \<S>",
      "amul    'a \<Rightarrow> 'a \<Rightarrow> 'a  \<leadsto>  amon.amul \<S>",
      "aone    'a  \<leadsto>  amon.aone \<S>"] @ amon_abbrevs));
(*the exports: the listed ones with their terms as checked; the lines of a selection, whose first
  carries abbrevs; notation_lines, the key lines and then these*)
val bs = Concept_Notation.abbrevs ctxt;
val acar =
  Const (\<^const_name>\<open>amon.acar\<close>, \<^typ>\<open>'a amon \<Rightarrow> 'a set\<close>) $
    Free ("\<S>", \<^typ>\<open>'a amon\<close>);
val _ = check "the listed term abbreviations"
  (map #1 bs = [("C", 0), ("N", 0)] andalso #2 (hd bs) aconv acar);
val _ = check "each right-hand side reads back"
  (forall (reads_back ctxt) (listed_abbrevs ctxt ~~ bs));
val _ = check "a selection" (abbrev_lines ctxt [nth bs 1] = rebound);
val _ = check "no selection" (null (Concept_Notation.abbrevs_lines ctxt []));
(*the control: with term bindings shown, the term of ?N prints through ?C*)
val _ = check ("the control: " ^ print ctxt (#2 (nth bs 1)))
  (print ctxt (#2 (nth bs 1)) = "{x \<in> ?C. x \<noteq> aone}");
\<close>

text \<open>A structure of the same type before the block's: there the block's terms are written on
  the block's structure.\<close>

context fixes H :: "'a amon" (structure)
begin

ML \<open>
val ctxt = \<^context>;
val got = listed_abbrevs ctxt;
val _ = keep_list "amon, a structure of the same type before the block's" (cat_lines got);
val _ = check ("a structure of the same type before the block's: " ^ cat_lines got)
  (got =
    ["abbrevs ?C = acar\<^bsub>\<S>\<^esub>",
     "        ?N = {x \<in> acar\<^bsub>\<S>\<^esub>. x \<noteq> aone\<^bsub>\<S>\<^esub>}"]);
val _ = check "there each right-hand side reads back"
  (forall (reads_back ctxt) (got ~~ Concept_Notation.abbrevs ctxt));
\<close>

end

text \<open>A name rebound by let, by the abbrevs of a statement or of a context, or unbound: its line
  is left out there.  Bound to the block's term again by let: listed.  The other bindings are
  never listed.\<close>

lemma True
proof -
  let ?C = "UNIV :: 'a set" and ?z = aone
  ML_val \<open>
    val got = listed_abbrevs \<^context>;
    val _ = check ("let rebinds ?C: " ^ cat_lines got) (got = rebound);
  \<close>
  let ?C = acar
  ML_val \<open>
    val _ = check "let binds ?C to the block's term" (listed_abbrevs \<^context> = amon_abbrevs);
    val _ = check "?N unbound"
      (listed_abbrevs (Variable.unbind_term ("N", 0) \<^context>) = ["abbrevs ?C = acar"]);
  \<close>
  show True ..
qed

lemma "acar = acar" (is "?C")
proof -
  ML_val \<open>
    val got = listed_abbrevs \<^context>;
    val _ = check ("(is ?C) rebinds ?C: " ^ cat_lines got) (got = rebound);
  \<close>
  show ?C by (rule refl)
qed

lemma "acar = acar" (is "?C = _")
proof -
  ML_val \<open>
    val got = listed_abbrevs \<^context>;
    val _ = check ("(is ?C = _) binds ?C to the block's term: " ^ cat_lines got) (got = amon_abbrevs);
  \<close>
  show ?thesis by (rule refl)
qed

lemma abbrevs ?C = "{aone}" and ?K = aone
  shows True
proof -
  ML_val \<open>
    val got = listed_abbrevs \<^context>;
    val _ = check ("a statement's abbrevs rebinds ?C: " ^ cat_lines got) (got = rebound);
  \<close>
  show True ..
qed

context abbrevs ?C = "{aone}"
begin

ML \<open>
val got = listed_abbrevs \<^context>;
val _ = check ("a context's abbrevs rebinds ?C: " ^ cat_lines got) (got = rebound);
\<close>

end

end

ML \<open>
(*printed when the block is opened, after the key lines; not in a batch build*)
val _ =
  let
    val shown = outputs true \<^theory> "context amon begin end";
    val batch = outputs false \<^theory> "context amon begin end";
  in
    check ("shown: amon's block:\n" ^ cat_lines shown)
      (String.isSuffix (cat_lines (amon_key :: amon_abbrevs)) (List.last shown));
    check ("shown in a batch build: amon's block:\n" ^ cat_lines batch)
      (not (exists (String.isSubstring "abbrevs ?C") batch))
  end;
\<close>

text \<open>Inherited: the parent's on the child's structure, a name the child binds again once, with
  the child's term.\<close>

concept 'a agrp = "'a amon" + ainv :: "'a \<Rightarrow> 'a" + abbrevs ?I = "ainv aone" and ?C = "{aone}"

context agrp
begin

ML \<open>
val _ = keep_list "agrp" (listed \<^context> false);
val _ = check ("the list in agrp's block: " ^ listed \<^context> false)
  (listed \<^context> false = cat_lines
    [amon_key,
     "abbrevs ?C = {aone}",
     "        ?I = ainv aone",
     "        ?N = {x \<in> acar. x \<noteq> aone}"]);
\<close>

end

text \<open>An instance context: the concept's on the instance; in a nested one, the instance's, which
  shadow the host's of the same name, then the host's.\<close>

concept_instance anat: amon where acar = UNIV amul = "(+)" aone = "0 :: nat" by -

context anat
begin

ML \<open>
val ctxt = \<^context>;
val _ = keep_list "anat" (listed ctxt false);
val _ = check ("the list in an instance context: " ^ listed ctxt false)
  (listed ctxt false = cat_lines
    ["infixl \<open>\<otimes>\<close> 70    nat \<Rightarrow> nat \<Rightarrow> nat  \<leadsto>  amon.amul anat",
     "abbrevs ?C = acar",
     "        ?N = {x \<in> acar. x \<noteq> aone}"]);
val _ = check "each right-hand side in an instance context reads back"
  (forall (reads_back ctxt) (listed_abbrevs ctxt ~~ Concept_Notation.abbrevs ctxt));
\<close>

end

concept_instance (in agrp) ai: amon where acar = "{aone}" amul = "\<lambda>x y. x" aone = "aone" by -

context agrp.ai
begin

ML \<open>
val ctxt = \<^context>;
val _ = keep_list "agrp.ai" (cat_lines (listed_abbrevs ctxt));
val bs = Concept_Notation.abbrevs ctxt;
val _ = check "the term abbreviations of a nested instance"
  (map #1 bs = [("C", 0), ("I", 0), ("N", 0)] andalso
    eq_list (op aconv) (map #2 bs,
      map (Syntax.read_term ctxt)
        ["amon.acar (agrp.ai \<S>)",
         "agrp.ainv \<S> (amon.aone (agrp.amon \<S>))",
         "{x \<in> amon.acar (agrp.ai \<S>). x \<noteq> amon.aone (agrp.ai \<S>)}"]));
val _ = check "each right-hand side in a nested instance context reads back"
  (forall (reads_back ctxt) (listed_abbrevs ctxt ~~ bs));
\<close>

end

text \<open>A key line whose term has the term of a term abbreviation inside: in the stock form, not
  written through its name.\<close>

axiomatization amk :: "'a set \<Rightarrow> 'a amon"

concept 'a apair = aset :: "'a set" + assumes apair_mk: "amon (amk aset)"
  + abbrevs ?M = "amk aset"

context apair
begin

ML \<open>
val ctxt = \<^context>;
val amul_M =
  Const (\<^const_name>\<open>amon.amul\<close>, \<^typ>\<open>'a amon \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $
    (Const (\<^const_name>\<open>amk\<close>, \<^typ>\<open>'a set \<Rightarrow> 'a amon\<close>) $
      (Const (\<^const_name>\<open>apair.aset\<close>, \<^typ>\<open>'a apair \<Rightarrow> 'a set\<close>) $
        Free ("\<S>", \<^typ>\<open>'a apair\<close>)));
(*the control: in the stock form, with term bindings shown, the term prints through ?M*)
val stock = Config.put Concept_Notation.folding false ctxt;
val _ = check ("the control: " ^ print stock amul_M) (print stock amul_M = "amon.amul ?M");
val _ = keep_list "apair" (listed ctxt false);
val _ = check ("the list in apair's block: " ^ listed ctxt false)
  (listed ctxt false = cat_lines
    ["infixl \<open>\<otimes>\<close> 70    'a \<Rightarrow> 'a \<Rightarrow> 'a  \<leadsto>  amon.amul (amk (apair.aset \<S>))",
     "abbrevs ?M = amk aset"]);
\<close>

end

text \<open>Term abbreviations alone are something to list (12.7), with and without !; without them a
  block with names only has the first sentence.\<close>

concept abare = an :: nat + abbrevs ?k = "an + 1" and ?e = "[]" and ?n = "length []"
concept anone = am :: nat

ML \<open>
val bare_abbrevs = ["abbrevs ?e = []", "        ?k = an + 1", "        ?n = length []"];
val _ = check "term abbreviations alone"
  (outputs false \<^theory> "print_concept_notations abare" = [cat_lines bare_abbrevs]);
val _ = check "term abbreviations alone, with !"
  (outputs false \<^theory> "print_concept_notations! abare" =
    [cat_lines ("an    nat  \<leadsto>  abare.an \<S>" :: bare_abbrevs)]);
val _ = check "names alone"
  (outputs false \<^theory> "print_concept_notations anone" =
    ["No concept symbols in this context. You may want to use \"print_concept_notations!\" " ^
      "to print the names of components, definitions and instances"]);
val _ = check "names alone, with !"
  (outputs false \<^theory> "print_concept_notations! anone" = ["am    nat  \<leadsto>  anone.am \<S>"]);
\<close>

end
