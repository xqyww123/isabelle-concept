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
  of reading, what the type has of its own last; with \<open>!\<close> the names too.  The lines are
  kept in a file to be read.\<close>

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
val monoid_list = cat_lines
  ["infixl \<open>*\<close> 70",
   "  'a \<Rightarrow> 'a \<Rightarrow> 'a     \<leadsto>  monoid.mult \<S>",
   "  ?'a \<Rightarrow> ?'a \<Rightarrow> ?'a  \<leadsto>  times",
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

end
