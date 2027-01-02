theory Stock_Merge_Test
  imports Stock_Concept_Lib Stock_Lib
begin

text \<open>The stock notation of registered keys that the merge brings from an import whose registry
  lacks the keys leaves the grammar at the beginning of the theory (design D 2.7).  A plain
  constant joins the original constants of its key: it is read as the type's own and printed
  through its print translation (8.4).  An indexed one is recorded.  Where the priorities or the
  associativity differ from the template in force, the warning of 12.5 is given at the theory
  line with the library's annotation as written; where only the layout differs, none.  A statement
  with a mark in its head reads the mark's operation at the stock constant's type, for one parse
  tree is left (6.1 (1) of the decision).  At the end, with the option \<open>overloaded_syntax\<close> off,
  stock notation of \<open>\<otimes>\<close> and \<open>\<oplus>\<close> is declared on top of the keys, and unbundle declares the
  notation of \<open>smul\<close> again: both stay until the end of this theory, with two parse trees
  (section 14 item 79), and leave at the beginning of \<open>Stock_Below_Test\<close>.  The same declarations
  with the option on are in \<open>Overloaded_Routes_Test\<close>.  Every failed check fails the build.\<close>

ML_file "../thread_messages.ML"

ML \<open>
fun check name b = if b then () else error ("Stock_Merge_Test: failed: " ^ name);
fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));
fun print ctxt t = Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term ctxt) t);
(*t prints as s, and s reads back as t*)
fun prints ctxt s t =
  let val printed = print ctxt t in
    check ("prints " ^ quote s ^ ", got " ^ quote printed) (printed = s);
    check ("reads back " ^ quote s) (Syntax.read_term (Variable.declare_term t ctxt) s aconv t)
  end;
(*the productions of the grammar of thy whose target is the syntax constant t*)
fun productions_of thy t =
  Syntax.get_xprods (fn Syntax_Ext.XProd (_, _, t', _) => t' = t) (Sign.syntax_of thy);
fun plain c = Lexicon.mark_const c;
fun indexed c = Lexicon.mark_indexed (Lexicon.mark_const c);

val thy = \<^theory>;
val ctxt = \<^context>;
fun registration key = the (Concept_Notation.registration thy key);
val nat = \<^typ>\<open>nat\<close>;
val [a, b, c, m, n] = map (fn x => Free (x, nat)) ["a", "b", "c", "m", "n"];
fun op2 name = Const (name, nat --> nat --> nat);
val smul = op2 \<^const_name>\<open>smul\<close>;
val sadd = op2 \<^const_name>\<open>sadd\<close>;
val spr = op2 \<^const_name>\<open>spr\<close>;
\<close>

ML \<open>
(*the plain productions leave with their sections, and their constants are original constants*)
val _ = check "the productions of smul are gone" (null (productions_of thy (plain \<^const_name>\<open>smul\<close>)));
val _ = check "the productions of sadd are gone" (null (productions_of thy (plain \<^const_name>\<open>sadd\<close>)));
val _ = check "the production of spr is gone" (null (productions_of thy (plain \<^const_name>\<open>spr\<close>)));
val _ = check "smul is an original constant of \<otimes>"
  (#originals (registration "_infix_otimes") = [\<^const_name>\<open>smul\<close>]);
val _ = check "sadd is an original constant of \<oplus>"
  (#originals (registration "_infix_oplus") = [\<^const_name>\<open>sadd\<close>]);
val _ = check "spr is an original constant of \<odot>"
  (#originals (registration "_infix_odot") = [\<^const_name>\<open>spr\<close>]);
(*the indexed one leaves too, and is recorded*)
val _ = check "the indexed productions of imul are gone"
  (null (productions_of thy (indexed \<^const_name>\<open>imul\<close>)));
val _ = check "imul is recorded" (#indexed (registration "_infix_circledast") = [\<^const_name>\<open>imul\<close>]);
val _ = check "the templates in force stay the concept's"
  (#priorities (#template (registration "_infix_oplus")) = [65, 66] andalso
   #priority (#template (registration "_infix_oplus")) = 65);
\<close>

ML \<open>
(*read as the type's own, by one parse tree; the library's text by the template in force*)
val _ = check "m \<otimes> n reads smul" (Syntax.read_term ctxt "(m::nat) \<otimes> n" aconv smul $ m $ n);
val _ = check "the section (\<otimes>) reads smul"
  (Syntax.read_term ctxt "(\<otimes>) :: nat \<Rightarrow> nat \<Rightarrow> nat" aconv smul);
val _ = check "m \<odot> n reads spr" (Syntax.read_term ctxt "(m::nat) \<odot> n" aconv spr $ m $ n);
val _ = check "a \<oplus> b \<oplus> c reads by the template in force, infixl"
  (Syntax.read_term ctxt "(a::nat) \<oplus> b \<oplus> c" aconv sadd $ (sadd $ a $ b) $ c);

(*the type's own stays its constant and prints through its print translation*)
val _ = check "smul stays its constant"
  (eq_list (op aconv) (Syntax.uncheck_terms ctxt [smul $ m $ n], [smul $ m $ n]));
val _ = prints ctxt "m \<otimes> n" (smul $ m $ n);
val _ = check "the section of smul prints" (print ctxt smul = "(\<otimes>)");
val _ = prints ctxt "a \<oplus> b \<oplus> c" (sadd $ (sadd $ a $ b) $ c);
val _ = prints ctxt "m \<odot> n" (spr $ m $ n);
\<close>

context sk
begin
ML \<open>
val _ = check "in the block, \<otimes> reads the concept's"
  (Syntax.read_term \<^context> "(x::'a) \<otimes> y" aconv Syntax.read_term \<^context> "sk.kmul \<S> x (y::'a)");
(*the block's operation does not fit nat*)
val _ = check "in the block, at nat, the type's own"
  (Syntax.read_term \<^context> "(m::nat) \<otimes> n" aconv smul $ m $ n);
\<close>
end

text \<open>A statement with a mark in its head, at the stock constant's type: before the change the
  stock tree was the only one type correct, for each tree is checked without the head's marks
  (6.1 (1) of the decision); now one tree is left, and the mark comes before the type's own
  (4.7).\<close>

(*reads the mark's operation*)
lemma fixes G :: "nat sk" (structure) shows "(m::nat) \<otimes> n = sk.kmul G m n" by (rule refl)

ML \<open>
(*the warning at the theory line, given again by beginning a theory on the same imports: one
  table, a row for \<oplus> (the other associativity) and one for \<circledast> (indexed, another
  priority), none for \<odot> (layout only) nor for \<otimes>*)
val concept_lib = Context.get_theory {long = false} thy "Stock_Concept_Lib";
val stock_lib = Context.get_theory {long = false} thy "Stock_Lib";
val (_, warnings) =
  Thread_Messages.warnings (fn () =>
    Theory.begin_theory ("Stock_Merge_Again", Position.none) [concept_lib, stock_lib]);
val mixfix_warnings = filter (String.isPrefix "The mixfix syntax") warnings;
val _ = check ("the warning at the theory line, got " ^ commas_quote mixfix_warnings)
  (mixfix_warnings = [cat_lines
    ["The mixfix syntax of the following symbols is already specified, and the incompatible specifications are ignored:",
     "  \"\<oplus>\"    infixl \<open>\<oplus>\<close> 65   ignored: infixr \<open>\<oplus>\<close> 65 of theory \"Concept_Notation_Test.Stock_Lib\"",
     "  \"\<circledast>\"    infixl \<open>\<circledast>\<close> 70   ignored: infixl \<open>\<circledast>\<index>\<close> 65 of theory \"Concept_Notation_Test.Stock_Lib\"",
     "Please use the attribute \"notation_precedence\" to give a symbol another precedence"]]);

(*the sentence for one plain notation (12.5)*)
val reg = registration "_infix_oplus";
val one =
  Concept_Notation.displaced_warning_text thy [(#key (#template reg), reg)]
    (productions_of stock_lib (plain \<^const_name>\<open>sadd\<close>));
val _ = check ("the sentence for one plain notation, got " ^ the_default "(none)" one)
  (one = SOME
    ("The mixfix syntax of \"\<oplus>\" is already specified as infixl \<open>\<oplus>\<close> 65, and the incompatible specification \"infixr \<open>\<oplus>\<close> 65\" of theory \"Concept_Notation_Test.Stock_Lib\" is ignored" ^
      "\nPlease use the attribute \"notation_precedence\" to give \"\<oplus>\" another precedence"));
\<close>

text \<open>Stock notation declared on top of registered keys, at another type, with the option
  \<open>overloaded_syntax\<close> off: it stays until the end of the theory beside the concept's productions
  (section 14 item 79; 2.7 of ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md).  At
  \<open>int\<close> only its tree is type correct, read with Isabelle's warning of the ambiguity.
  \<open>Stock_Below_Test\<close> checks that they leave at its beginning, and the warning for \<open>padd\<close>.\<close>

declare [[overloaded_syntax = false]]

definition pmul :: "int \<Rightarrow> int \<Rightarrow> int" (infixl \<open>\<otimes>\<close> 70) where "pmul i j = i * j"
definition padd :: "int \<Rightarrow> int \<Rightarrow> int" (infixr \<open>\<oplus>\<close> 65) where "padd i j = i + j"

ML \<open>
val _ = check "the productions of pmul stay"
  (not (null (productions_of \<^theory> (plain \<^const_name>\<open>pmul\<close>))));
val _ = check "the productions of padd stay"
  (not (null (productions_of \<^theory> (plain \<^const_name>\<open>padd\<close>))));
val int = \<^typ>\<open>int\<close>;
val [i, j] = map (fn x => Free (x, int)) ["i", "j"];
(*pmul's tree alone is type correct; Isabelle's warning*)
val (read, ambiguity) =
  Thread_Messages.warnings (fn () => Syntax.read_term \<^context> "(i::int) \<otimes> j");
val _ = check "i \<otimes> j reads pmul"
  (read aconv Const (\<^const_name>\<open>pmul\<close>, int --> int --> int) $ i $ j);
val _ = check ("i \<otimes> j: Isabelle's warning, got " ^ commas_quote ambiguity)
  (exists (String.isPrefix "Ambiguous input") ambiguity);
\<close>

text \<open>The notation of a displaced constant declared again in the theory: its production is back
  until the end of the theory, and two parse trees of the text give the same term (section 14
  item 79).\<close>

unbundle smul_syntax

ML \<open>
val _ = check "the production of smul is back"
  (not (null (productions_of \<^theory> (plain \<^const_name>\<open>smul\<close>))));
(*Isabelle's error, two trees type correct*)
val _ = check "m \<otimes> n: Isabelle's ambiguity"
  (case message (fn () => Syntax.read_term \<^context> "(m::nat) \<otimes> n") of
    SOME msg => String.isPrefix "Ambiguous input" msg
  | NONE => false);
\<close>

end
