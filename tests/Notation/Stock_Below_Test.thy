theory Stock_Below_Test
  imports Stock_Merge_Test
begin

text \<open>The notation that \<open>Stock_Merge_Test\<close> declared on top of registered keys, and declared
  again by unbundle, leaves the grammar at the beginning of this theory, though its only parent
  has the registry of this theory (design D 2.7, section 14 item 79), and though the option
  \<open>overloaded_syntax\<close> is off here too.  \<open>\<otimes>\<close> reads \<open>smul\<close> by one parse tree again.
  \<open>pmul\<close> and \<open>padd\<close> join the original constants of their keys, read as the type's own and
  printed through their print translations.  \<open>padd\<close> has the other associativity than the
  template in force: the warning of 12.5 is given at the theory line.  Every failed check fails
  the build.\<close>

ML \<open>
fun check name b = if b then () else error ("Stock_Below_Test: failed: " ^ name);
fun print ctxt t = Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term ctxt) t);
(*t prints as s, and s reads back as t*)
fun prints ctxt s t =
  let val printed = print ctxt t in
    check ("prints " ^ quote s ^ ", got " ^ quote printed) (printed = s);
    check ("reads back " ^ quote s) (Syntax.read_term (Variable.declare_term t ctxt) s aconv t)
  end;
(*the productions of the grammar of thy whose target is the constant c*)
fun productions_of thy c =
  Syntax.get_xprods (fn Syntax_Ext.XProd (_, _, t, _) => t = Lexicon.mark_const c)
    (Sign.syntax_of thy);
val thy = \<^theory>;
val ctxt = \<^context>;
fun originals key = #originals (the (Concept_Notation.registration thy key));
val nat = \<^typ>\<open>nat\<close>;
val int = \<^typ>\<open>int\<close>;
val [i, j, k] = map (fn x => Free (x, int)) ["i", "j", "k"];
val smul = Const (\<^const_name>\<open>smul\<close>, nat --> nat --> nat);
val pmul = Const (\<^const_name>\<open>pmul\<close>, int --> int --> int);
val padd = Const (\<^const_name>\<open>padd\<close>, int --> int --> int);

val _ = check "the productions of smul are gone" (null (productions_of thy \<^const_name>\<open>smul\<close>));
val _ = check "m \<otimes> n reads smul by one parse tree"
  (Syntax.read_term ctxt "(m::nat) \<otimes> n" aconv smul $ Free ("m", nat) $ Free ("n", nat));
\<close>

ML \<open>
(*the notation declared on top of the keys: gone, with its sections; the constants are original
  constants, read as the type's own and printed through their print translations*)
val _ = check "the productions of pmul are gone" (null (productions_of thy \<^const_name>\<open>pmul\<close>));
val _ = check "the productions of padd are gone" (null (productions_of thy \<^const_name>\<open>padd\<close>));
val _ = check "pmul is an original constant of \<otimes>"
  (member (op =) (originals "_infix_otimes") \<^const_name>\<open>pmul\<close>);
val _ = check "padd is an original constant of \<oplus>"
  (member (op =) (originals "_infix_oplus") \<^const_name>\<open>padd\<close>);
val _ = check "i \<otimes> j reads pmul" (Syntax.read_term ctxt "(i::int) \<otimes> j" aconv pmul $ i $ j);
val _ = prints ctxt "i \<otimes> j" (pmul $ i $ j);
val _ = check "i \<oplus> j \<oplus> k reads by the template in force, infixl"
  (Syntax.read_term ctxt "(i::int) \<oplus> j \<oplus> k" aconv padd $ (padd $ i $ j) $ k);
\<close>

ML \<open>
(*the beginning of this theory again, its warnings taken (Thread_Messages from Stock_Merge_Test):
  the sentence for padd alone*)
val parent = Context.get_theory {long = false} thy "Stock_Merge_Test";
val (_, warnings) =
  Thread_Messages.warnings (fn () => Theory.begin_theory ("Stock_Below_Again", Position.none) [parent]);
val mixfix_warnings = filter (String.isPrefix "The mixfix syntax") warnings;
val _ = check ("the warning at the theory line, got " ^ commas_quote mixfix_warnings)
  (mixfix_warnings =
    ["The mixfix syntax of \"\<oplus>\" is already specified as infixl \<open>\<oplus>\<close> 65, and the incompatible specification \"infixr \<open>\<oplus>\<close> 65\" of theory \"Concept_Notation_Test.Stock_Merge_Test\" is ignored" ^
      "\nPlease use the attribute \"notation_precedence\" to give \"\<oplus>\" another precedence"]);
\<close>

end
