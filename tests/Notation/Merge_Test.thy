theory Merge_Test
  imports Merge_Lib1 Merge_Lib2
begin

text \<open>The merge of two libraries with different templates of one key, and of a library that
  displaced \<open>+\<close> with one that did not (notation plan 6.12 (1), (2)).  Every failed check fails
  the build.\<close>

ML \<open>
fun check name b = if b then () else error ("Merge_Test: failed: " ^ name);
\<close>

context latt
begin
ML \<open>
(*one template in force, the first import's: a \<otimes> b \<otimes> c is read as infixl, with no ambiguity*)
val _ = check "the template of the first import"
  (Syntax.read_term \<^context> "a \<otimes> b \<otimes> c" aconv
    Syntax.read_term \<^context> "latt.meet \<S> (latt.meet \<S> a b) c");
\<close>
end

context mono
begin
ML \<open>
val _ = check "the displaced + stays displaced"
  (Syntax.read_term \<^context> "(x::'a) + y" aconv Syntax.read_term \<^context> "mono.add \<S> x y");
\<close>
end

ML \<open>
(*one production of each kind for the key: the stock + did not come back with Main*)
val plus_target = Lexicon.mark_const \<^const_name>\<open>plus\<close>;
val _ = check "the productions of plus are gone"
  (null (Syntax.get_xprods (fn Syntax_Ext.XProd (_, _, c, _) => c = plus_target)
    (Sign.syntax_of \<^theory>)));
val _ = check "m + n at nat reads plus"
  (Syntax.read_term \<^context> "(m::nat) + n" aconv
    Const (\<^const_name>\<open>plus\<close>, \<^typ>\<open>nat \<Rightarrow> nat \<Rightarrow> nat\<close>) $ Free ("m", \<^typ>\<open>nat\<close>) $ Free ("n", \<^typ>\<open>nat\<close>));
\<close>

ML \<open>
(*D16 (6.12): the text for the template of Merge_Lib2, not the one in force here; and two rows,
  the second one the pair turned round*)
val lib2 = Context.get_theory {long = false} \<^theory> "Merge_Lib2";
val key = "_infix_otimes";
val r = the (Concept_Notation.registration lib2 key);
val merged = the (Concept_Notation.registration \<^theory> key);
val one = Concept_Notation.merge_warning_text [(key, r, merged)];
val two = Concept_Notation.merge_warning_text [(key, r, merged), (key, merged, r)];
val _ = check "D16, one symbol"
  (one = SOME ("The mixfix syntax of \"\<otimes>\" is already specified as infixl \<open>\<otimes>\<close> 70, " ^
    "and the incompatible specification \"infixr \<open>\<otimes>\<close> 65\" of theory \"Concept_Notation_Test.Merge_Lib2\" is ignored" ^
    "\nPlease use the attribute \"notation_precedence\" to give \"\<otimes>\" another precedence"));
val _ = check "D16, two rows"
  (two = SOME (cat_lines
    ["The mixfix syntax of the following symbols is already specified, and the incompatible specifications are ignored:",
     "  \"\<otimes>\"    infixl \<open>\<otimes>\<close> 70   ignored: infixr \<open>\<otimes>\<close> 65 of theory \"Concept_Notation_Test.Merge_Lib2\"",
     "  \"\<otimes>\"    infixr \<open>\<otimes>\<close> 65   ignored: infixl \<open>\<otimes>\<close> 70 of theory \"Concept_Notation_Test.Merge_Lib1\"",
     "Please use the attribute \"notation_precedence\" to give a symbol another precedence"]));
\<close>

end
