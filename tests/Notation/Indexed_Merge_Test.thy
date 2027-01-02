theory Indexed_Merge_Test
  imports Indexed_Merge_A Indexed_Lib
begin

text \<open>The indexed production that a merge brings back leaves the grammar at the beginning of the
  theory, with its rules, and its constant is recorded (CONCEPT_D_INDEXED_SYNTAX_PLAN.md 3.3;
  notation plan 6.12 (1)).  Its priority 70 is not that of the template in force, 65: D16's
  variant is given at the theory line.  Every failed check fails the build.\<close>

ML \<open>
fun check name b = if b then () else error ("Indexed_Merge_Test: failed: " ^ name);
val thy = \<^theory>;
val indexed_target = Lexicon.mark_indexed (Lexicon.mark_const \<^const_name>\<open>mmul\<close>);
val _ = check "the indexed productions are gone"
  (null (Syntax.get_xprods (fn Syntax_Ext.XProd (_, _, c, _) => c = indexed_target)
    (Sign.syntax_of thy)));
val _ = check "its rules are gone" (null (Syntax.parse_rules (Sign.syntax_of thy) indexed_target));
val _ = check "the indexed constant is recorded"
  (#indexed (the (Concept_Notation.registration thy "_infix_odot")) = [\<^const_name>\<open>mmul\<close>]);
\<close>

context cmag
begin
ML \<open>
val _ = check "the symbol reads with one parse tree, the concept's"
  (Syntax.read_term \<^context> "x \<odot> y" aconv Syntax.read_term \<^context> "cmag.cop \<S> x y");
\<close>
end

ML \<open>
(*the text of D16's variant for the production of the library, as the beginning of this theory
  gave it*)
val lib = the (find_first (fn t => Context.theory_long_name t = "Concept_Notation_Test.Indexed_Lib") (Theory.ancestors_of thy));
val removed =
  Syntax.get_xprods (fn Syntax_Ext.XProd (_, _, c, _) => c = indexed_target) (Sign.syntax_of lib);
val reg = the (Concept_Notation.registration thy "_infix_odot");
val text = Concept_Notation.displaced_warning_text thy [(#key (#template reg), reg)] removed;
val _ = check ("D16's variant: " ^ the_default "(none)" text)
  (text = SOME
    ("The mixfix syntax of \"\<odot>\" is already specified as infixl \<open>\<odot>\<close> 65, and the incompatible specification \"infixl \<open>\<odot>\<index>\<close> 70\" of theory \"Concept_Notation_Test.Indexed_Lib\" is ignored" ^
      "\nPlease use the attribute \"notation_precedence\" to give \"\<odot>\" another precedence"));
\<close>

end
