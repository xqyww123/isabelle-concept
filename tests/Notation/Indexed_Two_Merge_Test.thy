theory Indexed_Two_Merge_Test
  imports Indexed_Two_Merge_A Indexed_Two_Lib
begin

text \<open>At the beginning of a theory that imports both, only the productions of the template's key
  leave; the other notation of the same constant stays with the rules it shares, and D16's
  variant names only the displaced one.  Every failed check fails the build.\<close>

ML \<open>
fun check name b = if b then () else error ("Indexed_Two_Merge_Test: failed: " ^ name);
val thy = \<^theory>;
val target = Lexicon.mark_indexed (Lexicon.mark_const \<^const_name>\<open>nmul\<close>);
fun productions_of thy =
  Syntax.get_xprods (fn Syntax_Ext.XProd (_, _, t, _) => t = target) (Sign.syntax_of thy);
val keys = map Concept_Notation.key_of_xprod (productions_of thy);
val _ = check "only the productions of the other key stay"
  (eq_set (op =) (keys,
    [[Concept_Notation.Term_Slot, Concept_Notation.Delimiter "\<boxplus>", Concept_Notation.Term_Slot],
     [Concept_Notation.Delimiter "(\<boxplus>", Concept_Notation.Delimiter ")"]]));
val _ = check "the shared rules stay" (length (Syntax.parse_rules (Sign.syntax_of thy) target) = 2);
val reg = the (Concept_Notation.registration thy "_infix_oplus");
val _ = check "recorded under the template's key" (#indexed reg = [\<^const_name>\<open>nmul\<close>]);
val lib = the (find_first (fn t => Context.theory_long_name t = "Concept_Notation_Test.Indexed_Two_Lib") (Theory.ancestors_of thy));
val text = Concept_Notation.displaced_warning_text thy [(#key (#template reg), reg)] (productions_of lib);
val _ = check ("D16's variant names only the displaced notation: " ^ the_default "(none)" text)
  (text = SOME
    ("The mixfix syntax of \"\<oplus>\" is already specified as infixl \<open>\<oplus>\<close> 65, and the incompatible specification \"infixl \<open>\<oplus>\<index>\<close> 70\" of theory \"Concept_Notation_Test.Indexed_Two_Lib\" is ignored" ^
      "\nPlease use the attribute \"notation_precedence\" to give \"\<oplus>\" another precedence"));
\<close>

context fixes M :: "'a nstruct" and x y :: 'a
begin
ML \<open>
val _ = check "the other notation reads"
  (Syntax.read_term \<^context> "x \<boxplus>\<^bsub>M\<^esub> y" aconv Syntax.read_term \<^context> "nmul M x y");
\<close>
end

end
