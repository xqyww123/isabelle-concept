theory Indexed_Two_Merge_After
  imports Indexed_Two_Reg Indexed_Two_Lib
begin

text \<open>The merge with the library brings the displaced \<open>\<oplus>\<close> productions back; the beginning of
  this theory removes them again.  Their priorities are those of the template in force, so D16's
  variant gives no warning; the other notation keeps its rules.  Every failed check fails the
  build.\<close>

ML \<open>
fun check name b = if b then () else error ("Indexed_Two_Merge_After: failed: " ^ name);
val thy = \<^theory>;
val target = Lexicon.mark_indexed (Lexicon.mark_const \<^const_name>\<open>nmul\<close>);
fun productions_of thy =
  #1 (Syntax.remove_xprods (fn Syntax_Ext.XProd (_, _, t, _) => t = target) (Sign.syntax_of thy));
val _ = check "only the productions of the other key stay"
  (eq_set (op =) (map Concept_Notation.key_of_xprod (productions_of thy),
    [[Concept_Notation.Term_Slot, Concept_Notation.Delimiter "\<boxplus>", Concept_Notation.Term_Slot],
     [Concept_Notation.Delimiter "(\<boxplus>", Concept_Notation.Delimiter ")"]]));
val _ = check "the shared rules stay" (length (Syntax.parse_rules (Sign.syntax_of thy) target) = 2);
val reg = the (Concept_Notation.registration thy "_infix_oplus");
val lib = the (find_first (fn t => Context.theory_long_name t = "Concept_Notation_Test.Indexed_Two_Lib") (Theory.ancestors_of thy));
val _ = check "no D16 variant at equal priorities"
  (is_none (Concept_Notation.displaced_warning_text thy [(#key (#template reg), reg)] (productions_of lib)));
\<close>

end
