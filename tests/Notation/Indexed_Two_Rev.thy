theory Indexed_Two_Rev
  imports Indexed_Two_Lib Concept.Concept
begin

text \<open>The two keys of \<open>Indexed_Two_Test\<close> registered in the other order end in the same state.
  Every failed check fails the build.\<close>

ML \<open>
fun check name b = if b then () else error ("Indexed_Two_Rev: failed: " ^ name);
fun indexed_target c = Lexicon.mark_indexed (Lexicon.mark_const c);
fun productions_of thy c =
  #1 (Syntax.remove_xprods (fn Syntax_Ext.XProd (_, _, t, _) => t = indexed_target c) (Sign.syntax_of thy));
fun keys_of thy c = map Concept_Notation.key_of_xprod (productions_of thy c);
fun rules_of thy c = Syntax.parse_rules (Sign.syntax_of thy) (indexed_target c);
fun infix_key d = [Concept_Notation.Term_Slot, Concept_Notation.Delimiter d, Concept_Notation.Term_Slot];
fun section_key d = [Concept_Notation.Delimiter ("(" ^ d), Concept_Notation.Delimiter ")"];
fun recorded thy name = map #1 (#indexed (the (Concept_Notation.registration thy name)));
fun template_priorities thy name =
  let val {priorities, priority, ...} = #template (the (Concept_Notation.registration thy name))
  in (priorities, priority) end;
fun declare concept name mixfix thy =
  let
    val term = #term (the (find_first (fn e: Concept_Notation.own => #key e = name)
      (Concept_Notation.own_entries thy concept)));
  in Concept_Notation.declare_notation {concept = concept, name = name, term = term, mixfix = mixfix} thy end;
\<close>

concept 'a nmag2 = nq :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"
concept 'a nmag1 = np :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"

setup \<open>declare \<^const_name>\<open>nmag2\<close> "nq" (Infixr (Input.string "\<boxplus>", 65, Position.no_range))\<close>

ML \<open>
val thy = \<^theory>;
val _ = check "only the productions of the other key stay"
  (eq_set (op =) (keys_of thy \<^const_name>\<open>nmul\<close>, [infix_key "\<oplus>", section_key "\<oplus>"]));
val _ = check "the shared rules stay" (length (rules_of thy \<^const_name>\<open>nmul\<close>) = 2);
val _ = check "recorded under the key that displaced it"
  (recorded thy "_infix_boxplus" = [\<^const_name>\<open>nmul\<close>]);
\<close>

setup \<open>declare \<^const_name>\<open>nmag1\<close> "np" (Infixl (Input.string "\<oplus>", 70, Position.no_range))\<close>

ML \<open>
val thy = \<^theory>;
val _ = check "no production of nmul stays" (null (productions_of thy \<^const_name>\<open>nmul\<close>));
val _ = check "no rule of nmul stays" (null (rules_of thy \<^const_name>\<open>nmul\<close>));
val _ = check "recorded under both keys"
  (recorded thy "_infix_oplus" = [\<^const_name>\<open>nmul\<close>] andalso
   recorded thy "_infix_boxplus" = [\<^const_name>\<open>nmul\<close>]);
val _ = check "each template has its library priorities"
  (template_priorities thy "_infix_oplus" = ([70, 71], 70) andalso
   template_priorities thy "_infix_boxplus" = ([66, 65], 65));
\<close>

end
