theory Indexed_Two_Test
  imports Indexed_Two_Lib Concept.Concept
begin

text \<open>A registration displaces only the indexed productions of its own key and of its section; a
  rule of an indexed constant leaves only when no remaining production brings it; the constant is
  recorded under each key that displaced one of its productions (CONCEPT_D_INDEXED_SYNTAX_PLAN.md
  3.3; notation plan 6.12 (1)).  Every failed check fails the build.\<close>

ML \<open>
fun check name b = if b then () else error ("Indexed_Two_Test: failed: " ^ name);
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
fun print ctxt t = Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term ctxt) t);
fun round_trip ctxt t = Syntax.read_term (Variable.declare_term t ctxt) (print ctxt t) aconv t;
fun reads ctxt s e = Syntax.read_term ctxt s aconv Syntax.read_term ctxt e;
(*a template for the one component of a concept*)
fun declare concept name mixfix thy =
  let
    val term = #term (the (find_first (fn e: Concept_Notation.own => #key e = name)
      (Concept_Notation.own_entries thy concept)));
  in Concept_Notation.declare_notation {concept = concept, name = name, term = term, mixfix = mixfix} thy end;
\<close>

concept 'a nmag1 = np :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"
concept 'a nmag2 = nq :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"
concept 'a kmag = kp :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"

section \<open>One of two notations of the same shape\<close>

setup \<open>declare \<^const_name>\<open>nmag1\<close> "np" (Infixl (Input.string "\<oplus>", 70, Position.no_range))\<close>

ML \<open>
val thy = \<^theory>;
val _ = check "only the productions of the other key stay"
  (eq_set (op =) (keys_of thy \<^const_name>\<open>nmul\<close>, [infix_key "\<boxplus>", section_key "\<boxplus>"]));
val _ = check "the shared rules stay" (length (rules_of thy \<^const_name>\<open>nmul\<close>) = 2);
val _ = check "recorded under the key that displaced it"
  (recorded thy "_infix_oplus" = [\<^const_name>\<open>nmul\<close>]);
val _ = check "the template has the library's priorities"
  (template_priorities thy "_infix_oplus" = ([70, 71], 70));
\<close>

context fixes M :: "'a nstruct" and x y :: 'a
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "the other notation reads" (reads ctxt "x \<boxplus>\<^bsub>M\<^esub> y" "nmul M x y");
val _ = check "its section reads" (reads ctxt "(\<boxplus>\<^bsub>M\<^esub>)" "nmul M");
val _ = check "nmul M x y prints and reads back" (round_trip ctxt (Syntax.read_term ctxt "nmul M x y"));
val _ = check "nmul M prints and reads back" (round_trip ctxt (Syntax.read_term ctxt "nmul M"));
\<close>
end

section \<open>Then the other\<close>

setup \<open>declare \<^const_name>\<open>nmag2\<close> "nq" (Infixr (Input.string "\<boxplus>", 65, Position.no_range))\<close>

ML \<open>
val thy = \<^theory>;
val _ = check "no production of nmul stays" (null (productions_of thy \<^const_name>\<open>nmul\<close>));
val _ = check "no rule of nmul stays" (null (rules_of thy \<^const_name>\<open>nmul\<close>));
val _ = check "recorded under both keys"
  (recorded thy "_infix_oplus" = [\<^const_name>\<open>nmul\<close>] andalso
   recorded thy "_infix_boxplus" = [\<^const_name>\<open>nmul\<close>]);
val _ = check "the second template has its own library priorities"
  (template_priorities thy "_infix_boxplus" = ([66, 65], 65));
\<close>

section \<open>Notations of different shapes\<close>

setup \<open>declare \<^const_name>\<open>kmag\<close> "kp" (Infixl (Input.string "\<circledast>", 70, Position.no_range))\<close>

ML \<open>
val thy = \<^theory>;
val _ = check "only the mixfix stays" (length (productions_of thy \<^const_name>\<open>kmul\<close>) = 1);
val _ = check "only the rule the mixfix brings stays" (length (rules_of thy \<^const_name>\<open>kmul\<close>) = 1);
val _ = check "kmul recorded" (recorded thy "_infix_circledast" = [\<^const_name>\<open>kmul\<close>]);
\<close>

context fixes K :: "'a kstruct" and x y :: 'a
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "the mixfix reads" (reads ctxt "\<lbrace>x \<star>\<^bsub>K\<^esub> y\<rbrace>" "kmul K x y");
val _ = check "kmul K prints and reads back" (round_trip ctxt (Syntax.read_term ctxt "kmul K"));
val _ = check "kmul K x prints and reads back" (round_trip ctxt (Syntax.read_term ctxt "kmul K x"));
val _ = check "kmul K x y prints and reads back" (round_trip ctxt (Syntax.read_term ctxt "kmul K x y"));
\<close>
end

end
