theory Indexed_Test
  imports Indexed_Lib Concept.Concept
begin

text \<open>A concept template takes the key of an indexed production: the production and its
  rules leave the grammar, and the constant is recorded with the type of its structure
  (CONCEPT_D_INDEXED_SYNTAX_PLAN.md 3.3; notation plan 6.12 (4)).  Every failed check fails the
  build.\<close>

ML \<open>fun check name b = if b then () else error ("Indexed_Test: failed: " ^ name);\<close>

concept 'a mag = op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"

ML \<open>
(*before: Isabelle's indexed notation reads*)
val _ = check "the indexed notation before"
  (can (Syntax.read_term \<^context>) "x \<odot>\<^bsub>M\<^esub> y");
\<close>

setup \<open>fn thy =>
  let
    val term = #term (the (find_first (fn e: Concept_Notation.own => #key e = "op")
      (Concept_Notation.own_entries thy \<^const_name>\<open>mag\<close>)));
  in
    Concept_Notation.declare_notation {concept = \<^const_name>\<open>mag\<close>, name = "op", term = term,
      mixfix = Infixl (Input.string "\<odot>", 70, Position.no_range)} thy
  end\<close>

ML \<open>
val thy = \<^theory>;
val reg = the (Concept_Notation.registration thy "_infix_odot");
val _ = check "the indexed constant is recorded with the type of its structure"
  (case #indexed reg of
    [(c, T)] => c = \<^const_name>\<open>mmul\<close> andalso
      (case T of Type (tc, _) => tc = \<^type_name>\<open>mstruct_ext\<close> | _ => false)
  | _ => false);
val _ = check "no original constant" (null (#originals reg));
val indexed_target = Lexicon.mark_indexed (Lexicon.mark_const \<^const_name>\<open>mmul\<close>);
val _ = check "the indexed productions are gone"
  (null (#1 (Syntax.remove_xprods (fn Syntax_Ext.XProd (_, _, c, _) => c = indexed_target)
    (Sign.syntax_of thy))));
val _ = check "its rules are gone"
  (null (Syntax.parse_rules (Sign.syntax_of thy) indexed_target));
\<close>

context mag
begin
ML \<open>
val _ = check "the symbol is the concept's in its block"
  (Syntax.read_term \<^context> "x \<odot> y" aconv Syntax.read_term \<^context> "mag.op \<S> x y");
\<close>
end

end
