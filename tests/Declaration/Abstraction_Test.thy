theory Abstraction_Test
  imports Reading_Test
begin

text \<open>The constructor of a type and the accessor constants of anonymous leaves: no input reaches
  these constants, nor Abs, Rep and the sealed definitions.\<close>

section \<open>sealed names\<close>

ML \<open>
  val ctxt = \<^context>;
  (*no input makes one of these constants: a name that does not resolve is a free variable or an
    error*)
  fun no_const s =
    (case try (Syntax.read_term ctxt) s of
      SOME t => not (Term.exists_subterm is_Const t)
    | NONE => true);
  val _ =
    @{assert} (forall no_const
     ["constructor", "monoid.constructor", "monoid.representation.constructor",
      "Type_Layer_Test.monoid.representation.constructor", "leaf0", "ordered_group.leaf0",
      "ordered_group.representation.leaf0", "Abs_monoid", "Rep_monoid",
      "Type_Layer_Test.Abs_monoid", "concept_monoid", "concept_monoid_inst.concept_monoid"]);
  val _ =
    @{assert} (forall (not o can (Proof_Context.get_thm ctxt))
     ["monoid.representation.constructor_def",
      "monoid.representation.representation.constructor_def",
      "Type_Layer_Test.monoid.representation.representation.constructor_def",
      "ordered_group.representation.representation.leaf0_def",
      "monoid.representation.carrier_def", "group.representation.monoid_def",
      "ordered_group.representation.ord_def", "Abs_monoid_inverse", "Rep_monoid_inverse",
      "type_definition_monoid", "concept_monoid_def"]);
  (*the constants are there*)
  val _ =
    @{assert} (forall (can (Sign.the_const_type \<^theory>))
     ["Type_Layer_Test.monoid.representation.constructor",
      "Type_Layer_Test.ordered_group.representation.leaf0"]);
\<close>

end
