(*tests of the block of a concept in a theory at the side of Command_Test2, and under a naming
  path*)
theory Side_Test
  imports Command_Test
begin

text \<open>a fact with the name of one of Command_Test2, in a theory that does not import it\<close>
context pointed begin
lemma again: "monoid.one (pointed.monoid \<S>) \<in> monoid.carrier (pointed.monoid \<S>)"
  by (rule unit) (rule monoid[OF pointed_axiom])
end

text \<open>a concept declared where the naming of the theory has a path more: its facts and those of
  its block are stored under that path, and read by their short names\<close>
setup \<open>Sign.mandatory_path "alg"\<close>
concept 'a pm = "'a monoid" + p :: 'a + assumes p_in: "p \<in> carrier"
begin
lemma foo: "alg.pm.p \<S> \<in> monoid.carrier (alg.pm.monoid \<S>)"
  by (rule p_in) (rule pm_axiom)
lemma bar: "alg.pm.p \<S> \<in> monoid.carrier (alg.pm.monoid \<S>)"
  by (rule foo) (rule pm_axiom)
end
setup \<open>Sign.parent_path\<close>

text \<open>the block opened again where the naming is that of the theory: the facts stored under the
  path are read, and so are those that it stores now\<close>
context alg.pm begin
lemma baz: "alg.pm.p \<S> \<in> monoid.carrier (alg.pm.monoid \<S>)"
  by (rule foo) (rule pm_axiom)
lemma baz2: "alg.pm.p \<S> \<in> monoid.carrier (alg.pm.monoid \<S>)"
  by (rule p_in) (rule pm_axiom)
lemma baz3: "alg.pm.p \<S> \<in> monoid.carrier (alg.pm.monoid \<S>)"
  by (rule baz) (rule pm_axiom)
text \<open>a lemma of this block with the name of one stored under the path: the short name is the
  lemma of this block, whose prefix comes first\<close>
lemma foo: "alg.pm.p \<S> = alg.pm.p \<S>" by simp
lemma uses_new_foo: "alg.pm.p \<S> = alg.pm.p \<S>"
  by (rule foo) (rule pm_axiom)
end

text \<open>a theory that stored facts of a concept under two namings has two prefixes, the one with
  the path first\<close>
ML \<open>
  val prefixes = Concept_Package.recorded_prefixes \<^theory> "Side_Test.alg.pm";
  val _ =
    if prefixes = ["Side_Test.alg.pm", "Side_Test.pm"] then ()
    else error ("The prefixes of alg.pm: " ^ commas prefixes);
\<close>

text \<open>the other way round: a concept declared under the naming of the theory, a lemma of its
  block stored under a path more, and read where the naming is that of the theory again\<close>
concept 'a qm = "'a monoid" + q :: 'a + assumes q_in: "q \<in> carrier"
setup \<open>Sign.mandatory_path "alg"\<close>
context qm begin
lemma under_path: "qm.q \<S> \<in> monoid.carrier (qm.monoid \<S>)"
  by (rule q_in) (rule qm_axiom)
end
setup \<open>Sign.parent_path\<close>
context qm begin
lemma reads_under_path: "qm.q \<S> \<in> monoid.carrier (qm.monoid \<S>)"
  by (rule under_path) (rule qm_axiom)
end

text \<open>the names in the texts are those that read back under a naming path: the rule of the
  parent of alg.pm, the fact that a lemma hides, the view of its major parent\<close>
ML \<open>
  val thy = \<^theory>;
  fun starts prefix s =
    if String.isPrefix prefix s then () else error ("Unexpected text:\n" ^ s);
  val _ =
    starts "The name \"monoid\" is already bound to the fact alg.pm.monoid:"
      (run_in thy
        "setup \<open>Sign.mandatory_path \"alg\"\<close>\n\
        \context alg.pm begin\n\
        \lemma monoid: \"alg.pm.p \<S> = alg.pm.p \<S>\" by simp\n\
        \end");
  val _ =
    (case warnings_of thy
        "context alg.pm begin\n\
        \lemma monoid: \"alg.pm.p \<S> = alg.pm.p \<S>\" by simp\n\
        \end" of
      [w] => starts "The theorem name \"monoid\" (line 2) hides the existing fact alg.pm.monoid" w
    | ws => error ("Unexpected warnings:\n" ^ cat_lines ws));
  val _ =
    starts "The constant name \"monoid\" is already bound to the constant alg.pm.monoid"
      (run_in thy
        "context alg.pm begin\n\
        \definition monoid :: nat where \"monoid = 0\"\n\
        \end");
\<close>

text \<open>in a theory after the declaration, a constant of a block with the name of a component of
  the concept: a view with a qualifier, a field, a field of the concept without a major parent;
  a name that is no component is free\<close>
ML \<open>
  val thy = \<^theory>;
  fun define c x =
    run_in thy
      ("context " ^ c ^ " begin\ndefinition " ^ x ^ " :: nat where \"" ^ x ^ " = 0\"\nend");
  val _ =
    starts "The constant name \"ord\" is already bound to the constant ordered_group.ord"
      (define "ordered_group" "ord");
  val _ =
    starts "The constant name \"bound\" is already bound to the constant ordered_group.bound"
      (define "ordered_group" "bound");
  val _ =
    starts "The constant name \"carrier\" is already bound to the constant monoid.carrier"
      (define "monoid" "carrier");
  val _ = starts "no error" (define "monoid" "carrier2");
\<close>

end
