(*tests of the lookup chain of a block in a third theory*)
theory Command_Test3
  imports Command_Test2 Side_Test
begin

text \<open>of two theories that have stored a fact of one name, the one with more ancestors is read:
  the fact of Command_Test2, not that of Command_Test.  Side_Test, which has as many ancestors as
  Command_Test2 and does not import it, comes after it by its name: there "again" says something
  else\<close>
context pointed begin
lemma uses_again3: "pointed.pt \<S> = pointed.pt \<S>"
  by (rule again) (rule pointed_axiom)

text \<open>the whole lookup chain: this theory, then the theories that have stored facts of the
  concept, one before those that it imports, by name among those with as many ancestors; then
  the concepts along the parent edges\<close>
ML \<open>
  val chain = Proof_Context.default_fact_qualifiers \<^context>;
  val _ =
    if chain =
      ["Command_Test3.pointed", "Command_Test2.pointed", "Side_Test.pointed",
       "Command_Test.pointed", "Command_Test.monoid"]
    then () else error ("The lookup chain: " ^ commas chain);
\<close>
end

text \<open>a theory that stored facts of a concept under two namings has two prefixes: a lemma that
  Side_Test stored in the block opened again is read through the second\<close>
context alg.pm begin
lemma through_second_prefix: "alg.pm.p \<S> \<in> monoid.carrier (alg.pm.monoid \<S>)"
  by (rule baz) (rule pm_axiom)
end

end

