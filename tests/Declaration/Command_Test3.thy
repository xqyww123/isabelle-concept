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

text \<open>in the context of an instance lqz, a name x reads the copy of the instance that lqz.x
  names: no access of Command_Test3.lqz.lqr.add.lq0.foo keeps the theory name, drops lqr and keeps
  lq0, so the lookup tries the qualifier lqz without the theory name too.  A fact found there that
  is not under the qualifier is not taken: Elsewhere.lqz.bar, which stands for a fact of an
  instance lqz of another theory\<close>
concept 'a lq0 = carrier :: "'a set" + assumes lq0_carrier: "carrier = carrier"
lemma (in lq0) foo [concept_export]: "finite carrier \<longrightarrow> finite carrier" by simp
concept 'a lq1 = "'a lq0"
concept 'a lqr = carrier :: "'a set" + add: "'a lq1" where carrier = carrier
concept_instance lqz: "nat lqr" where carrier = "UNIV" (transparent) by -
setup \<open>
  Sign.root_path #>
  Global_Theory.note_thms ""
    ((Binding.name "bar" |> Binding.qualify true "lqz" |> Binding.qualify false "Elsewhere", []),
     [([@{lemma "Suc 41 = 42" by simp}], [])]) #> snd #>
  Sign.local_path\<close>
ML \<open>
  (*the full name of the fact that xname reads as in ctxt*)
  fun read_fact ctxt xname =
    let
      val thy = Proof_Context.theory_of ctxt;
      val th = Proof_Context.get_thm ctxt xname;
    in
      Facts.dest_static false [] (Global_Theory.facts_of thy)
      |> get_first (fn (name, ths) =>
        if eq_list Thm.eq_thm_prop (ths, [th]) then SOME name else NONE)
      |> the_default "?"
    end;
  fun reads ctxt =
    List.app (fn (xname, expected) =>
      let val actual = read_fact ctxt xname in
        if actual = expected then ()
        else error (quote xname ^ " reads as " ^ quote actual ^ ", not " ^ quote expected)
      end);
\<close>
ML \<open>
  val _ = reads \<^context>
   [("lqz.add.lq0.foo", "Command_Test3.lqz.lqr.add.lq0.foo"),
    ("lqz.add.foo", "Command_Test3.lqz.lqr.add.lq0.foo"),
    ("lqz.bar", "Elsewhere.lqz.bar")];
\<close>
context lqz begin
ML \<open>
  val _ = reads \<^context>
   [("add.lq0.foo", "Command_Test3.lqz.lqr.add.lq0.foo"),
    ("add.foo", "Command_Test3.lqz.lqr.add.lq0.foo"),
    ("lqr.add.lq0.foo", "Command_Test3.lqz.lqr.add.lq0.foo")];
  val _ = \<^assert> (not (can (Proof_Context.get_thm \<^context>) "bar"));
\<close>
end

end

