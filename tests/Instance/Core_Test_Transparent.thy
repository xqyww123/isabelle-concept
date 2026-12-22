(*tests of (transparent) after the where clauses of concept_instance: what the user's simp
  rewrites of an instance, the names of the equations of its leaves, the values that the
  obligation is stated on, and the syntax*)
theory Core_Test_Transparent
  imports Core_Test
begin

ML \<open>
  (*what the user's simp makes of a term*)
  fun simped ctxt s =
    Thm.term_of (Thm.rhs_of
      (Simplifier.asm_full_rewrite ctxt (Thm.cterm_of ctxt (Syntax.read_term ctxt s))));
  fun simp_gives ctxt s s' =
    let val t = simped ctxt s in
      if t aconv Syntax.read_term ctxt s' then ()
      else error ("simp at " ^ quote s ^ ": " ^ Syntax.string_of_term ctxt t)
    end;
  fun simp_keeps ctxt s = simp_gives ctxt s s;
  (*some subgoal mentions the constant; a method is run once on a dummy goal when its text is
    read*)
  fun with_const ctxt c st =
    if Thm.prop_of st aconv Thm.prop_of (Goal.protect 0 Drule.dummy_thm) orelse
      exists (Term.exists_Const (fn (c', _) => c' = c)) (Thm.prems_of st)
    then all_tac st
    else
      error ("No subgoal mentions " ^ c ^ ":\n" ^
        cat_lines
          (map (Protocol_Message.clean_output o Syntax.string_of_term ctxt) (Thm.prems_of st)));
  fun has_fact ctxt name = can (Proof_Context.get_thms ctxt) name;
\<close>


section \<open>No clause is marked\<close>

text \<open>The obligation is stated on the values given: stage one reads the instance that is
  declared.  Afterwards the user's simp leaves every leaf on the instance.\<close>

concept_instance tr0: monoid where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  apply (tactic \<open>without "Core_Test_Transparent.tr0"\<close>)
  by (auto simp: algebra_simps)

ML \<open>
  val _ = simp_keeps \<^context> "monoid.carrier tr0";
  val _ = simp_keeps \<^context> "monoid.mult tr0 x y";
  val _ = simp_keeps \<^context> "monoid.one tr0";
\<close>

text \<open>The equation of each leaf has a name, x.f, and is in no simpset.\<close>

lemma "monoid.carrier tr0 = UNIV" by (simp only: tr0.carrier)
lemma "monoid.mult tr0 x y = x + y" by (simp only: tr0.mult)
lemma "monoid.one tr0 = 0" by (simp only: tr0.one)
lemma "monoid.one tr0 + 1 = 1" by (simp add: tr0.one)

text \<open>The trigger offers Sledgehammer the equation by its name.\<close>

ML \<open>
  val _ =
    \<^assert> (Sledgehammer_MePo.mepo_suggested_facts_with_origin \<^context>
        (Sledgehammer_Commands.default_params \<^theory> []) 20 NONE []
        \<^prop>\<open>monoid.one tr0 + 1 = 1\<close> []
      |> exists (fn (((name, _), _), origin) =>
        origin = Sledgehammer_MePo.From_Trigger andalso name = "tr0.one"));
\<close>

text \<open>The names are there in the proof of the obligation.\<close>

concept_instance tr5: monoid where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"
  using tr5.one by (auto simp: algebra_simps)

text \<open>An instance in a concept, as group.sub of Core_Test but with no clause marked: the
  obligation is stated on the values given all the same.\<close>

concept_instance (in group) sub0: group
  where carrier = "H"
    mult = "monoid.mult (group.monoid \<S>)"
    one = "monoid.one (group.monoid \<S>)"
    inv = "group.inv \<S>"
  if closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult (group.monoid \<S>) x y \<in> H"
    and one_in: "monoid.one (group.monoid \<S>) \<in> H"
    and inv_in: "\<And>x. x \<in> H \<Longrightarrow> group.inv \<S> x \<in> H"
    and subset: "H \<subseteq> monoid.carrier (group.monoid \<S>)"
  for H :: "'a set"
  apply (tactic \<open>left (7, 0) \<^context>\<close>)
  apply (tactic \<open>without "Core_Test_Transparent.group.sub0"\<close>)
  by (simp_all add: closed one_in inv_in subsetD[OF subset]
    monoid.assoc[OF group.monoid[OF group_axiom]] group.monoid[OF group_axiom]
    group.l_inv[OF group_axiom])

ML \<open>
  val _ = simp_keeps \<^context> "monoid.carrier (group.monoid (group.sub0 G H))";
\<close>

text \<open>An instance with a condition, and one in a concept: the equations have no premise.\<close>

lemma "monoid.one (capped n) = 0" by (simp only: capped.one)
lemma "monoid.carrier (group.monoid (group.sub0 G H)) = H" by (simp only: group.sub0.carrier)


section \<open>Some clauses are marked\<close>

concept_instance tr1: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0"
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  apply (tactic \<open>without "Core_Test_Transparent.tr1"\<close>)
  by (auto simp: algebra_simps)

ML \<open>
  val _ = simp_gives \<^context> "monoid.carrier tr1" "UNIV :: int set";
  val _ = simp_gives \<^context> "monoid.mult tr1 x y" "x + y :: int";
  val _ = simp_keeps \<^context> "monoid.one tr1";
\<close>

lemma "monoid.one tr1 = 0" by (simp only: tr1.one)


section \<open>An instance of its own type from another\<close>

text \<open>Not marked: the user's simp leaves it as it is, views and leaves; each leaf has a name,
  whose equation gives the leaf of the source.\<close>

concept_instance tr2: monoid = tr1
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ = simp_keeps \<^context> "monoid.carrier tr2";
  val _ = simp_keeps \<^context> "monoid.one tr2";
\<close>

lemma "monoid.one tr2 = monoid.one tr1" by (simp only: tr2.one)

text \<open>Marked: the leaves go to the source, and on by the marks of the source.\<close>

concept_instance tr3: monoid = tr1 (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ = simp_gives \<^context> "monoid.carrier tr3" "UNIV :: int set";
  val _ = simp_gives \<^context> "monoid.one tr3" "monoid.one tr1";
\<close>


section \<open>A part from another instance\<close>

text \<open>The part is always the instance that gives it; what the obligation says of the values
  of that instance follows the marks of that instance, as the user's simp reads them: here
  none.  The leaves below the part have no names; the inverse has one.\<close>

concept_instance tr4: group where monoid = tr0  inv = "uminus"
  apply (tactic \<open>left (2, 0) \<^context>\<close>)
  apply (tactic \<open>with_const \<^context> "Core_Test_Transparent.tr0"\<close>)
  by (auto simp: tr0.carrier tr0.mult tr0.one)

ML \<open>
  val _ = simp_gives \<^context> "group.monoid tr4" "tr0";
  val _ = simp_gives \<^context> "monoid.one (group.monoid tr4)" "monoid.one tr0";
  val _ = simp_keeps \<^context> "group.inv tr4";
  val _ = \<^assert> (has_fact \<^context> "tr4.inv");
  val _ = \<^assert> (not (has_fact \<^context> "tr4.one"));
  val _ = \<^assert> (not (has_fact \<^context> "tr4.monoid.one"));
\<close>

lemma "group.inv tr4 = uminus" by (simp only: tr4.inv)


section \<open>A term that gives the fields and is a condition\<close>

text \<open>The term after = is a source of the instance's own type: not marked, the instance stays
  as it is; marked, it goes to the source, and on by the marks of the source.\<close>

concept_instance tra: group = tr4 if s: tr4
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ = simp_keeps \<^context> "group.monoid tra";
  val _ = simp_keeps \<^context> "group.inv tra";
\<close>

lemma "group.inv tra = group.inv tr4" by (simp only: tra.inv)

concept_instance trb: group = tr4 (transparent) if s: tr4
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ = simp_gives \<^context> "group.monoid trb" "tr0";
  val _ = simp_gives \<^context> "group.inv trb" "group.inv tr4";
\<close>

text \<open>The short form not marked and a clause marked: that clause's leaf unfolds, the rest stays.\<close>

concept_instance trz: group = tr4 where inv = "uminus" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>
  val _ = simp_gives \<^context> "group.inv trz" "uminus :: int \<Rightarrow> int";
  val _ = simp_keeps \<^context> "group.monoid trz";
\<close>


section \<open>An alias in the obligation\<close>

text \<open>A refinement of group.  Its instance from zg, not marked, has its obligation stated on the
  values of zg all the same: only commutativity is left.  One from that instance leaves nothing.\<close>

concept 'a tcg = "'a group"
  + assumes tcomm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"

concept_instance tcg0: tcg = zg
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  apply (tactic \<open>without "Core_Test_Transparent.tcg0"\<close>)
  by (auto simp: algebra_simps)

concept_instance tcg1: tcg = tcg0
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done


section \<open>A member of a family\<close>

text \<open>The obligation of a member is stated on the values of the members that it continues,
  marked or not.\<close>

concept_family trf

concept_instance trf: monoid where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

concept_instance trf: group where inv = "uminus"
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  apply (tactic \<open>without "Core_Test_Transparent.trf.monoid"\<close>)
  by auto

text \<open>A member that defines no constant: its obligation is stated on the member that it
  continues, and so on the values of the family.\<close>

concept_instance trf: tcg
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  apply (tactic \<open>without "Core_Test_Transparent.trf.monoid"\<close>)
  apply (tactic \<open>without "Core_Test_Transparent.trf.group"\<close>)
  by (auto simp: algebra_simps)


section \<open>Rewrites on a leaf that does not unfold\<close>

text \<open>An equation that restates the value of such a leaf, or gives another value, is kept: the
  user's simp does not know the value.  A later declaration that gives the leaf through the
  instance and again in a clause of its own then finds the values different.  So is an equation
  on a view of an alias that is not marked.\<close>

ML \<open>
  val thy = \<^theory>;
  fun warned f x =
    let val (msg, warnings) = capturing "The rewriting" f x
    in (check msg "no error"; cat_lines warnings) end;
  fun declared concept clauses eq =
    complaint thy ("concept_instance e: " ^ concept ^ clauses ^ "\n  rewrites \"" ^ eq ^ "\"");
  val on_leaves =
    declared "monoid" " where carrier = \"UNIV :: int set\"  mult = \"(+)\"  one = \"0\"";
  val _ = check (warned on_leaves "monoid.carrier e = UNIV") "";
  val _ = check (warned on_leaves "monoid.carrier e = {x. True}") "";
  val _ = check (warned (declared "group" " = tr4") "group.monoid e = tr0") "";
\<close>

concept_instance rw1: monoid where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"
  rewrites "monoid.carrier rw1 = {x. True}"
  by (auto simp: algebra_simps rw1.carrier)

ML \<open>
  val _ =
    \<^assert> (String.isPrefix "The same component \"carrier\" of \"e\" is given different values"
      (complaint \<^theory>
        "concept_instance e: group where monoid = rw1  carrier = \"UNIV :: int set\"  inv = \"uminus\""));
\<close>


section \<open>The word transparent\<close>

text \<open>It is no keyword: a field may have that name.\<close>

concept 'a tc = transparent :: 'a

concept_instance tc0: tc where transparent = "0 :: nat" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

lemma "tc.transparent tc0 = 0" by simp


section \<open>Errors\<close>

ML \<open>
  val thy = \<^theory>;
  val fields = " where carrier = \"UNIV :: int set\"  mult = \"(+)\"  one = \"0\"";

  (*anything else in the parentheses, the mark twice, or the parenthesis left open: the
    approved text, at the token that does not fit, here on the second line*)
  val _ =
    [fields ^ "\n(foo)", fields ^ " (transparent)\n(transparent)", " = tr0\n(simp)"]
    |> List.app (fn rest =>
      let val msg = complaint thy ("concept_instance e: monoid" ^ rest)
      in check msg instance_syntax; \<^assert> (places_of msg = ["2"]) end);
  val _ =
    check (complaint thy ("concept_instance e: monoid" ^ fields ^ " (transparent")) instance_syntax;

  (*the names of the leaves of the concept, as one word, are those of the equations of the
    leaves (7.5)*)
  val _ = check (complaint thy ("concept_instance e: monoid" ^ fields ^ " if one: \"True\""))
    "The name \"one\" is reserved and cannot be used as the name of an assumption";
  (*name: term after where is no clause: the approved text, at the name, first or after a clause*)
  val _ =
    [" where\ng: tr4", fields ^ "\ng: tr4"]
    |> List.app (fn rest =>
      let val msg = complaint thy ("concept_instance e: monoid" ^ rest)
      in check msg instance_syntax; \<^assert> (places_of msg = ["2"]) end);
  val _ = check (complaint thy ("concept_instance e: group = tr4 if inv: \"True\""))
    "The name \"inv\" is reserved and cannot be used as the name of an assumption";
  val _ = check (complaint thy ("concept_instance e: monoid" ^ fields ^ " rewrites mult: \"True\""))
    "The name \"mult\" is reserved and cannot be used as the name of a rewrite equation";
\<close>

end
