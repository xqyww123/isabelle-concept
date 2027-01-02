(*tests of the command concept on the type layer without record extension*)
theory Command_Test
  imports Concept.Concept
begin

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
    and assoc: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> z \<in> carrier \<Longrightarrow> mult (mult x y) z = mult x (mult y z)"
    and unit [simp]: "one \<in> carrier" "x \<in> carrier \<Longrightarrow> mult one x = x" "x \<in> carrier \<Longrightarrow> mult x one = x"
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
  + assumes inv_closed: "x \<in> carrier \<Longrightarrow> inv x \<in> carrier"
    and l_inv: "x \<in> carrier \<Longrightarrow> mult (inv x) x = one"
concept 'a order = carrier :: "'a set" + le :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes refl: "x \<in> carrier \<Longrightarrow> le x x"
concept 'a ordered_group = "'a group" + ord: "'a order" where carrier = carrier + bound :: 'a
  + assumes mono: "order.le ord x y \<Longrightarrow> order.le ord (mult x z) (mult y z)"
concept 'a comm_group = "'a group"
  + assumes comm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"
text \<open>an assumption on the structure itself, and one on the structure under the view of a major
  parent\<close>
concept 'a comm_group2 = "'a group" + assumes cg: "comm_group \<S>"
concept 'a cog = "'a ordered_group" + assumes cg: "comm_group (ordered_group.group \<S>)"

text \<open>the attributes of the assumptions of a header are applied\<close>
lemma "monoid G \<Longrightarrow> monoid.one G \<in> monoid.carrier G" by simp

text \<open>the predicates and their rules\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  (*a term in Isabelle's own printing, without the uncheck phases of packages; a theorem by its
    proposition*)
  fun show_term t =
    Protocol_Message.clean_output (Pretty.unformatted_string_of
      (Syntax.unparse_term ctxt (singleton (Proof_Context.standard_term_uncheck ctxt) t)));
  val show = show_term o Thm.prop_of;
  (*a theorem as Isabelle prints it to the user*)
  fun printed th =
    Protocol_Message.clean_output (Pretty.unformatted_string_of (Thm.pretty_thm ctxt th));
  fun check actual expected =
    if actual = expected then () else error ("Unexpected text:\n" ^ actual);
  fun fact name = show (Global_Theory.get_thm thy name);
  val concept = \<^const_name>\<open>concept\<close>;
  fun kinds c =
    #components (Concept_Package.the_concept thy c) |> map_filter (fn {kind, ...} =>
      (case kind of Concept_Package.Plain => NONE | _ => SOME kind));
  fun distance c d = Option.map #distance (Concept_Package.entailment thy c d);

  (*without a major parent the first conjunct is the predicate concept; a major parent is on
    its view, or on the structure itself for a concept without a type of its own.  The first as
    the user sees it: a field on the structure in the notation of concepts*)
  val _ = check (printed (#def (Concept_Package.the_concept thy \<^const_name>\<open>order\<close>)))
    "order ?\<S> \<equiv> concept ?\<S> \<and> (\<forall>x. x \<in> carrier\<^bsub>?\<S>\<^esub> \<longrightarrow> le\<^bsub>?\<S>\<^esub> x x)";
  val _ = check (show (#def (Concept_Package.the_concept thy \<^const_name>\<open>comm_group\<close>)))
    ("comm_group ?\<S> \<equiv> Command_Test.group ?\<S> \<and> (\<forall>x y. x \<in> monoid.carrier (group.monoid ?\<S>) \<longrightarrow> " ^
      "y \<in> monoid.carrier (group.monoid ?\<S>) \<longrightarrow> " ^
      "monoid.mult (group.monoid ?\<S>) x y = monoid.mult (group.monoid ?\<S>) y x)");
  val _ = check (fact "Command_Test.group.monoid") "Command_Test.group ?\<S> \<Longrightarrow> Command_Test.monoid (group.monoid ?\<S>)";
  val _ = check (fact "Command_Test.comm_group.group") "comm_group ?\<S> \<Longrightarrow> Command_Test.group ?\<S>";
  val _ = check (fact "Command_Test.ordered_group.group")
    "ordered_group ?\<S> \<Longrightarrow> Command_Test.group (ordered_group.group ?\<S>)";
  val _ = check (fact "Command_Test.ordered_group.ord")
    "ordered_group ?\<S> \<Longrightarrow> order (ordered_group.ord ?\<S>)";
  val _ = check (fact "Command_Test.cog.cg") "cog ?\<S> \<Longrightarrow> comm_group (ordered_group.group ?\<S>)";
  val _ = \<^assert> (is_none (try (Global_Theory.get_thm thy) "Command_Test.monoid.concept"));
  (*concept (C.q ?S) of a view with a qualifier, as C.q.concept at the name of the concept; none
    for the view of the major parent*)
  val _ = check (fact "Command_Test.ordered_group.ord.concept") "concept (ordered_group.ord ?\<S>)";
  val _ =
    \<^assert> (is_none (try (Global_Theory.get_thm thy) "Command_Test.ordered_group.group.concept"));
  fun offset_of space name = Position.offset_of (Name_Space.the_entry_pos space name);
  val pos = offset_of (Sign.const_space thy) \<^const_name>\<open>ordered_group\<close>;
  val _ =
    \<^assert> (is_some pos andalso
      offset_of (Global_Theory.fact_space thy) "Command_Test.ordered_group.ord.concept" = pos);

  val _ = \<^assert> (kinds \<^const_name>\<open>monoid\<close> = [Concept_Package.Major concept]);
  val _ = \<^assert> (kinds \<^const_name>\<open>group\<close> = [Concept_Package.View (\<^const_name>\<open>group.monoid\<close>, \<^const_name>\<open>monoid\<close>)]);
  val _ = \<^assert> (kinds \<^const_name>\<open>comm_group\<close> = [Concept_Package.Major \<^const_name>\<open>group\<close>]);
  val _ =
    \<^assert> (kinds \<^const_name>\<open>ordered_group\<close> =
      [Concept_Package.View (\<^const_name>\<open>ordered_group.group\<close>, \<^const_name>\<open>group\<close>),
       Concept_Package.View (\<^const_name>\<open>ordered_group.ord\<close>, \<^const_name>\<open>order\<close>)]);
  val _ =
    \<^assert> (kinds \<^const_name>\<open>comm_group2\<close> =
      [Concept_Package.Major \<^const_name>\<open>group\<close>,
       Concept_Package.Edge (\<^const_name>\<open>comm_group\<close>, [])]);
  val _ =
    \<^assert> (kinds \<^const_name>\<open>cog\<close> =
      [Concept_Package.Major \<^const_name>\<open>ordered_group\<close>,
       Concept_Package.Edge (\<^const_name>\<open>comm_group\<close>, [\<^const_name>\<open>ordered_group.group\<close>])]);

  (*the table of entailments has the steps on one structure only: inside a type, and from
    every concept to the predicate concept, one step from a concept with a type of its own*)
  val _ = \<^assert> (distance \<^const_name>\<open>monoid\<close> concept = SOME 1);
  val _ = \<^assert> (distance \<^const_name>\<open>group\<close> concept = SOME 1);
  val _ = \<^assert> (distance \<^const_name>\<open>group\<close> \<^const_name>\<open>monoid\<close> = NONE);
  val _ = \<^assert> (distance \<^const_name>\<open>comm_group\<close> \<^const_name>\<open>group\<close> = SOME 1);
  val _ = \<^assert> (distance \<^const_name>\<open>comm_group\<close> concept = SOME 2);
  val _ = \<^assert> (distance \<^const_name>\<open>comm_group2\<close> \<^const_name>\<open>comm_group\<close> = SOME 1);
  (*an ancestor by two ways, the shorter first in the header: the shorter way is kept*)
  val _ = \<^assert> (distance \<^const_name>\<open>comm_group2\<close> \<^const_name>\<open>group\<close> = SOME 1);
  val _ = \<^assert> (distance \<^const_name>\<open>comm_group2\<close> concept = SOME 2);
  val _ = \<^assert> (distance \<^const_name>\<open>cog\<close> \<^const_name>\<open>ordered_group\<close> = SOME 1);
  val _ = \<^assert> (distance \<^const_name>\<open>cog\<close> \<^const_name>\<open>comm_group\<close> = NONE);
  val _ = check (show (#entailment (the (Concept_Package.entailment thy \<^const_name>\<open>group\<close> concept))))
    "Command_Test.group ?\<S> \<Longrightarrow> concept ?\<S>";

  (*the rule of construction has the conjuncts as its premises*)
  val _ = check (show (#construction (Concept_Package.the_concept thy \<^const_name>\<open>comm_group2\<close>)))
    "\<lbrakk>Command_Test.group ?\<S>; comm_group ?\<S>\<rbrakk> \<Longrightarrow> comm_group2 ?\<S>";
  val construction = #construction (Concept_Package.the_concept thy \<^const_name>\<open>ordered_group\<close>);
  val _ =
    \<^assert> (take 2 (map show_term (Thm.prems_of construction)) =
      ["Command_Test.group (ordered_group.group ?\<S>)", "order (ordered_group.ord ?\<S>)"]);
\<close>

text \<open>equality: for a concept with a type of its own, declared as intro?\<close>

lemma
  assumes "group x" and "group y"
    and "monoid.carrier (group.monoid x) = monoid.carrier (group.monoid y)"
    and "monoid.mult (group.monoid x) = monoid.mult (group.monoid y)"
    and "monoid.one (group.monoid x) = monoid.one (group.monoid y)"
    and "group.inv x = group.inv y"
  shows "x = y"
  using assms by (rule group.equality)

lemma
  assumes "ordered_group x" and "ordered_group y"
    and "monoid.carrier (group.monoid (ordered_group.group x)) =
      monoid.carrier (group.monoid (ordered_group.group y))"
    and "monoid.mult (group.monoid (ordered_group.group x)) =
      monoid.mult (group.monoid (ordered_group.group y))"
    and "monoid.one (group.monoid (ordered_group.group x)) =
      monoid.one (group.monoid (ordered_group.group y))"
    and "group.inv (ordered_group.group x) = group.inv (ordered_group.group y)"
    and "ordered_group.ord x = ordered_group.ord y"
    and "ordered_group.bound x = ordered_group.bound y"
  shows "x = y"
proof (rule)
  show "ordered_group x" "ordered_group y" by fact+
qed (fact assms)+

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (is_none (try (Global_Theory.get_thm thy) "Command_Test.comm_group.equality"));
\<close>

text \<open>a block: at the declaration and opened again; the short names of the facts of the concepts
  along the parent edges are found\<close>

concept 'a pointed = "'a monoid" + pt :: 'a + assumes pt_in: "pt \<in> carrier"
begin
lemma short_names: "pointed.pt \<S> \<in> monoid.carrier (pointed.monoid \<S>)"
  by (rule pt_in) (rule pointed_axiom)
lemma axioms_intro: "pointed \<S>" by safe
end
context pointed begin
lemma from_ancestor: "monoid.one (pointed.monoid \<S>) \<in> monoid.carrier (pointed.monoid \<S>)"
  by (rule unit) (rule monoid[OF pointed_axiom])
definition dbl :: "'a \<Rightarrow> 'a" where "dbl x = monoid.mult (pointed.monoid \<S>) x x"
end
lemma (in pointed) outside: "pointed.pt \<S> \<in> monoid.carrier (pointed.monoid \<S>)"
  by (rule pt_in) (rule pointed_axiom)

text \<open>the concept in whose block a context lies: in the block and in a context nested in it;
  none outside\<close>
context pointed begin
ML \<open>val _ = \<^assert> (Concept_Package.block_of \<^context> = SOME \<^const_name>\<open>pointed\<close>)\<close>
ML \<open>val _ = \<^assert> (Concept_Package.place_of \<^context> = Concept_Package.In_Concept \<^const_name>\<open>pointed\<close>)\<close>
context fixes x :: 'a begin
ML \<open>val _ = \<^assert> (Concept_Package.block_of \<^context> = SOME \<^const_name>\<open>pointed\<close>)\<close>
end
end
ML \<open>val _ = \<^assert> (is_none (Concept_Package.block_of \<^context>))\<close>

text \<open>the fact of the block is noted in a context that lies in the block already, and in the
  header where the theory has auto_apply_templates_at_context on: a function on the facts that a
  context indexes, as the template rules package has, finds both there\<close>

ML \<open>val at_block_fact = Unsynchronized.ref ([]: (string option * bool) list)\<close>
setup \<open>
  Context.theory_map (Proof_Context.Indexed_Facts.add 901 (fn ths => fn ctxt =>
    (if exists (fn th =>
        (case Thm.prop_of th of
          \<^Const_>\<open>Trueprop for \<open>Const (c, _) $ _\<close>\<close> => c = \<^const_name>\<open>pointed\<close>
        | _ => false)) ths
     then
       at_block_fact :=
         (Concept_Package.block_of ctxt, Proof_Context.is_header ctxt) :: ! at_block_fact
     else ();
     ctxt)))
\<close>
ML \<open>
  fun seen_at_block_fact header =
    let val seen = ! at_block_fact before at_block_fact := [] in
      not (null seen) andalso
        forall (fn x => x = (SOME \<^const_name>\<open>pointed\<close>, header)) seen
    end;
\<close>
context pointed begin end
ML \<open>val _ = \<^assert> (seen_at_block_fact false)\<close>
declare [[auto_apply_templates_at_context]]
context pointed begin
ML \<open>val _ = \<^assert> (not (Proof_Context.is_header \<^context>))\<close>
end
declare [[auto_apply_templates_at_context = false]]
setup \<open>Context.theory_map (Proof_Context.Indexed_Facts.remove' (901, \<^theory>))\<close>
ML \<open>val _ = \<^assert> (seen_at_block_fact true)\<close>

text \<open>where the attributes are given a theorem that is not the stored one, the premises that stand in
  front of it when it is stored: with them it is the stored theorem, up to local definitions, which
  the store expands; the stored theorem itself has none coming.  At a lemma of a block, in an
  unnamed context in it, in one with a local definition, which is no premise, at a definition,
  stored without the premise of the block, and at an assumption of a header.  Where Pure evaluates
  the attributes of lemmas, declare or bundle in a block: a fact by its name, which has none; one
  with the premise of the block as its hyp, which gets it back; one with an assumption of an unnamed
  context, which leaves as a result; one with the premise of the block in such a context, which gets
  only that.  In an unnamed context in another, and where a declaration gives the attribute a fact
  of such a context\<close>

ML \<open>val coming_seen = Unsynchronized.ref ([]: (term list option * term) list)\<close>
attribute_setup coming_seen = \<open>
  Scan.succeed (Thm.declaration_attribute (fn th => fn context =>
    let val coming = Concept_Package.coming_premises (Context.proof_of context) th in
      coming_seen := (Option.map (map Thm.term_of) coming, Thm.prop_of th) :: ! coming_seen;
      context
    end))
\<close>
ML \<open>
  (*the stored theorem has n premises; each application is given it, with none coming, or a theorem
    with premises coming, as check says; both are there*)
  fun seen_coming_as check n =
    let
      val seen = ! coming_seen before coming_seen := [];
      val (stored, coming) = List.partition (is_none o #1) seen;
      val stored_prop = #2 (hd stored);
    in
      not (null coming) andalso length (Logic.strip_imp_prems stored_prop) = n andalso
      forall (fn (_, t) => t aconv stored_prop) stored andalso
      forall (fn (As, t) => check (the As, t) stored_prop) coming
    end;
  (*with the premises in front, the stored proposition up to the variables that the export makes
    schematic*)
  fun as_stored thy (As, t) stored_prop =
    let
      val varify =
        Term.map_aterms (fn Free (x, T) => Var ((x, 0), T) | t => t) #>
        Term.map_types (Term.map_atyps (fn TFree (a, S) => TVar ((a, 0), S) | T => T));
    in Pattern.equiv thy (varify (Logic.list_implies (As, t)), varify stored_prop) end;
  fun seen_coming thy = seen_coming_as (as_stored thy);
  (*none coming, at a definition, whose local form has the local constant*)
  fun seen_none_coming () = seen_coming_as (fn (As, _) => K (null As)) 0;
  (*where nothing gives the theorem as stored afterwards (bundle): the first answer*)
  fun first_coming thy stored_prop =
    (case rev (! coming_seen) before coming_seen := [] of
      (SOME As, t) :: _ => as_stored thy (As, t) stored_prop
    | _ => false);
\<close>
context pointed begin
lemma coming_lemma [coming_seen]: "pt = pt" by (rule refl)
ML \<open>val _ = \<^assert> (seen_coming \<^theory> 1)\<close>
context fixes k :: 'a assumes k: "k = pt" begin
lemma coming_unnamed [coming_seen]: "pt = k" by (rule k[symmetric])
ML \<open>val _ = \<^assert> (seen_coming \<^theory> 2)\<close>
lemmas coming_k [coming_seen] = k
ML \<open>val _ = \<^assert> (seen_coming \<^theory> 2)\<close>
lemmas coming_nested [coming_seen] = coming_lemma[OF pointed_axiom]
ML \<open>val _ = \<^assert> (seen_coming \<^theory> 1)\<close>
context fixes l :: 'a assumes l: "l = k" begin
lemma coming_two [coming_seen]: "pt = l" by (simp only: l k)
ML \<open>val _ = \<^assert> (seen_coming \<^theory> 3)\<close>
lemmas coming_outer [coming_seen] = k
ML \<open>val _ = \<^assert> (seen_coming \<^theory> 3)\<close>
lemmas coming_two_nested [coming_seen] = coming_lemma[OF pointed_axiom]
ML \<open>val _ = \<^assert> (seen_coming \<^theory> 1)\<close>
end
declaration \<open>
  let val [att] = map (Attrib.attribute \<^context>) @{attributes [coming_seen]} in
    fn phi => Thm.attribute_declaration att (Morphism.thm phi @{thm coming_unnamed})
  end
\<close>
ML \<open>val _ = \<^assert> (seen_coming \<^theory> 2)\<close>
end
context fixes k :: 'a defines k_def: "k \<equiv> pt" begin
lemma coming_defined [coming_seen]: "pt = pt" by (rule refl)
ML \<open>val _ = \<^assert> (seen_coming \<^theory> 1)\<close>
end
definition coming_dv where coming_def [coming_seen]: "coming_dv = pt"
ML \<open>val _ = \<^assert> (seen_none_coming ())\<close>
declare coming_lemma [coming_seen]
ML \<open>val _ = \<^assert> (seen_coming \<^theory> 1)\<close>
lemmas coming_local [coming_seen] = coming_lemma[OF pointed_axiom]
ML \<open>val _ = \<^assert> (seen_coming \<^theory> 1)\<close>
bundle coming_bundle = coming_lemma[OF pointed_axiom, coming_seen]
ML \<open>
  val _ =
    \<^assert> (first_coming \<^theory>
      (Thm.prop_of (the_single (maps #1
        (Bundle.get \<^context> (Bundle.check \<^context> ("coming_bundle", Position.none)))))))
\<close>
end
concept 'a pcoming = carrier :: "'a set" + assumes nonempty [coming_seen]: "carrier \<noteq> {}"
ML \<open>val _ = \<^assert> (seen_coming \<^theory> 1)\<close>

text \<open>a theorem that carries the tag of forward_format as it leaves a block: its concept premises
  behind its major premises again, the tag kept; one without the tag as before.  The tag comes
  through xOF, which keeps it and is not applied again to the stored theorem: noted again
  (lemmas, declare) with the premise of the block as its only hyp; as a result, where a hyp of an
  unnamed context comes too; and by the morphism by which the arguments of attributes leave.
  Last the form of a result with the attribute, which acts again on the stored theorem, in an
  unnamed context that assumes P: P counts as a major premise\<close>

ML \<open>val ff_seen = Unsynchronized.ref ([]: (bool * thm) list)\<close>
attribute_setup ff_seen = \<open>
  Scan.succeed (Thm.declaration_attribute (fn th => fn context =>
    (ff_seen := (Context.cases (K true) (K false) context, th) :: ! ff_seen; context)))
\<close>
context pointed begin
lemma ff_rule: "x \<in> carrier \<Longrightarrow> x \<in> carrier" by assumption
lemmas ff_moved = ff_rule [forward_format]
lemmas ff_tagged = ff_moved [xOF _ pointed_axiom]
  and ff_plain = ff_rule [xOF pointed_axiom]
declare ff_moved [xOF _ pointed_axiom, ff_seen]
lemma ff_two: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> x \<in> carrier" by assumption
lemmas ff_two_moved = ff_two [forward_format]
context fixes y :: 'a assumes py: "y \<in> carrier" begin
lemmas ff_result = ff_two_moved [xOF _ py pointed_axiom]
end
ML \<open>
  val ff_left =
    Morphism.thm
      (Concept_Package.Global_Facts.morphism (SOME (Thm.prop_of @{thm pointed_axiom})) \<^context>)
      @{thm ff_moved [xOF _ pointed_axiom]};
  val _ =
    \<^assert> (Rule_Cases.is_forward_format ff_left andalso
      map (fn A => is_some (Concept_Package.dest_fact \<^theory> A)) (Thm.prems_of ff_left) =
        [false, true]);
\<close>
context fixes P :: bool assumes p: P begin
lemma ff_cases [forward_format]: assumes a: "x \<in> carrier" obtains "x \<in> carrier"
  using a by (rule that)
end
end
ML \<open>
  fun pointed_premises th =
    map (fn A => is_some (Concept_Package.dest_fact \<^theory> A)) (Thm.prems_of th);
  fun moved th = Rule_Cases.is_forward_format th andalso pointed_premises th = [false, true];
  val get = Proof_Context.get_thm \<^context>;
  val (_, declared) = the (find_first #1 (! ff_seen));
  val _ = \<^assert> (moved (get "pointed.ff_moved"));
\<close>
ML \<open>val _ = \<^assert> (moved (get "pointed.ff_tagged"))\<close>
ML \<open>val _ = \<^assert> (moved declared)\<close>
ML \<open>
  val _ =
    \<^assert> (Rule_Cases.is_forward_format (get "pointed.ff_result") andalso
      pointed_premises (get "pointed.ff_result") = [false, false, true]);
\<close>
ML \<open>
  val _ =
    \<^assert> (not (Rule_Cases.is_forward_format (get "pointed.ff_plain")) andalso
      pointed_premises (get "pointed.ff_plain") = [true, false]);
  val cases = get "pointed.ff_cases";
  val _ =
    \<^assert> (Rule_Cases.is_forward_format cases andalso
      pointed_premises cases = [false, false, true, false] andalso
      Rule_Cases.get_consumes cases = 3);
\<close>

text \<open>where a context lies, one of three: the block of a concept (above, with the same slot), the
  context of an instance, which the target puts there and concept C's tests cover, or neither\<close>

ML \<open>
  val _ = \<^assert> (Concept_Package.place_of \<^context> = Concept_Package.Outside);
\<close>

context cog begin
text \<open>through an assumption under a view, then a major parent on the structure itself\<close>
lemma "x \<in> monoid.carrier (group.monoid (ordered_group.group \<S>)) \<Longrightarrow>
    y \<in> monoid.carrier (group.monoid (ordered_group.group \<S>)) \<Longrightarrow>
    monoid.mult (group.monoid (ordered_group.group \<S>)) x y =
      monoid.mult (group.monoid (ordered_group.group \<S>)) y x"
  by (rule comm) (rule cg[OF cog_axiom])
end

text \<open>in the block, the fact concept (C.q ?S) by its short name\<close>
context ordered_group begin
lemma "concept (ordered_group.ord \<S>)" by (rule ord.concept)
end

text \<open>theorems stored as a fact of a concept: under its name, at its position; by the short
  name in its block\<close>
ML \<open>
  val thy =
    Concept_Package.note_fact \<^const_name>\<open>order\<close> (Binding.name "extra") @{thms refl}
      \<^theory>;
  val stored = Global_Theory.get_thms thy "Command_Test.order.extra";
  val _ = \<^assert> (map Thm.prop_of stored = [Thm.prop_of @{thm refl}]);
  val _ = \<^assert> (is_none (try (Global_Theory.get_thms thy) "extra"));
  val pos = offset_of (Sign.const_space thy) \<^const_name>\<open>order\<close>;
  val _ =
    \<^assert> (is_some pos andalso
      offset_of (Global_Theory.fact_space thy) "Command_Test.order.extra" = pos);
  val lthy = Named_Target.init_cmd [] ("order", Position.none) thy;
  val _ = \<^assert> (map Thm.prop_of (Proof_Context.get_thms lthy "extra") = map Thm.prop_of stored);
\<close>

text \<open>what a structure term presupposes, and what a concept fact gives along parent edges\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val concept = \<^const_name>\<open>concept\<close>;
  val read = Syntax.read_term ctxt;
  fun rows C = Concept_Package.ancestor_names thy C;
  fun given C w u = sort_strings (Concept_Package.given_along_parent_edges rows thy (C, w) u);
  val G = read "G :: 'a ordered_group";
  val group_G = read "ordered_group.group (G :: 'a ordered_group)";
  val monoid_G = read "group.monoid (ordered_group.group (G :: 'a ordered_group))";

  (*layer by layer down the views; a variable presupposes nothing*)
  val _ =
    \<^assert> (Concept_Package.presupposed thy monoid_G =
      [(\<^const_name>\<open>group\<close>, group_G), (\<^const_name>\<open>ordered_group\<close>, G)]);
  val _ = \<^assert> (null (Concept_Package.presupposed thy G));
  val _ =
    \<^assert> (Concept_Package.presupposed thy (read "ordered_group.ord (G :: 'a ordered_group)") =
      [(\<^const_name>\<open>ordered_group\<close>, G)]);

  val og = \<^const_name>\<open>ordered_group\<close>;
  val _ = \<^assert> (given og G G = sort_strings [og, concept]);
  val _ = \<^assert> (given og G group_G = sort_strings [\<^const_name>\<open>group\<close>, concept]);
  val _ = \<^assert> (given og G monoid_G = sort_strings [\<^const_name>\<open>monoid\<close>, concept]);
  val _ =
    \<^assert> (given og G (read "ordered_group.ord (G :: 'a ordered_group)") =
      sort_strings [\<^const_name>\<open>order\<close>, concept]);
  (*through a step on the structure itself, then the view of the major parent and the
    assumption under it*)
  val _ =
    \<^assert> (given \<^const_name>\<open>cog\<close> G group_G =
      sort_strings [\<^const_name>\<open>group\<close>, \<^const_name>\<open>comm_group\<close>, concept]);
  val _ =
    \<^assert> (given \<^const_name>\<open>cog\<close> G monoid_G =
      sort_strings [\<^const_name>\<open>monoid\<close>, concept]);
  (*a term that is not the structure under views*)
  val _ = \<^assert> (null (given og G (read "group.monoid (K :: 'a group)")));
  val _ = \<^assert> (null (given \<^const_name>\<open>group\<close> group_G G));

  (*the rules that it walks: those of the views of a concept, that of its major parent included,
    and of its assumptions under views of major parents; none for what holds of the structure
    itself*)
  fun on_views C =
    map (fn {concept, views, ...} => (concept, views)) (Concept_Package.view_rules thy C);
  val _ =
    \<^assert> (on_views og =
      [(\<^const_name>\<open>group\<close>, [\<^const_name>\<open>ordered_group.group\<close>]),
       (\<^const_name>\<open>order\<close>, [\<^const_name>\<open>ordered_group.ord\<close>])]);
  val _ =
    \<^assert> (on_views \<^const_name>\<open>cog\<close> =
      [(\<^const_name>\<open>comm_group\<close>, [\<^const_name>\<open>ordered_group.group\<close>])]);
  val _ = \<^assert> (null (on_views \<^const_name>\<open>comm_group\<close>));
  val [{rule, ...}] = Concept_Package.view_rules thy \<^const_name>\<open>cog\<close>;
  val _ = check (show rule) "cog ?\<S> \<Longrightarrow> comm_group (ordered_group.group ?\<S>)";

  (*the parent edges of a concept: its major parent, on the structure or under its view, and its
    assumptions on the structure or under views of major parents; neither a view with a
    qualifier nor the base*)
  val edges = Concept_Package.parent_edges thy;
  val _ = \<^assert> (null (edges \<^const_name>\<open>monoid\<close>));
  val _ =
    \<^assert> (edges \<^const_name>\<open>group\<close> =
      [(\<^const_name>\<open>monoid\<close>, [\<^const_name>\<open>group.monoid\<close>])]);
  val _ =
    \<^assert> (edges og = [(\<^const_name>\<open>group\<close>, [\<^const_name>\<open>ordered_group.group\<close>])]);
  val _ = \<^assert> (edges \<^const_name>\<open>comm_group\<close> = [(\<^const_name>\<open>group\<close>, [])]);
  val _ =
    \<^assert> (edges \<^const_name>\<open>comm_group2\<close> =
      [(\<^const_name>\<open>group\<close>, []), (\<^const_name>\<open>comm_group\<close>, [])]);
  val _ =
    \<^assert> (edges \<^const_name>\<open>cog\<close> =
      [(og, []), (\<^const_name>\<open>comm_group\<close>, [\<^const_name>\<open>ordered_group.group\<close>])]);

  (*every concept fact that a concept fact gives along parent edges, itself first, each once;
    the steps of each prove it; the walk enters only the structures that it is told to follow,
    and always the start*)
  val cog = \<^const_name>\<open>cog\<close>;
  val ord_G = read "ordered_group.ord (G :: 'a ordered_group)";
  val cog_G = Thm.assume (Thm.cterm_of ctxt (HOLogic.mk_Trueprop (read "cog (G :: 'a ordered_group)")));
  fun same ((D, t, _), (D', t', _)) = D = D' andalso t aconv t';
  val all = Concept_Package.along_parent_edges (K true) thy (cog, G);
  fun gives D t = exists (fn (D', t', _) => D' = D andalso t' aconv t) all;
  val _ = \<^assert> (#1 (hd all) = cog andalso #2 (hd all) aconv G andalso null (#3 (hd all)));
  val _ =
    \<^assert> (gives og G andalso gives concept G andalso
      gives \<^const_name>\<open>comm_group\<close> group_G andalso gives \<^const_name>\<open>group\<close> group_G andalso
      gives concept group_G andalso gives \<^const_name>\<open>order\<close> ord_G andalso gives concept ord_G andalso
      gives \<^const_name>\<open>monoid\<close> monoid_G andalso gives concept monoid_G);
  val _ = \<^assert> (length all = 10 andalso length (distinct same all) = 10);
  val _ = all |> List.app (fn (D, t, steps) =>
    (case Thm.concl_of (Concept_Package.by_steps thy steps cog_G) of
      \<^Const_>\<open>Trueprop for \<open>Const (D', _) $ t'\<close>\<close> => \<^assert> (D' = D andalso t' aconv t)
    | _ => error "Not a concept fact"));
  val _ =
    \<^assert> (length
      (Concept_Package.along_parent_edges (fn t => t aconv group_G) thy (cog, G)) = 6);

  (*the concepts of all these facts, itself first*)
  val _ = \<^assert> (hd (Concept_Package.concepts_given thy cog) = cog);
  val _ =
    \<^assert> (sort_strings (Concept_Package.concepts_given thy cog) =
      sort_strings [cog, og, concept, \<^const_name>\<open>comm_group\<close>, \<^const_name>\<open>group\<close>,
        \<^const_name>\<open>monoid\<close>, \<^const_name>\<open>order\<close>]);
  val _ =
    \<^assert> (sort_strings (Concept_Package.concepts_given thy \<^const_name>\<open>comm_group\<close>) =
      sort_strings [\<^const_name>\<open>comm_group\<close>, \<^const_name>\<open>group\<close>, \<^const_name>\<open>monoid\<close>, concept]);
\<close>

text \<open>what a declaration prints, and the complaints\<close>

ML \<open>
  val thy = \<^theory>;
  fun check actual expected =
    if actual = expected then () else error ("Unexpected text:\n" ^ actual);
  fun header s =
    #1 (Scan.finite Token.stopper Concept_Package.header
      (filter Token.is_proper (Token.explode (Thy_Header.get_keywords thy) Position.none s)));
  fun printed thy' s =
    Protocol_Message.clean_output
      (Pretty.string_of (Concept_Package.pretty_constants thy' (header s)));
  fun error_of s =
    (Concept_Package.declare (header s) thy; "no error")
    handle ERROR msg => Protocol_Message.clean_output msg;

  val og2 =
    "'a og2 = \"'a group\" + ord: \"'a order\" where carrier = carrier + norm :: \"'a \<Rightarrow> nat\"";
  val (_, thy') = Concept_Package.declare (header og2) thy;
  val _ = check (printed thy' og2)
    ("Defined the new constants\n" ^
     "  og2 :: \"'a og2 \<Rightarrow> bool\"\n" ^
     "  og2.group :: \"'a og2 \<Rightarrow> 'a group\"\n" ^
     "  og2.monoid :: \"'a og2 \<Rightarrow> 'a monoid\"\n" ^
     "  og2.ord :: \"'a og2 \<Rightarrow> 'a order\"\n" ^
     "  og2.norm :: \"'a og2 \<Rightarrow> 'a \<Rightarrow> nat\"");

  val _ = check (error_of "'a foo = \"'a list\" + x :: 'a")
    "The parent type \"'a list\" of concept \"foo\" must be a concept type, such as \"'a group\"";
  val _ = check (error_of "'a foo = \"'a group\" + equality: \"'a order\"")
    "You cannot name a component as \"equality\" as it is reserved for a fact of the concept \"foo\"";
  val _ = check (error_of "'a foo = \"'a group\" + group :: 'a")
    "You cannot name a component as \"group\" as it clashes with the group concept of \"foo\"";
\<close>

text \<open>a constant of a block with the name of the view of the major parent\<close>

context pointed begin
local_setup \<open>fn lthy =>
  let
    val refused =
      (Local_Theory.define
        ((\<^binding>\<open>monoid\<close>, NoSyn), ((Binding.empty, []), \<^term>\<open>0::nat\<close>)) lthy; "no error")
      handle ERROR msg => Protocol_Message.clean_output msg;
    val _ =
      if refused = "The constant name \"monoid\" is already bound to the constant pointed.monoid"
      then () else error ("Unexpected text:\n" ^ refused);
  in lthy end\<close>
end


section \<open>The assumptions of a header that the simplifier proves\<close>

text \<open>An assumption that is no concept fact and has no premise of its own: the package adds
  the rule C ?S ==> assumption == True to the simpset of the theory, and the simplifier proves
  the assumption wherever it proves the predicate.  sub: a relation.  step: it has a premise,
  no rule.  idem: an equation, which is proved and by which nothing is rewritten.  all, ball:
  a quantifier at the head.  cm: a concept fact, no rule.\<close>

axiomatization rel :: "'a set \<Rightarrow> 'a monoid \<Rightarrow> bool"

concept 'a rp = "'a monoid" + sel :: "'a set"
  + assumes sub: "rel sel (rp.monoid \<S>)"
    and step: "x \<in> sel \<Longrightarrow> mult x x \<in> sel"
    and idem: "mult one one = one"
    and all: "\<forall>x. x \<in> sel \<longrightarrow> x \<in> carrier"
    and ball: "\<forall>x\<in>sel. mult x one \<in> carrier"

lemma "rp X \<Longrightarrow> rel (rp.sel X) (rp.monoid X)" by simp
lemma "rp X \<Longrightarrow> monoid.mult (rp.monoid X) (monoid.one (rp.monoid X)) (monoid.one (rp.monoid X)) = monoid.one (rp.monoid X)"
  by simp
lemma "rp X \<Longrightarrow> \<forall>x. x \<in> rp.sel X \<longrightarrow> x \<in> monoid.carrier (rp.monoid X)" by simp
lemma "rp X \<Longrightarrow> \<forall>x\<in>rp.sel X. monoid.mult (rp.monoid X) x (monoid.one (rp.monoid X)) \<in> monoid.carrier (rp.monoid X)"
  by simp

ML \<open>
  val ctxt = \<^context>;
  fun simp_proves_in ctxt s =
    let val prop = Syntax.read_prop ctxt s in
      can (fn () =>
        Goal.prove ctxt [] [] prop (fn {context = c, ...} => HEADGOAL (asm_full_simp_tac c))) ()
    end;
  val simp_proves = simp_proves_in ctxt;
  (*without the predicate nothing is proved*)
  val _ = \<^assert> (not (simp_proves "rel (rp.sel X) (rp.monoid X)"));
  (*an assumption with a premise of its own gets no rule*)
  val _ =
    \<^assert> (not (simp_proves
      "rp X \<Longrightarrow> x \<in> rp.sel X \<Longrightarrow> monoid.mult (rp.monoid X) x x \<in> rp.sel X"));
  (*nor one that would prove it as an implication*)
  val _ =
    \<^assert> (not (simp_proves
      "rp X \<Longrightarrow> (x \<in> rp.sel X \<longrightarrow> monoid.mult (rp.monoid X) x x \<in> rp.sel X)"));
  (*nothing is rewritten by the equation: the term stays under a constant.  monoid.unit is left
    out, which rewrites the term itself once the handler of simp has monoid (rp.monoid X)*)
  val _ =
    \<^assert> (not (simp_proves_in (Simplifier.del_simps @{thms monoid.unit} ctxt)
      ("rp X \<Longrightarrow> P (monoid.mult (rp.monoid X) (monoid.one (rp.monoid X)) (monoid.one (rp.monoid X))) " ^
        "\<Longrightarrow> P (monoid.one (rp.monoid X))")));
\<close>

text \<open>The author's own [simp] on a relation makes the same rule; the package's rule causes no
  message about a duplicate.  A concept fact gets no rule.\<close>

ML_file "../thread_messages.ML"

ML \<open>
  val thy = \<^theory>;
  (*the result of f with the warnings of this thread while it runs*)
  val with_warnings = Thread_Messages.warnings;
  (*the commands of a text as a user writes it, in a theory: the errors of the first that fails,
    or "no error"; the lines of the tokens are in the messages*)
  fun run_in thy text =
    let
      fun run [] _ = "no error"
        | run (tr :: trs) st =
            (case Toplevel.command_errors tr st of
              ([], SOME st') => run trs st'
            | (errs, _) => cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs));
    in
      run (Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text)
        (Toplevel.make_state (SOME (Context.Theory thy)))
    end;
  (*A quoted keyword is a binding too.  The name x.rewrites belongs to the instance's equations.*)
  val _ =
    List.app (fn T =>
      \<^assert> (run_in thy ("concept 'a cw = \"rewrites\" :: " ^ T) =
        "Illegal component name \"rewrites\" in concept \"cw\": this name is reserved"))
      ["'a", "\"'a monoid\""];
  (*the warnings of a text that runs without an error*)
  fun warnings_of thy text =
    (case with_warnings (fn () => run_in thy text) of
      ("no error", seen) => seen
    | (msg, _) => error msg);
  val seen =
    warnings_of thy
      "concept 'a rq = \"'a monoid\" + sel :: \"'a set\" + assumes sub [simp]: \"rel sel (rq.monoid \<S>)\"";
  val _ = if null seen then () else error ("warnings:\n" ^ cat_lines seen);
\<close>

text \<open>A header with a where clause is parsed once before the views exist, as a trial reading
  that is not visible: the warning of an ambiguous parse comes once, and a variable of a for is
  defined once, by the reading that is kept.  Two constants with one notation give two parse
  trees, as the option \<open>overloaded_syntax\<close> is off.\<close>

ML \<open>
  local
    val text =
      "declare [[overloaded_syntax = false]]\n\
      \consts amb1 :: \"nat \<Rightarrow> nat\" amb2 :: \"bool \<Rightarrow> bool\"\n\
      \notation amb1 (\<open>AMB _\<close> [100] 100) and amb2 (\<open>AMB _\<close> [100] 100)\n\
      \concept 'a am0 = carrier :: \"'a set\"\n\
      \concept 'a am = carrier :: \"'a set\" + M: \"'a am0\" where carrier = carrier\n\
      \  + assumes a: \"zz \<in> carrier \<Longrightarrow> AMB (0::nat) = 0\" for zz";
    (*the commands of the text at a position that PIDE reports, with reports on*)
    fun run () =
      let
        val trs =
          Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false})
            (Position.put_id "0" Position.start) text;
        val st = Toplevel.make_state (SOME (Context.Theory thy));
      in
        Options.strict_thread_update [Options.spec "pide_reports" "true"]
          (Print_Mode.setmp [Print_Mode.PIDE] (fold Toplevel.command_exception trs)) st
      end;
    val ((_, reports), warnings) = with_warnings (fn () => Thread_Messages.reports run);
    fun defines_zz (XML.Elem ((name, props), _)) =
          name = Markup.entityN andalso Properties.defined props Markup.defN andalso
            String.isPrefix "zz" (the_default "" (Properties.get props Markup.nameN))
      | defines_zz _ = false;
  in
    val _ = \<^assert> (length (filter (String.isSubstring "Fortunately") warnings) = 1);
    val _ = \<^assert> (length (filter defines_zz (maps YXML.parse_body reports)) = 1);
  end;
\<close>

concept 'a rc = "'a group" + assumes cm: "comm_group \<S>"

text \<open>A concept fact gets no rule where it is no parent edge either.  An assumption written
  as an equation of the meta level gets the rule of the equation of HOL that the definition of
  the predicate has for it.\<close>

concept 'a rco = "'a ordered_group" + assumes oo: "order (ordered_group.ord \<S>)"
concept 'a rm = "'a monoid" + assumes u: "mult one one \<equiv> one"
concept 'a rm2 = "'a monoid" + assumes u: "mult one one = one &&& one \<in> carrier"

ML \<open>
  val ctxt = \<^context>;
  fun simp_proves s =
    let val prop = Syntax.read_prop ctxt s in
      can (fn () =>
        Goal.prove ctxt [] [] prop (fn {context = c, ...} => HEADGOAL (asm_full_simp_tac c))) ()
    end;
  val _ =
    \<^assert> (simp_proves
      "rm X \<Longrightarrow> monoid.mult X (monoid.one X) (monoid.one X) = monoid.one X");
  val _ =
    \<^assert> (not (simp_proves "monoid.mult X (monoid.one X) (monoid.one X) = monoid.one X"));
  (*a conjunction of the meta level is the conjunction of HOL*)
  val _ =
    \<^assert> (simp_proves
      ("rm2 X \<Longrightarrow> monoid.mult X (monoid.one X) (monoid.one X) = monoid.one X \<and> " ^
        "monoid.one X \<in> monoid.carrier X"));
\<close>

text \<open>An assumption in which the structure does not occur gets no rule: its left side would
  match goals of every concept and of none.\<close>

concept 'a fz = c :: "'a set" + assumes fu: "finite (UNIV :: 'a set)"

ML \<open>
  (*the rule of an assumption of the header in the simpset of the theory*)
  fun in_simpset ctxt th =
    exists (fn (_, th') => Thm.eq_thm_prop (th RS @{thm Eq_TrueI}, th'))
      (#simps (Simplifier.dest_ss (Simplifier.simpset_of ctxt)));
  val ctxt = \<^context>;
  val _ = \<^assert> (in_simpset ctxt @{thm rp.sub});
  val _ = \<^assert> (in_simpset ctxt @{thm rp.idem});
  val _ = \<^assert> (not (in_simpset ctxt @{thm rc.cm}));
  val _ = \<^assert> (not (in_simpset ctxt @{thm fz.fu}));
  val _ = \<^assert> (not (in_simpset ctxt @{thm rco.oo}));
\<close>

text \<open>Not covered, as with [simp]: on an instance the selector Simpset rewrites the fields
  first, and the rule's left side matches no longer.\<close>

setup \<open>fn thy =>
  Concept_Type.define_instance (Proof_Context.init_global thy)
   {family = NONE, name = Binding.qualify true "int" (Binding.name "rp"), define = true,
    concept = ([\<^typ>\<open>int\<close>], \<^type_name>\<open>rp\<close>), params = [],
    where_ =
      map (pair true o apfst (fn x => [(x, Position.none)]))
       [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0"), ("sel", "{0}")],
    premises = [], conditions = NONE} thy
  |> (fn {define, ...} => define [] thy) |> snd\<close>

ML \<open>
  val ctxt = \<^context>;
  fun simp_proves s =
    let val prop = Syntax.read_prop ctxt s in
      can (fn () =>
        Goal.prove ctxt [] [] prop (fn {context = c, ...} => HEADGOAL (asm_full_simp_tac c))) ()
    end;
  val _ = \<^assert> (not (simp_proves "rp int.rp \<Longrightarrow> rel (rp.sel int.rp) (rp.monoid int.rp)"));
\<close>

text \<open>a declaration attribute whose argument is a term, written in a block: the theory and the
  block record the term as the stored theorem has it, the structure schematic\<close>
ML \<open>
structure Recorded =
  Generic_Data(type T = term list; val empty = []; val merge = Library.merge (op aconv));
\<close>
attribute_setup recorded =
  \<open>Args.term >> (fn t => Thm.declaration_attribute (K (Recorded.map (cons t))))\<close>
context pointed begin
lemma recorded_in_block [recorded "monoid.one (pointed.monoid \<S>)"]: True ..
ML \<open>
  val _ =
    \<^assert> (case Recorded.get (Context.Proof \<^context>) of
      [_ $ (_ $ Var (("\<S>", _), _))] => true
    | _ => false);
\<close>
end
ML \<open>
  val _ =
    \<^assert> (case Recorded.get (Context.Theory \<^theory>) of
      [_ $ (_ $ Var (("\<S>", _), _))] => true
    | _ => false);
\<close>

text \<open>the same on an assumption of a header: the theory records the term with the structure
  schematic, the very variable of the stored theorem, and header_assumes keeps that term\<close>
concept 'a hp = carrier :: "'a set" + point :: 'a
  + assumes inside [recorded "hp.point \<S>"]: "point \<in> carrier"
ML \<open>
  val thy = \<^theory>;
  fun of_theorem (_ $ Var v) = member (op =) (Term.add_vars (Thm.prop_of @{thm hp.inside}) []) v
    | of_theorem _ = false;
  val _ = \<^assert> (of_theorem (hd (Recorded.get (Context.Theory thy))));
  val terms =
    Concept_Package.header_assumes thy \<^const_name>\<open>hp\<close>
    |> maps (maps #2 o #2) |> maps Token.args_of_src
    |> map_filter (fn tok =>
      (case Token.get_value tok of SOME (Token.Term t) => SOME t | _ => NONE));
  val _ = \<^assert> (length terms = 1 andalso of_theorem (hd terms));
\<close>


section \<open>The concepts along parent edges, in the order of the lookup chain\<close>

text \<open>each concept before all its ancestors: at the level of its longest way, in the order of the
  headers within a level.  xsg reaches semi directly and through cmon and mon2\<close>
concept 'a semi = sc :: "'a set" + sm :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a mon2 = "'a semi"
concept 'a cmon = "'a mon2"
concept 'a xsg = "'a cmon" + assumes s: "semi \<S>"

ML \<open>
  val thy = \<^theory>;
  fun expect what actual expected =
    if actual = expected then () else error (what ^ ": " ^ commas actual);
  val chain = Concept_Package.parent_chain thy;
  val _ =
    expect "comm_group2" (chain \<^const_name>\<open>comm_group2\<close>)
      [\<^const_name>\<open>comm_group\<close>, \<^const_name>\<open>group\<close>, \<^const_name>\<open>monoid\<close>];
  val _ =
    expect "cog" (chain \<^const_name>\<open>cog\<close>)
      [\<^const_name>\<open>ordered_group\<close>, \<^const_name>\<open>comm_group\<close>, \<^const_name>\<open>group\<close>,
       \<^const_name>\<open>monoid\<close>];
  val _ =
    expect "xsg" (chain \<^const_name>\<open>xsg\<close>)
      [\<^const_name>\<open>cmon\<close>, \<^const_name>\<open>mon2\<close>, \<^const_name>\<open>semi\<close>];
  (*the lookup chain of the block: its own prefix, then those of these concepts in this order*)
  val _ =
    expect "the lookup chain of xsg" (Concept_Package.qualifiers thy \<^const_name>\<open>xsg\<close>)
      ["Command_Test.xsg", "Command_Test.cmon", "Command_Test.mon2", "Command_Test.semi"];
\<close>


section \<open>Parent edges written with an attribute, or to an ancestor\<close>

text \<open>ce: an attribute makes another theorem of the fact of an edge; the entailment is the rule as
  the definition gives it.  cg3: an edge to an ancestor that the major parent reaches too: the
  shorter way wins\<close>
concept 'a ce = "'a group" + assumes c [THEN comm_group.group]: "comm_group \<S>"
concept 'a cg3 = "'a comm_group" + assumes g: "group \<S>"

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val concept = \<^const_name>\<open>concept\<close>;
  fun show th =
    Protocol_Message.clean_output (Pretty.unformatted_string_of
      (Syntax.unparse_term ctxt
        (singleton (Proof_Context.standard_term_uncheck ctxt) (Thm.prop_of th))));
  fun distance thy c d = Option.map #distance (Concept_Package.entailment thy c d);
  val ce = \<^const_name>\<open>ce\<close>;
  val _ =
    \<^assert> (Option.map #1 (Concept_Package.dest_fact thy (Thm.concl_of @{thm ce.c})) =
      SOME \<^const_name>\<open>group\<close>);
  val _ =
    check (show (#entailment (the (Concept_Package.entailment thy ce \<^const_name>\<open>comm_group\<close>))))
      "ce ?\<S> \<Longrightarrow> comm_group ?\<S>";
  val _ = \<^assert> (distance thy ce \<^const_name>\<open>comm_group\<close> = SOME 1);
  val _ = \<^assert> (distance thy ce \<^const_name>\<open>group\<close> = SOME 1);
  val cg3 = \<^const_name>\<open>cg3\<close>;
  val _ = \<^assert> (distance thy cg3 \<^const_name>\<open>group\<close> = SOME 1);
  val _ = \<^assert> (distance thy cg3 concept = SOME 2);
  (*the same edge to an ancestor, twice: accepted without a message, each with its fact*)
  val ((_, thy'), seen) =
    with_warnings (fn () =>
      Concept_Package.declare
        (header "'a ce2 = \"'a comm_group\" + assumes a: \"group \<S>\" and b: \"group \<S>\"") thy);
  val _ = if null seen then () else error ("warnings:\n" ^ cat_lines seen);
  val ce2 = Sign.full_name thy' (Binding.name "ce2");
  val _ = \<^assert> (forall (can (Global_Theory.get_thm thy')) [ce2 ^ ".a", ce2 ^ ".b"]);
  val _ = \<^assert> (distance thy' ce2 \<^const_name>\<open>group\<close> = SOME 1);
\<close>

text \<open>cb: an assumption on the base concept is no parent edge; rco: one on a view with a
  qualifier is none either\<close>
concept 'a cb = "'a group" + assumes b: "concept \<S>"

ML \<open>
  val thy = \<^theory>;
  fun kinds c =
    #components (Concept_Package.the_concept thy c) |> map_filter (fn {kind, ...} =>
      (case kind of Concept_Package.Plain => NONE | _ => SOME kind));
  fun distance c d = Option.map #distance (Concept_Package.entailment thy c d);
  val _ = \<^assert> (kinds \<^const_name>\<open>cb\<close> = [Concept_Package.Major \<^const_name>\<open>group\<close>]);
  val _ =
    \<^assert> (distance \<^const_name>\<open>cb\<close> \<^const_name>\<open>concept\<close> = SOME 2);
  val _ =
    \<^assert> (kinds \<^const_name>\<open>rco\<close> =
      [Concept_Package.Major \<^const_name>\<open>ordered_group\<close>]);
\<close>

text \<open>within a level of the chain, the order of the header: ga, comm_group and gq at the first
  level, gb at the second (by its longest way, through gq), group and monoid after\<close>
concept 'a ga = "'a group"
concept 'a gb = "'a group"
concept 'a gq = "'a gb"
concept 'a gx = "'a ga" + assumes b: "gb \<S>" and c: "comm_group \<S>" and q: "gq \<S>"

ML \<open>
  val _ =
    \<^assert> (Concept_Package.parent_chain \<^theory> \<^const_name>\<open>gx\<close> =
      [\<^const_name>\<open>ga\<close>, \<^const_name>\<open>comm_group\<close>, \<^const_name>\<open>gq\<close>,
       \<^const_name>\<open>gb\<close>, \<^const_name>\<open>group\<close>, \<^const_name>\<open>monoid\<close>]);
\<close>


section \<open>The types of a header, read together\<close>

text \<open>as record reads its fields: a sort written in one type holds in all.  A sort on a type
  parameter; one in the type of the major parent, with a field of the bare type variable; one in
  the type of the second field.  The fields are not named x and y, which the statements below and
  in the theories that import this one use as variables\<close>
concept ('a::order) sr = c :: "'a set" + assumes refl: "x \<in> c \<Longrightarrow> x \<le> x"
concept 'a sr2 = "('a::order) sr" + sx :: 'a
concept 'a sr3 = sx :: 'a + sy :: "'a::order"

ML \<open>
  val thy = \<^theory>;
  fun sorts c = map #2 (Term.add_tfreesT (#scheme (Concept_Type.the_info thy c)) []);
  val _ =
    \<^assert> (forall (fn c => sorts c = [\<^sort>\<open>order\<close>])
      [\<^const_name>\<open>sr\<close>, \<^const_name>\<open>sr2\<close>, \<^const_name>\<open>sr3\<close>]);
\<close>


section \<open>The block: how it stores facts, and its lookup chain\<close>

text \<open>the name of a target is first the name of a concept: monoid is also a locale of HOL\<close>
context monoid begin
lemma one_closed: "monoid.one \<S> \<in> monoid.carrier \<S>"
  by (rule unit) (rule monoid_axiom)
end

lemma cased [case_names one, consumes 1]: "x = y \<Longrightarrow> (y = x \<Longrightarrow> P) \<Longrightarrow> P" by simp
named_theorems test_rules

ML \<open>
  (*the rewrite rules of the simpset about pointed.pt and monoid.mult, by name and number of
    premises: pt_mult is the only one*)
  fun pt_simps ctxt =
    #simps (Simplifier.dest_ss (Simplifier.simpset_of ctxt)) |> map_filter (fn ((name, _), th) =>
      let val cs = Term.add_const_names (Thm.prop_of th) [] in
        if member (op =) cs \<^const_name>\<open>pointed.pt\<close> andalso
          member (op =) cs \<^const_name>\<open>monoid.mult\<close>
        then SOME (name, Thm.nprems_of th) else NONE
      end);
  val pt_mult = [("Command_Test.pointed.pt_mult", 1)];
  fun cases_of th = (map (#1 o #1) (#1 (Rule_Cases.get th)), Rule_Cases.get_consumes th);
  (*the one theorem of a bundle is the rule local_cased itself, with its cases*)
  fun is_local_cased what ctxt name =
    let
      val th = the_single (maps #1 (Bundle.get ctxt (Bundle.check ctxt (name, Position.none))));
      val rule =
        Global_Theory.get_thm (Proof_Context.theory_of ctxt) "Command_Test.pointed.local_cased";
    in
      if cases_of th = (["one"], 2) then ()
      else error (what ^ ": " ^ \<^make_string> (cases_of th));
      \<^assert> (Thm.eq_thm_prop (Thm.transfer' ctxt th, rule))
    end;
\<close>

text \<open>lemmas of a block: global forms, with the assumption of the block as their premise, used
  or not\<close>
context pointed begin
lemma pt_mult [simp]:
  "monoid.mult (pointed.monoid \<S>) (monoid.one (pointed.monoid \<S>)) (pointed.pt \<S>) = pointed.pt \<S>"
  using pt_in[OF pointed_axiom] unit(2)[OF monoid[OF pointed_axiom]] by simp
local_setup \<open>fn lthy => (\<^assert> (pt_simps lthy = pt_mult); lthy)\<close>
lemma unused: "x = x" by simp
lemma local_cased [case_names one, consumes 1]:
  "x = pointed.pt \<S> \<Longrightarrow> (pointed.pt \<S> = x \<Longrightarrow> P) \<Longrightarrow> P" by simp
lemma again:
  "monoid.mult (pointed.monoid \<S>) (monoid.one (pointed.monoid \<S>)) (pointed.pt \<S>) = pointed.pt \<S>"
  by (rule pt_mult) (rule pointed_axiom)
lemma both:
  shows left: "pointed.pt \<S> = pointed.pt \<S>"
    and right: "monoid.one (pointed.monoid \<S>) = monoid.one (pointed.monoid \<S>)"
  by simp_all
end

text \<open>facts declared again in a block (lemmas, declare, a bundle) are stored as they are: the
  assumption of the block a premise again where the theorem depends on it, nowhere else\<close>
context pointed begin
lemmas noted = pt_mult
lemmas noted_of = pt_mult[of \<S>]
lemmas noted_OF = pt_mult[OF pointed_axiom]
lemmas noted_other = cased
lemmas noted_ancestor = unit(1)[OF monoid[OF pointed_axiom]]
lemmas noted_cased = local_cased
text \<open>a stand-in for the attribute that gives a rule of the concept its form in the block: the
  assumption of the block discharged, the cases kept, the count of consumes less by one\<close>
attribute_setup in_block = \<open>Scan.succeed (Thm.rule_attribute [] (fn context => fn th =>
  (th OF [Proof_Context.get_thm (Context.proof_of context) "pointed_axiom"])
  |> Rule_Cases.save th
  |> Rule_Cases.put_consumes (SOME (Rule_Cases.get_consumes th - 1))))\<close>
lemmas noted_tagged = local_cased[in_block]
text \<open>a theorem proved in ML and noted is not declared again: it gets the premise although its
  proof does not use the assumption and is not forked\<close>
local_setup \<open>fn lthy =>
  lthy |> Local_Theory.note ((\<^binding>\<open>unforked\<close>, []),
    [Goal.prove lthy [] [] \<^prop>\<open>(0::nat) < 3\<close> (fn {context, ...} => simp_tac context 1)])
  |> #2\<close>
text \<open>a bundle of a rule in its form in the block holds the rule itself, with its cases, at the
  level of the block and in the theory\<close>
bundle with_cased = local_cased[in_block, test_rules]
local_setup \<open>fn lthy => (is_local_cased "with_cased in the block" lthy "with_cased"; lthy)\<close>
text \<open>a declaration acts in the block at once, and in the theory\<close>
declare pt_mult [simp del]
local_setup \<open>fn lthy => (\<^assert> (null (pt_simps lthy)); lthy)\<close>
end

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (null (pt_simps \<^context>));
  val _ = is_local_cased "with_cased in the theory" \<^context> "pointed.with_cased";
  fun thm name = Global_Theory.get_thm thy ("Command_Test.pointed." ^ name);
  fun same a b = Thm.eq_thm_prop (thm a, thm b);
  fun cases name expected =
    if cases_of (thm name) = expected then ()
    else error (name ^ ": " ^ \<^make_string> (cases_of (thm name)));
  val _ = \<^assert> (Thm.nprems_of (thm "pt_mult") = 1);
  val _ =
    \<^assert> (same "noted" "pt_mult" andalso same "noted_of" "pt_mult" andalso
      same "noted_OF" "pt_mult");
  val _ = \<^assert> (Thm.eq_thm_prop (thm "noted_other", @{thm cased}));
  val _ = \<^assert> (Thm.nprems_of (thm "noted_ancestor") = 1);
  val _ = \<^assert> (same "noted_cased" "local_cased" andalso same "noted_tagged" "local_cased");
  (*the cases kept, consumes as the attribute counted it: on the global form of a rule of the block,
    consumes 1 counts its own premise and the assumption of the block in front of it (design B
    10); one more where the assumption of the block became a premise again*)
  val _ = cases "noted_other" (["one"], 1);
  val _ =
    List.app (fn name => cases name (["one"], 2)) ["local_cased", "noted_cased", "noted_tagged"];
  val _ =
    \<^assert> (forall (fn name => Thm.nprems_of (thm name) = 1)
      ["unused", "unforked", "left", "right"]);
  val _ =
    \<^assert> (map Thm.nprems_of (Global_Theory.get_thms thy "Command_Test.pointed.both") = [1, 1]);
\<close>

text \<open>a lemma of a block declared again in a block: as it is stored, the premise once, under its
  name\<close>
context pointed begin
declare pt_mult [simp]
local_setup \<open>fn lthy => (\<^assert> (pt_simps lthy = pt_mult); lthy)\<close>
end
ML \<open>\<^assert> (pt_simps \<^context> = pt_mult)\<close>
declare pointed.pt_mult [simp del]

text \<open>a bundle opened in a block stays open after it, as one opened in a locale; what it declares
  has the premise once\<close>
context pointed begin
bundle with_pt = pt_mult [simp] pt_in[OF pointed_axiom, test_rules]
unbundle with_pt
lemma by_bundle:
  "monoid.mult (pointed.monoid \<S>) (monoid.one (pointed.monoid \<S>)) (pointed.pt \<S>) = pointed.pt \<S>"
  using pointed_axiom by simp
end
ML \<open>
  val _ = \<^assert> (map #2 (pt_simps \<^context>) = [1]);
  val _ =
    \<^assert> (map Thm.nprems_of (Named_Theorems.get \<^context> \<^named_theorems>\<open>test_rules\<close>) = [1]);
\<close>

text \<open>constants that a block defines or abbreviates: the hook Defined hears of each that is not
  concealed, in order, with its mixfix and the constant on its parameters; after the command its
  short name reads, in a block of the concept, as the constant on its parameters\<close>
ML \<open>
  val defined = Unsynchronized.ref ([]: (string * bool * term) list);
  val _ =
    Theory.setup (Context.theory_map (Concept_Package.Defined.add 0
      (fn {binding, mixfix, lhs, ...} => fn lthy =>
        (defined := (Binding.name_of binding, not (Mixfix.is_empty mixfix), lhs) :: ! defined;
          lthy))));
\<close>
context pointed begin
definition two :: nat (\<open>\<two>\<close>) where "two = 2"
abbreviation sq :: "'a \<Rightarrow> 'a" where "sq x \<equiv> monoid.mult (pointed.monoid \<S>) x x"
fun pw :: "'a \<Rightarrow> nat \<Rightarrow> 'a" where
  "pw x 0 = monoid.one (pointed.monoid \<S>)"
| "pw x (Suc n) = monoid.mult (pointed.monoid \<S>) x (pw x n)"
function (sequential) pv :: "'a \<Rightarrow> nat \<Rightarrow> 'a" where
  "pv x 0 = x"
| "pv x (Suc n) = monoid.mult (pointed.monoid \<S>) x (pv x n)"
  by pat_completeness auto
termination "pointed.pv \<S>" by lexicographic_order
inductive ev :: "nat \<Rightarrow> bool" where z: "ev 0" | s: "ev n \<Longrightarrow> ev (Suc (Suc n))"
lemma pw_one:
  "pointed.pw \<S> x (Suc 0) = monoid.mult (pointed.monoid \<S>) x (monoid.one (pointed.monoid \<S>))"
  using pointed_axiom by (simp add: pw.simps)
local_setup \<open>fn lthy =>
  let val read = Syntax.read_term lthy in
    \<^assert> (read "dbl" aconv read "pointed.dbl \<S>");
    \<^assert> (read "sq" aconv read "pointed.sq \<S>");
    \<^assert> (case read "pointed.dbl \<S>" of Const _ $ Free _ => true | _ => false);
    lthy
  end\<close>
end
ML \<open>
  val heard = rev (! defined);
  val _ =
    \<^assert> (map (fn (b, mx, _) => (b, mx)) heard =
      [("two", true), ("sq", false), ("pw_sumC", false), ("pw_dom", false), ("pw", false),
       ("pv_sumC", false), ("pv_dom", false), ("pv", false), ("ev", false)]);
  val [(_, _, two), (_, _, sq)] = take 2 heard;
  val _ = \<^assert> (is_Const two andalso (case sq of Const _ $ Free ("\<S>", _) => true | _ => false));
\<close>

text \<open>the target sets the switch Local_Theory.global_form_enabled: what a definition, a datatype
  and a primrec of a block store has no premise for the assumption of the block, so the code
  generator runs them outside the block; the rules of fun, function, inductive and typedef have
  it\<close>
context pointed begin
datatype tr = Lf | Nd tr nat tr
primrec sz :: "tr \<Rightarrow> nat" where
  "sz pointed.tr.Lf = 0"
| "sz (pointed.tr.Nd l n r) = sz l + n + sz r"
typedef 'b boxed = "UNIV :: 'b set" by simp
end
lemma two_outside: "pointed.two = 2" by eval
lemma sz_outside: "pointed.sz (pointed.tr.Nd pointed.tr.Lf 3 pointed.tr.Lf) = 3" by eval
ML \<open>
  fun premised th =
    (case Thm.prems_of th of
      \<^Const_>\<open>Trueprop for \<open>Const (c, _) $ _\<close>\<close> :: _ => c = \<^const_name>\<open>pointed\<close>
    | _ => false);
  val _ =
    \<^assert> (not (exists premised
      @{thms pointed.dbl_def pointed.two_def pointed.tr.inject pointed.sz.simps}));
  val _ =
    \<^assert> (forall premised
      @{thms pointed.pw.simps pointed.pv.simps pointed.ev.intros pointed.pw_one
        pointed.type_definition_boxed});
\<close>


section \<open>A constant that another package declares in the background theory of a block\<close>

text \<open>Such a package (localized_record's record, for the selectors of its fields) asks the hook
  Local_Theory.Local_Const_Names.  In the block of a concept and in the context of an instance
  the answer gives the constant the short name and the mixfix that a definition of the block
  gets; outside a block and in a stock locale there is none (design A 7.7).  The stand-in
  declares the constant under a qualifier that need not be written, as record names its fields,
  in the naming of the block, and hands it to the answer\<close>

ML \<open>
fun answer lthy = Local_Theory.Local_Const_Names.invoke (Context.Proof lthy) lthy NONE;
fun declare_elsewhere (b, T, mx) lthy =
  let
    val (c, lthy') =
      lthy |> Local_Theory.background_theory_result
        (Sign.declare_const_global ((Binding.qualify false "rr" b, T), NoSyn));
  in (case answer lthy' of SOME register => register ((b, mx), c) lthy' | NONE => lthy') end;
fun shown ctxt t = XML.content_of (YXML.parse_body (Syntax.string_of_term ctxt t));
fun read_error ctxt s =
  (Syntax.read_term ctxt s; "no error") handle ERROR msg => Protocol_Message.clean_output msg;
val _ = \<^assert> (is_none (answer \<^context>));
\<close>

locale lc = fixes lz :: nat
context lc begin
ML \<open>val _ = \<^assert> (is_none (answer \<^context>))\<close>
end

context pointed begin
ML \<open>val _ = \<^assert> (is_some (answer \<^context>))\<close>
local_setup \<open>declare_elsewhere (\<^binding>\<open>fx\<close>, \<^typ>\<open>nat \<Rightarrow> nat\<close>, NoSyn)\<close>
local_setup \<open>declare_elsewhere
  (\<^binding>\<open>fy\<close>, \<^typ>\<open>nat \<Rightarrow> nat \<Rightarrow> nat\<close>,
    Infixl (Input.string "\<circledcirc>", 65, Position.no_range))\<close>
ML \<open>
  val fx = Const (\<^const_name>\<open>pointed.rr.fx\<close>, \<^typ>\<open>nat \<Rightarrow> nat\<close>);
  val fy = Const (\<^const_name>\<open>pointed.rr.fy\<close>, \<^typ>\<open>nat \<Rightarrow> nat \<Rightarrow> nat\<close>);
  val _ = \<^assert> (Syntax.read_term \<^context> "fx" = fx);
  val _ = \<^assert> (shown \<^context> fx = "fx");
  val _ = \<^assert> (Syntax.read_term \<^context> "a \<circledcirc> b" aconv fy $ Free ("a", \<^typ>\<open>nat\<close>) $ Free ("b", \<^typ>\<open>nat\<close>));
\<close>
end

text \<open>the block opened again reads them; outside it the short name is a free variable and the
  symbol is not read\<close>

context pointed begin
ML \<open>
  val _ = \<^assert> (Syntax.read_term \<^context> "fx" = fx);
  val _ = \<^assert> (shown \<^context> fx = "fx");
\<close>
local_setup \<open>declare_elsewhere (\<^binding>\<open>fp\<close>, \<^typ>\<open>'z \<Rightarrow> nat\<close>, NoSyn)\<close>
ML \<open>
  val _ =
    \<^assert> (case Syntax.read_term \<^context> "fp" of
      Const (c, _) => c = \<^const_name>\<open>pointed.rr.fp\<close> | _ => false);
  (*at two types in one term: the entry is polymorphic*)
  val _ = Syntax.read_prop \<^context> "fp (0::nat) = fp True";
\<close>
end

text \<open>a descendant's block reads them, and so does a statement under a mark of the concept\<close>

concept 'a pointed_d = "'a pointed" + pd :: 'a
context pointed_d begin
ML \<open>
  val _ = \<^assert> (Syntax.read_term \<^context> "fx" = fx);
  val _ = \<^assert> (shown \<^context> fx = "fx");
\<close>
end
ML \<open>
  val _ =
    \<^assert> (Term.exists_subterm (fn t => t = fx)
      (Syntax.read_prop \<^context>
        "pointed (G :: nat pointed) \<lbrakk>structure\<rbrakk> \<Longrightarrow> fx 1 = 1"));
\<close>
ML \<open>
  val _ = \<^assert> (case Syntax.read_term \<^context> "fx" of Free ("fx", _) => true | _ => false);
  val _ =
    \<^assert> (String.isSubstring "cannot be resolved" (read_error \<^context> "a \<circledcirc> (b::nat)"));
\<close>

text \<open>a name of the concept's own components is refused, as for a definition of the block
  (12.13).  The check runs after the declaration, and the constant just declared takes over every
  access of the component, its full name included, so the component is quoted by its full name\<close>

context pointed begin
local_setup \<open>fn lthy =>
  let
    val refused =
      (declare_elsewhere (\<^binding>\<open>pt\<close>, \<^typ>\<open>nat\<close>, NoSyn) lthy; "no error")
      handle ERROR msg => Protocol_Message.clean_output msg;
    val _ =
      if refused =
        "The constant name \"pt\" is already bound to the constant Command_Test.pointed.pt"
      then () else error ("Unexpected text:\n" ^ refused);
  in lthy end\<close>
end

text \<open>a name that the concept has declared in this theory is refused by zone D's check, as for a
  definition of the block\<close>

context pointed begin
local_setup \<open>fn lthy =>
  let
    val refused =
      (declare_elsewhere (\<^binding>\<open>dbl\<close>, \<^typ>\<open>nat\<close>, NoSyn) lthy; "no error")
      handle ERROR msg => Protocol_Message.clean_output msg;
    val _ =
      if refused =
        "The name \"dbl\" is already bound to \"Command_Test.pointed.dbl\" in concept \"pointed\"\n\
        \Please use a different name"
      then () else error ("Unexpected text:\n" ^ refused);
  in lthy end\<close>
end

text \<open>in the context of an instance: the short name is the instance's, not the concept's\<close>

concept_instance pn: pointed
  where carrier = "UNIV :: nat set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  pt = "0" (transparent)
  by (auto simp: add.assoc)

context pn begin
ML \<open>val _ = \<^assert> (is_some (answer \<^context>))\<close>
local_setup \<open>declare_elsewhere (\<^binding>\<open>pnfx\<close>, \<^typ>\<open>nat \<Rightarrow> nat\<close>, NoSyn)\<close>
ML \<open>
  val _ =
    \<^assert> (Syntax.read_term \<^context> "pnfx" = Const (\<^const_name>\<open>pn.rr.pnfx\<close>, \<^typ>\<open>nat \<Rightarrow> nat\<close>));
  val _ =
    \<^assert> (shown \<^context> (Const (\<^const_name>\<open>pn.rr.pnfx\<close>, \<^typ>\<open>nat \<Rightarrow> nat\<close>)) = "pnfx");
\<close>
local_setup \<open>fn lthy =>
  let
    val refused =
      (declare_elsewhere (\<^binding>\<open>pt\<close>, \<^typ>\<open>nat\<close>, NoSyn) lthy; "no error")
      handle ERROR msg => Protocol_Message.clean_output msg;
    val _ =
      if refused =
        "The name \"pt\" is already bound to \"pointed.pt\" in concept \"pointed\"\n\
        \The instance context \"pn\" cannot bind it to another term\n\
        \Please use a different name"
      then () else error ("Unexpected text:\n" ^ refused);
  in lthy end\<close>
end
context pointed begin
ML \<open>
  val _ = \<^assert> (case Syntax.read_term \<^context> "pnfx" of Free ("pnfx", _) => true | _ => false);
\<close>
end


section \<open>Along parent edges, up to eta\<close>

text \<open>The term of a fact and the term that it gives may differ by eta: a goal is read as it is
  written, a premise eta-contracted\<close>

consts pick :: "('a \<Rightarrow> bool) \<Rightarrow> 'a ordered_group"

ML \<open>
  val thy = \<^theory>;
  val og = \<^const_name>\<open>ordered_group\<close>;
  val long = \<^term>\<open>pick (\<lambda>x::nat. P x)\<close> and short = \<^term>\<open>pick (P :: nat \<Rightarrow> bool)\<close>;
  val _ = \<^assert> (not (long aconv short));
  fun given fact u = sort_strings (Concept_Package.given_in_search thy fact u);
  val _ = \<^assert> (given (og, short) short = sort_strings [og, \<^const_name>\<open>concept\<close>]);
  val _ = \<^assert> (given (og, long) short = given (og, short) short);
  val _ = \<^assert> (given (og, short) long = given (og, short) short);
  val _ = \<^assert> (Concept_Package.gives_along_parent_edges thy (og, long) (og, short));
  val _ =
    \<^assert> (Concept_Package.gives_along_parent_edges thy (og, short)
      (\<^const_name>\<open>group\<close>, \<^term>\<open>ordered_group.group (pick (\<lambda>x::nat. P x))\<close>));
\<close>

end
