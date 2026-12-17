theory Gate_Heads_Test
  imports Node_Test
begin

text \<open>What the gate of activation asks of the selector Simpset without rewriting anything
  (ai-artifacts/concept_gate_repair_design_2026-12-03/final.md, 2.2): whether an entry may
  rewrite a term at its head, and whether what the selector Simpset makes of a term may depend
  on the context.\<close>

ML \<open>
  val ctxt = \<^context>;
  val thy = \<^theory>;
  val read = Syntax.read_term ctxt;
  val at_head = Concept_Type.may_rewrite_at_head ctxt o read;
  val depends = Concept_Type.may_depend_on_context ctxt o read;

  (*a view of a variable: the theory has nothing for it, and no other entry has the view at
    its head*)
  val _ = \<^assert> (not (at_head "ordered_group.ord (G :: 'a ordered_group)"));
  (*the views that a node equation rewrites; the view below them alone has none*)
  val _ = \<^assert> (at_head "group.monoid (group_hom.GA (h :: ('a, 'b) group_hom))");
  val _ = \<^assert> (not (at_head "group_hom.GA (h :: ('a, 'b) group_hom)"));
  (*the views at which an instance has a source*)
  val _ = \<^assert> (at_head "ordered_group.ord (og3.ordered_group int.og3)");
  (*a named leaf at the head: its selector simproc is an entry*)
  val _ = \<^assert> (at_head "monoid.carrier (M :: 'a monoid)");
  (*no constant at the head, and a constant that heads no left side*)
  val _ = \<^assert> (not (at_head "(f :: 'a monoid \<Rightarrow> 'a monoid) M"));
  val _ = \<^assert> (not (at_head "Suc 0"));
  (*\<forall>x. True and \<forall>x. False: could_unify passes any abstraction; a left side counts only where
    all its constants are in the term*)
  val _ = \<^assert> (at_head "\<forall>x::nat. True");
  val _ = \<^assert> (not (at_head "\<forall>x::nat. P x"));

  (*views, node equations and leaves do not depend on the context; an instance with a source
    does, whose equation has premises; one without a source does not*)
  val _ = \<^assert> (not (depends "ordered_group.ord (G :: 'a ordered_group)"));
  val _ = \<^assert> (not (depends "group.monoid (group_hom.GA (h :: ('a, 'b) group_hom))"));
  val _ = \<^assert> (not (depends "monoid.carrier (M :: 'a monoid)"));
  val _ = \<^assert> (depends "ordered_group.ord (og3.ordered_group int.og3)");
  val _ = \<^assert> (depends "int.og3");
  fun has_source c = not (null (#sources (the (Concept_Type.get_instance thy c))));
  val _ = \<^assert> (has_source \<^const_name>\<open>int.og3\<close>);
  val _ =
    \<^assert> (depends "int.order" = has_source \<^const_name>\<open>int.order\<close>);
  (*the skeleton of a term is a variable where the term is neither an instance applied to all
    its parameters nor a view applied to one structure*)
  val variable = Concept_Type.skeleton_is_variable thy o read;
  val _ = \<^assert> (variable "h :: ('a, 'b) group_hom");
  val _ = \<^assert> (Concept_Type.skeleton_is_variable thy (Var (("h", 0), \<^typ>\<open>'a ordered_group\<close>)));
  val _ = \<^assert> (variable "(f :: 'a monoid \<Rightarrow> 'a monoid) M");
  val _ = \<^assert> (not (variable "group_hom.GA (h :: ('a, 'b) group_hom)"));
  val _ = \<^assert> (not (variable "int.og3"));
  (*no entry but the selector simprocs has a left side made of the constants of a view of a
    variable alone*)
  val within = Concept_Type.other_rule_within ctxt o (fn t => Term.add_consts t []) o read;
  val _ = \<^assert> (not (within "ordered_group.ord (G :: 'a ordered_group)"));
  val _ = \<^assert> (not (within "group.monoid (group_hom.GA (h :: ('a, 'b) group_hom))"));
  (*the congruence rule of the implication has a left side made of the implication alone*)
  val _ = \<^assert> (within "(P :: bool) \<longrightarrow> Q");

  (*under the congruence rule of an implication the simplifier assumes its left side, and what
    it assumes may become a rule with premises*)
  val _ = \<^assert> (depends "{x :: nat. x = 0 \<longrightarrow> x < 1}");
  val _ = \<^assert> (not (depends "{x :: nat. x = 0 \<and> x < 1}"));
\<close>

text \<open>Entries added to the selector Simpset from outside: a rule with a premise, a plain rule
  with a view at the head of its left side, and a procedure that is no selector simproc.\<close>

axiomatization gcore :: "'a monoid \<Rightarrow> 'a set" and gshift :: "'a ordered_group \<Rightarrow> 'a ordered_group"
    and gother :: "'a monoid \<Rightarrow> 'a monoid" and gok :: "'a monoid \<Rightarrow> bool"
  where gcore_eq: "gok M \<Longrightarrow> gcore M = monoid.carrier M"
    and gshift_ord: "ordered_group.ord (gshift G) = ordered_group.ord G"

setup \<open>
  Context.theory_map (fn context =>
    context
    |> Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms gcore_eq gshift_ord})
    |> Concept_Type.map_selector_simpset (Simplifier.add_proc
        (Simplifier.make_simproc (Context.proof_of context)
          {name = "gate_heads_test", kind = Simplifier.Simproc,
           lhss = [\<^term>\<open>gother (M :: 'a monoid)\<close>], proc = K (K (K NONE)),
           identifier = []})))\<close>

ML \<open>
  val ctxt = \<^context>;
  val read = Syntax.read_term ctxt;
  val at_head = Concept_Type.may_rewrite_at_head ctxt o read;
  val depends = Concept_Type.may_depend_on_context ctxt o read;

  (*a rule with a premise: at its head, and its head makes a term depend on the context*)
  val _ = \<^assert> (at_head "gcore (M :: 'a monoid)");
  val _ = \<^assert> (depends "gcore (M :: 'a monoid)");
  val _ = \<^assert> (depends "insert x (gcore (M :: 'a monoid))");
  (*a plain rule with the view at its head: its left side is read, not only its head, so the view
    may be rewritten only where that left side may match; it brings no dependence on the context*)
  val _ = \<^assert> (at_head "ordered_group.ord (gshift (G :: 'a ordered_group))");
  val _ = \<^assert> (not (at_head "ordered_group.ord (G :: 'a ordered_group)"));
  val _ = \<^assert> (not (depends "ordered_group.ord (G :: 'a ordered_group)"));
  (*the rule is at the type of its left side: the view of another concept is not concerned*)
  val _ = \<^assert> (not (at_head "group_hom.GA (h :: ('a, 'b) group_hom)"));
  (*a procedure that is no selector simproc: it may read the context*)
  val _ = \<^assert> (at_head "gother (M :: 'a monoid)");
  val _ = \<^assert> (depends "gother (M :: 'a monoid)");
  (*the selector simprocs do not count as such*)
  val _ = \<^assert> (not (depends "monoid.carrier (M :: 'a monoid)"));
  (*a rule added from outside has a left side within the constants of its own instances, and
    not within those of a part of it*)
  val within = Concept_Type.other_rule_within ctxt o (fn t => Term.add_consts t []) o read;
  val _ = \<^assert> (within "ordered_group.ord (gshift (G :: 'a ordered_group))");
  val _ = \<^assert> (not (within "ordered_group.ord (G :: 'a ordered_group)"));
  val _ = \<^assert> (within "gcore (M :: 'a monoid)");
  val _ = \<^assert> (within "gother (M :: 'a monoid)");
  (*may_rewrite: the head of a selector simproc counts alone; another entry only where all the
    constants of its left side are in the term*)
  val _ = \<^assert> (Concept_Type.may_rewrite ctxt (read "gother (M :: 'a monoid)"));
  val _ = \<^assert> (Concept_Type.may_rewrite ctxt (read "monoid.carrier (M :: 'a monoid)"));
  val _ = \<^assert> (not (Concept_Type.may_rewrite ctxt (read "Suc 0")));
\<close>

text \<open>Rules on terms with a view or another constant at the head, as a rewrites equation
  gives them: the left side is read, with the term cut to its number of arguments.\<close>

axiomatization gzg gzh gzp :: "'a group" and gm :: "'a monoid"
    and gfam gfamp :: "'a group \<Rightarrow> nat \<Rightarrow> 'a group" and gf :: "nat \<Rightarrow> 'a group"
    and gany :: "'a group"
  where gzg_monoid: "group.monoid gzg = gm"
    and gzp_monoid: "gok gm \<Longrightarrow> group.monoid gzp = gm"
    and gfam_zg: "gfam gzg = gf"
    and gfamp_zg: "gok gm \<Longrightarrow> gfamp gzg = gf"
    and gall: "gok (group.monoid (group_hom.GA H)) \<Longrightarrow> group_hom.GA H = gany"

setup \<open>
  Context.theory_map
    (Concept_Type.map_selector_simpset
      (Simplifier.add_simps @{thms gzg_monoid gzp_monoid gfam_zg gfamp_zg gall}))\<close>

ML \<open>
  val ctxt = \<^context>;
  val read = Syntax.read_term ctxt;
  val at_head = Concept_Type.may_rewrite_at_head ctxt o read;
  val depends = Concept_Type.may_depend_on_context ctxt o read;

  (*a left side with a view on a constant: only that constant*)
  val _ = \<^assert> (at_head "group.monoid (gzg :: int group)");
  val _ = \<^assert> (not (at_head "group.monoid (G :: 'a group)"));
  val _ = \<^assert> (not (at_head "group.monoid (gzh :: int group)"));
  (*the same under a premise: a term that has the left side depends on the context*)
  val _ = \<^assert> (depends "monoid.carrier (group.monoid (gzp :: int group))");
  val _ = \<^assert> (not (depends "group.monoid (G :: 'a group)"));
  val _ = \<^assert> (not (depends "monoid.carrier (group.monoid (gzh :: int group))"));
  (*a left side with fewer arguments than the term: the term is cut to them*)
  val _ = \<^assert> (at_head "gfam (gzg :: int group) 0");
  val _ = \<^assert> (not (at_head "gfam (gzh :: int group) 0"));
  val _ = \<^assert> (depends "gfamp (gzg :: int group) 0");
  val _ = \<^assert> (not (depends "gfamp (gzh :: int group) 0"));
  (*under a binder, and in an abstraction at the head of an application*)
  val _ = \<^assert> (depends "\<forall>n. gok (group.monoid (gfamp (gzg :: int group) n))");
  val _ = \<^assert> (not (depends "\<forall>n. gok (group.monoid (gfamp (gzh :: int group) n))"));
  val _ =
    \<^assert> (Concept_Type.may_depend_on_context ctxt
      (Abs ("x", \<^typ>\<open>int group\<close>, \<^Const>\<open>gfamp \<^typ>\<open>int\<close>\<close> $ Bound 0 $ \<^term>\<open>0 :: nat\<close>)
        $ \<^Const>\<open>gzg \<^typ>\<open>int\<close>\<close>));
  (*a left side that is a view of a variable may match every term under that view*)
  val _ = \<^assert> (at_head "group_hom.GA (h :: ('a, 'b) group_hom)");
  val _ = \<^assert> (depends "group_hom.GA (h :: ('a, 'b) group_hom)");
\<close>

end
