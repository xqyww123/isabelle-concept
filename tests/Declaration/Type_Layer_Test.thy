theory Type_Layer_Test
  imports Concept.Concept
begin

section \<open>Step 1 of the type layer without record extension: declaring a concept\<close>

ML \<open>
  (*the message of the error that a declaration raises*)
  fun error_of thy decl =
    (case Exn.result (Concept_Type.declare decl) thy of
      Exn.Res _ => error "Accepted"
    | Exn.Exn (ERROR msg) => msg
    | Exn.Exn exn => Exn.reraise exn);
  val a = ("'a", \<^sort>\<open>type\<close>);
  fun field x T = Concept_Type.Field (Binding.name x, T);
\<close>

subsection \<open>Concepts that own a type, a refinement, a major parent written as a refinement\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>monoid\<close>, args = [a], parent = NONE,
    items =
     [field "carrier" \<^typ>\<open>'a set\<close>, field "mult" \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>,
      field "one" \<^typ>\<open>'a\<close>]} #> snd
\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>group\<close>, args = [a],
    parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>monoid\<close>),
    items = [field "inv" \<^typ>\<open>'a \<Rightarrow> 'a\<close>]} #> snd
\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>comm_group\<close>, args = [a],
    parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>), items = []} #> snd
\<close>

text \<open>a constant that selects a leaf is a field; a view, the predicate and other constants
  are not\<close>

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (Concept_Type.is_field thy \<^const_name>\<open>monoid.mult\<close>);
  val _ = \<^assert> (Concept_Type.is_field thy \<^const_name>\<open>group.inv\<close>);
  val _ = \<^assert> (not (Concept_Type.is_field thy \<^const_name>\<open>group.monoid\<close>));
  val _ = \<^assert> (not (Concept_Type.is_field thy \<^const_name>\<open>concept\<close>));
  val _ = \<^assert> (not (Concept_Type.is_field thy \<^const_name>\<open>plus\<close>));
\<close>

setup \<open>fn thy =>
  thy |> Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>ring\<close>, args = [a],
    parent = SOME ([\<^typ>\<open>'a\<close>], Sign.full_name thy \<^binding>\<open>comm_group\<close>),
    items = [field "times" \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>, field "unit" \<^typ>\<open>'a\<close>]} |> snd
\<close>

text \<open>the types and the constants\<close>

typ "'a monoid"
typ "'a group"
typ "'a comm_group"
term "monoid.mult (group.monoid G)"
term "monoid.mult (group.monoid (ring.comm_group R)) x (ring.unit R)"
term "concept (G :: 'a group) \<and> concept (group.monoid G)"

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  fun typ_of s = Syntax.read_typ ctxt s;
  (*a refinement abbreviates the type of its major parent*)
  val _ = \<^assert> (typ_of "'a comm_group" = typ_of "'a group");
  (*the type of a concept does not grow along the major chain*)
  val _ =
    \<^assert> (fastype_of (Syntax.read_term ctxt "ring.comm_group") =
      typ_of "'a ring" --> typ_of "'a group");
  (*the entries*)
  val group = Concept_Type.the_info thy \<^type_name>\<open>group\<close>;
  val comm_group = Concept_Type.the_info thy (Sign.full_name thy \<^binding>\<open>comm_group\<close>);
  val ring = Concept_Type.the_info thy \<^type_name>\<open>ring\<close>;
  val _ = \<^assert> (#owner group = #name group);
  val _ = \<^assert> (#owner comm_group = #name group);
  val _ = \<^assert> (#scheme comm_group = #scheme group);
  val _ = \<^assert> (null (#views comm_group));
  val _ = \<^assert> (Concept_Type.type_constructor thy (#name comm_group) = \<^type_name>\<open>group\<close>);
  val _ =
    \<^assert> (Concept_Type.owner_of_type thy (typ_of "nat group") =
      SOME (#name group, [\<^typ>\<open>nat\<close>]));
  val _ = \<^assert> (Concept_Type.owner_of_type thy \<^typ>\<open>nat\<close> = NONE);
  (*the view of the major parent: listed without a qualifier, known as such, and it keeps the
    hidden field*)
  val [{name = view, qualifier = NONE, concept_eq, ...}] = #views group;
  val _ = \<^assert> (view = \<^const_name>\<open>group.monoid\<close>);
  val _ = \<^assert> (Concept_Type.major_view thy view = SOME (#name group));
  val _ = \<^assert> (Concept_Type.major_view thy \<^const_name>\<open>group.inv\<close> = NONE);
  val (lhs, rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of concept_eq));
  val _ = \<^assert> (dest_Const_name (Term.head_of lhs) = Concept_Type.base_name thy);
  val _ = \<^assert> (dest_Const_name (Term.head_of (#2 (dest_comb lhs))) = view);
  val _ = \<^assert> (#2 (dest_comb (#2 (dest_comb lhs))) aconv #2 (dest_comb rhs));
  val _ = \<^assert> (Thm.nprems_of concept_eq = 0);
  (*the view of a major parent written as a refinement is named after the refinement*)
  val [{name = ring_view, ...}] = #views ring;
  val _ = \<^assert> (Long_Name.base_name ring_view = "comm_group");
  (*the predicate is one constant at every type*)
  val _ =
    \<^assert> (Concept_Type.base_name thy =
      dest_Const_name (Term.head_of (Syntax.read_term ctxt "concept (G :: 'a group)")));
\<close>

text \<open>a field of a monoid does not apply to a group: the term does not certify; written in a
  text, it reads with the view of the major parent put in between.  A type that is no concept's
  has no predicate\<close>

ML \<open>
  fun read_error s =
    (case Exn.result (Syntax.read_term \<^context>) s of
      Exn.Res _ => error "Accepted"
    | Exn.Exn exn => Runtime.exn_message exn);
  val _ =
    \<^assert> (not (can (Thm.cterm_of \<^context>)
      (Const (\<^const_name>\<open>monoid.mult\<close>, \<^typ>\<open>'a monoid \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>) $
        Free ("G", \<^typ>\<open>'a group\<close>))));
  val _ =
    \<^assert> (Syntax.read_term \<^context> "monoid.mult (G :: 'a group)" aconv
      Syntax.read_term \<^context> "monoid.mult (group.monoid (G :: 'a group))");
  (*the message prints the type with markup: compared by its fixed part*)
  val _ = \<^assert> (String.isSubstring "No type arity " (read_error "concept (0::nat)"));
\<close>

text \<open>what exposes the representation cannot be reached\<close>

ML \<open>
  val _ = \<^assert> (String.isSubstring "Undefined" (read_error "group.representation.constructor"));
  val _ = \<^assert> (is_Free (Syntax.read_term \<^context> "Abs_group"));
  val _ = \<^assert> (is_Free (Syntax.read_term \<^context> "Rep_group"));
  val _ = \<^assert> (String.isSubstring "Undefined" (read_error "concept_group_inst.concept_group"));
  val _ =
    \<^assert> (is_none (try (Proof_Context.get_thm \<^context>) "concept_group_def"));
  val _ =
    \<^assert> (is_none (try (Proof_Context.get_thm \<^context>) "group.representation.monoid_def"));
\<close>

lemma "concept (group.monoid G) = concept G"
  by (tactic \<open>
    resolve_tac \<^context>
      [#concept_eq (hd (#views (Concept_Type.the_info \<^theory> \<^type_name>\<open>group\<close>)))] 1\<close>)

subsection \<open>A major parent at an instantiated type; two type arguments; sorts\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>natg\<close>, args = [],
    parent = SOME ([\<^typ>\<open>nat\<close>], \<^type_name>\<open>monoid\<close>),
    items = [field "extra" \<^typ>\<open>nat\<close>]} #> snd
\<close>
term "monoid.one (natg.monoid N) + natg.extra N"

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>natm\<close>, args = [],
    parent = SOME ([\<^typ>\<open>nat\<close>], \<^type_name>\<open>monoid\<close>), items = []} #> snd
\<close>
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "natm" = Syntax.read_typ \<^context> "nat monoid")\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>hom\<close>, args = [a, ("'b", \<^sort>\<open>type\<close>)],
    parent = NONE, items = [field "f" \<^typ>\<open>'a \<Rightarrow> 'b\<close>]} #> snd
\<close>
term "hom.f (h :: ('a, 'b) hom) x"

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>ordmon\<close>, args = [("'a", \<^sort>\<open>order\<close>)],
    parent = SOME ([\<^typ>\<open>'a::order\<close>], \<^type_name>\<open>monoid\<close>),
    items = [field "top" \<^typ>\<open>'a::order\<close>]} #> snd
\<close>
term "ordmon.top (M :: nat ordmon)"
text \<open>the sort of a type parameter is in the arity of the type\<close>
ML \<open>
  (*read_error above reads in the context of its own command: here in this one*)
  val msg =
    (case Exn.result (Syntax.read_term \<^context>) "ordmon.top (M :: nat list ordmon)" of
      Exn.Res _ => error "Accepted"
    | Exn.Exn exn => Runtime.exn_message exn);
  val _ = \<^assert> (String.isSubstring "order" msg);
  val _ =
    File.write (Path.append (Resources.master_directory \<^theory>) (Path.basic "Type_Layer_Test.out"))
      (msg ^ "\n");
\<close>

subsection \<open>The views along the major chain\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val ringT = Syntax.read_typ ctxt "'a ring";
  val comm_group = Sign.full_name thy \<^binding>\<open>comm_group\<close>;
  fun names vs = Option.map (map dest_Const_name) vs;
  (*the views between two types of the major chain, the one applied first at the head; a
    refinement is at the node of the concept owning its type*)
  val _ =
    \<^assert> (names (Concept_Type.views_to thy ringT \<^type_name>\<open>monoid\<close>) =
      SOME [\<^const_name>\<open>ring.comm_group\<close>, \<^const_name>\<open>group.monoid\<close>]);
  val _ =
    \<^assert> (names (Concept_Type.views_to thy ringT comm_group) =
      SOME [\<^const_name>\<open>ring.comm_group\<close>]);
  val _ =
    \<^assert> (names (Concept_Type.views_to thy ringT \<^type_name>\<open>group\<close>) =
      SOME [\<^const_name>\<open>ring.comm_group\<close>]);
  val _ = \<^assert> (names (Concept_Type.views_to thy ringT \<^type_name>\<open>ring\<close>) = SOME []);
  val _ = \<^assert> (Concept_Type.views_to thy ringT \<^type_name>\<open>hom\<close> = NONE);
  val _ =
    \<^assert> (Concept_Type.views_to thy (Syntax.read_typ ctxt "'a monoid") \<^type_name>\<open>group\<close> = NONE);
  (*the views are at the types of the value*)
  val SOME [v] = Concept_Type.views_to thy (Syntax.read_typ ctxt "natg") \<^type_name>\<open>monoid\<close>;
  val _ = \<^assert> (fastype_of v = Syntax.read_typ ctxt "natg \<Rightarrow> nat monoid");

  (*a structure term below the views of major parents at its head; other heads stay*)
  val t = Syntax.read_term ctxt "group.monoid (ring.comm_group (R :: 'a ring))";
  val _ = \<^assert> (Concept_Type.below_major_views thy t aconv Syntax.read_term ctxt "R :: 'a ring");
  val u = Syntax.read_term ctxt "monoid.carrier (group.monoid (G :: 'a group))";
  val _ = \<^assert> (Concept_Type.below_major_views thy u aconv u);

  (*such views keep the hidden field: one equation over all of them*)
  val eq = Concept_Type.concept_below_views ctxt t;
  val _ =
    \<^assert> (Thm.prop_of eq aconv
      Logic.mk_equals
        (Syntax.read_term ctxt "concept (group.monoid (ring.comm_group (R :: 'a ring)))",
         Syntax.read_term ctxt "concept (R :: 'a ring)"));
  val _ = \<^assert> (null (Thm.hyps_of eq));
\<close>

subsection \<open>Equality as users see it\<close>

lemma group_equality:
  "concept x \<Longrightarrow> concept y \<Longrightarrow>
    monoid.carrier (group.monoid x) = monoid.carrier (group.monoid y) \<Longrightarrow>
    monoid.mult (group.monoid x) = monoid.mult (group.monoid y) \<Longrightarrow>
    monoid.one (group.monoid x) = monoid.one (group.monoid y) \<Longrightarrow>
    group.inv x = group.inv y \<Longrightarrow> x = y"
  by (tactic \<open>
    resolve_tac \<^context> [the (Concept_Type.equality \<^theory> \<^type_name>\<open>group\<close>)] 1 THEN
    ALLGOALS (assume_tac \<^context>)\<close>)

text \<open>through the view of a major parent that is written as a refinement\<close>

lemma ring_equality:
  "concept x \<Longrightarrow> concept y \<Longrightarrow>
    monoid.carrier (group.monoid (ring.comm_group x)) =
      monoid.carrier (group.monoid (ring.comm_group y)) \<Longrightarrow>
    monoid.mult (group.monoid (ring.comm_group x)) = monoid.mult (group.monoid (ring.comm_group y)) \<Longrightarrow>
    monoid.one (group.monoid (ring.comm_group x)) = monoid.one (group.monoid (ring.comm_group y)) \<Longrightarrow>
    group.inv (ring.comm_group x) = group.inv (ring.comm_group y) \<Longrightarrow>
    ring.times x = ring.times y \<Longrightarrow> ring.unit x = ring.unit y \<Longrightarrow> x = y"
  by (tactic \<open>
    resolve_tac \<^context> [the (Concept_Type.equality \<^theory> \<^type_name>\<open>ring\<close>)] 1 THEN
    ALLGOALS (assume_tac \<^context>)\<close>)

ML \<open>
  val thy = \<^theory>;
  (*the premises: the two structures hold, then one per named leaf, the root's first*)
  val _ = \<^assert> (Thm.nprems_of (the (Concept_Type.equality thy \<^type_name>\<open>monoid\<close>)) = 5);
  val _ = \<^assert> (Thm.nprems_of (the (Concept_Type.equality thy \<^type_name>\<open>group\<close>)) = 6);
  val _ = \<^assert> (Thm.nprems_of (the (Concept_Type.equality thy \<^type_name>\<open>ring\<close>)) = 8);
  (*a refinement owns no type and has none of its own*)
  val _ =
    \<^assert> (is_none (Concept_Type.equality thy (Sign.full_name thy \<^binding>\<open>comm_group\<close>)));
\<close>

subsection \<open>Views with a qualifier\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>order\<close>, args = [a], parent = NONE,
    items = [field "carrier" \<^typ>\<open>'a set\<close>, field "le" \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> bool\<close>]} #> snd
\<close>

text \<open>the view takes its carrier from the group and stores its order as an anonymous leaf; the
  type layer alone reads no inherited name, so the carrier is written as the term that zone D's
  reading gives for "carrier"\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>ordered_group\<close>, args = [a],
    parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>),
    items =
     [Concept_Type.View {qualifier = \<^binding>\<open>ord\<close>,
        parent = ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>order\<close>),
        where_ =
          [([("carrier", Position.none)],
            "monoid.carrier (group.monoid (ordered_group.group \<S>))")]},
      field "norm" \<^typ>\<open>'a \<Rightarrow> nat\<close>]} #> snd
\<close>

text \<open>the accessor of an anonymous leaf is a field too; a constructor is not\<close>

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (Concept_Type.is_field thy "Type_Layer_Test.ordered_group.representation.leaf0");
  val _ =
    \<^assert> (not (Concept_Type.is_field thy "Type_Layer_Test.monoid.representation.constructor"));
\<close>

term "order.le (ordered_group.ord G) x y \<and> x \<in> monoid.carrier (group.monoid (ordered_group.group G))"

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val og = Concept_Type.the_info thy \<^type_name>\<open>ordered_group\<close>;
  (*the view of the major parent first, then the view with a qualifier, whose value has the
    hidden field True*)
  val [{name = major, qualifier = NONE, ...}, {name = ord, qualifier = SOME "ord", concept_eq, ...}] =
    #views og;
  val _ = \<^assert> (major = \<^const_name>\<open>ordered_group.group\<close>);
  val _ = \<^assert> (ord = \<^const_name>\<open>ordered_group.ord\<close>);
  val _ =
    \<^assert> (fastype_of (Syntax.read_term ctxt "ordered_group.ord") =
      Syntax.read_typ ctxt "'a ordered_group \<Rightarrow> 'a order");
  val _ = \<^assert> (Concept_Type.major_view thy ord = NONE);
  (*concept (ordered_group.ord ?S) = True, without a premise: used by the lemma below*)
  val (lhs, rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of concept_eq));
  val _ = \<^assert> (rhs = \<^Const>\<open>True\<close>);
  val _ = \<^assert> (dest_Const_name (Term.head_of (#2 (dest_comb lhs))) = ord);
  (*the header's context: the concept's own fields and views are variables that stand for the
    reads of the structure; an inherited name is not, zone D reads it by the table*)
  val {context = hctxt, S, substitution} = Concept_Type.header_context thy (#name og);
  val norm = Concept_Type.substitute substitution (Syntax.read_term hctxt "norm");
  val _ =
    \<^assert> (norm aconv
      (Syntax.read_term ctxt "ordered_group.norm S"
        |> Term.map_aterms (fn Free ("S", _) => S | a => a)));
  val _ = \<^assert> (not (Variable.is_fixed hctxt "carrier"));
  val ord_term = Concept_Type.substitute substitution (Syntax.read_term hctxt "ord");
  val _ = \<^assert> (dest_Const_name (Term.head_of ord_term) = ord);
\<close>

lemma "concept (ordered_group.ord G)"
  by (tactic \<open>
    resolve_tac \<^context>
      [@{thm iffD2} OF
        [List.last (#views (Concept_Type.the_info \<^theory> \<^type_name>\<open>ordered_group\<close>))
          |> #concept_eq]] 1 THEN
    resolve_tac \<^context> @{thms TrueI} 1\<close>)

text \<open>an anonymous leaf is compared by the view holding it, as a whole\<close>

lemma ordered_group_equality:
  "concept x \<Longrightarrow> concept y \<Longrightarrow>
    monoid.carrier (group.monoid (ordered_group.group x)) =
      monoid.carrier (group.monoid (ordered_group.group y)) \<Longrightarrow>
    monoid.mult (group.monoid (ordered_group.group x)) =
      monoid.mult (group.monoid (ordered_group.group y)) \<Longrightarrow>
    monoid.one (group.monoid (ordered_group.group x)) =
      monoid.one (group.monoid (ordered_group.group y)) \<Longrightarrow>
    group.inv (ordered_group.group x) = group.inv (ordered_group.group y) \<Longrightarrow>
    ordered_group.ord x = ordered_group.ord y \<Longrightarrow>
    ordered_group.norm x = ordered_group.norm y \<Longrightarrow> x = y"
  by (tactic \<open>
    resolve_tac \<^context>
      [the (Concept_Type.equality \<^theory> \<^type_name>\<open>ordered_group\<close>)] 1 THEN
    ALLGOALS (assume_tac \<^context>)\<close>)

text \<open>a view that stores every leaf of its parent, those of the parent's major parent too: one
  premise for all of them\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>pointed\<close>, args = [a], parent = NONE,
    items =
     [Concept_Type.View {qualifier = \<^binding>\<open>g\<close>,
        parent = ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>), where_ = []},
      field "pt" \<^typ>\<open>'a\<close>]} #> snd
\<close>

lemma pointed_equality:
  "concept x \<Longrightarrow> concept y \<Longrightarrow> pointed.g x = pointed.g y \<Longrightarrow> pointed.pt x = pointed.pt y \<Longrightarrow>
    x = y"
  by (tactic \<open>
    resolve_tac \<^context> [the (Concept_Type.equality \<^theory> \<^type_name>\<open>pointed\<close>)] 1 THEN
    ALLGOALS (assume_tac \<^context>)\<close>)

text \<open>a view of a view: the anonymous leaves of the parent are anonymous leaves here\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>two\<close>, args = [a], parent = NONE,
    items =
     [Concept_Type.View {qualifier = \<^binding>\<open>p\<close>,
        parent = ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>pointed\<close>), where_ = []},
      Concept_Type.View {qualifier = \<^binding>\<open>q\<close>,
        parent = ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>pointed\<close>),
        where_ = [([("g", Position.none)], "pointed.g p")]}]} #> snd
\<close>

lemma two_equality:
  "concept x \<Longrightarrow> concept y \<Longrightarrow> two.p x = two.p y \<Longrightarrow> two.q x = two.q y \<Longrightarrow> x = y"
  by (tactic \<open>
    resolve_tac \<^context> [the (Concept_Type.equality \<^theory> \<^type_name>\<open>two\<close>)] 1 THEN
    ALLGOALS (assume_tac \<^context>)\<close>)

ML \<open>
  val thy = \<^theory>;
  fun prems name = Thm.nprems_of (the (Concept_Type.equality thy name));
  val _ = \<^assert> (prems \<^type_name>\<open>ordered_group\<close> = 8);
  val _ = \<^assert> (prems \<^type_name>\<open>pointed\<close> = 4);
  val _ = \<^assert> (prems \<^type_name>\<open>two\<close> = 4);
  (*a view is recognized by its head, that of a major parent too*)
  val ctxt = \<^context>;
  val t = Syntax.read_term ctxt "pointed.g (two.p (X :: 'a two))";
  val _ =
    \<^assert> (Concept_Type.dest_view thy t = SOME (Syntax.read_term ctxt "two.p (X :: 'a two)"));
  val u = Syntax.read_term ctxt "group.monoid (G :: 'a group)";
  val _ = \<^assert> (Concept_Type.dest_view thy u = SOME (Syntax.read_term ctxt "G :: 'a group"));
  val _ = \<^assert> (is_none (Concept_Type.dest_view thy (Syntax.read_term ctxt "G :: 'a group")));
\<close>

text \<open>a where clause that names no field, and one that gives a field twice\<close>

ML \<open>
  val thy = \<^theory>;
  fun view where_ =
    Concept_Type.View {qualifier = Binding.name "ord",
      parent = ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>order\<close>), where_ = where_};
  fun decl items =
    {no_type_reuse = false, name = Binding.name "og2", args = [a], parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>),
      items = items};
  val no_field =
    error_of thy
      (decl [view [([("foo", Position.none)], "monoid.carrier (group.monoid (og2.group \<S>))")]]);
  val _ = writeln no_field;
  val _ =
    \<^assert> (String.isPrefix "The component ord: " no_field andalso
      String.isSuffix
        " of concept \"og2\" has no component named \"foo\"\nIts components are \"carrier\", \"le\"" no_field);
  val twice =
    error_of thy
      (decl
        [view
          [([("carrier", Position.none)], "monoid.carrier (group.monoid (og2.group \<S>))"),
           ([("carrier", Position.none)], "monoid.carrier (group.monoid (og2.group \<S>))")]]);
  val _ = \<^assert> (twice = "The component \"ord.carrier\" is specified twice");
  (*a type parameter that occurs only in a view all of whose fields are assigned*)
  val unused =
    error_of thy
      {no_type_reuse = false, name = Binding.name "og3", args = [a, ("'b", \<^sort>\<open>type\<close>)],
        parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>),
        items =
         [Concept_Type.View {qualifier = Binding.name "ord",
            parent = ([\<^typ>\<open>'b\<close>], \<^type_name>\<open>order\<close>),
            where_ =
             [([("carrier", Position.none)], "undefined"), ([("le", Position.none)], "undefined")]}]};
  val _ = \<^assert> (String.isPrefix "Unused type parameter 'b of concept \"og3\". Although 'b occurs in the type of the component \"ord\"" unused);
\<close>

subsection \<open>The checks of a declaration\<close>

ML \<open>
  val thy = \<^theory>;
  val monoid = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>monoid\<close>);
  val group = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>);
  fun decl name parent items =
    {no_type_reuse = false, name = Binding.name name, args = [a], parent = parent, items = items};
  fun expect text d = \<^assert> (error_of thy d = text);

  val _ =
    expect "Duplicate definition of concept \"group\""
      (decl "group" monoid [field "inv" \<^typ>\<open>'a\<close>]);
  val _ =
    expect "Illegal component name \"others\" in concept \"foo\": this name is reserved"
      (decl "foo" monoid [field "others" \<^typ>\<open>'a\<close>]);
  (*the name of the structure in a header and in a block, as a field and as a qualifier*)
  val _ =
    expect "Illegal component name \"\<S>\" in concept \"foo\": this name is reserved"
      (decl "foo" monoid [field "\<S>" \<^typ>\<open>'a\<close>]);
  val _ =
    expect "Illegal component name \"\<S>\" in concept \"foo\": this name is reserved"
      (decl "foo" monoid
        [Concept_Type.View {qualifier = Binding.name "\<S>",
          parent = ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>order\<close>), where_ = []}]);
  (*the names of facts that an instance binds by itself, which the facts x.f of its leaves would
    take*)
  val _ =
    expect "Illegal component name \"ambient\" in concept \"foo\": this name is reserved"
      (decl "foo" monoid [field "ambient" \<^typ>\<open>'a\<close>]);
  val _ =
    expect "Illegal component name \"of_concept\" in concept \"foo\": this name is reserved"
      (decl "foo" monoid
        [Concept_Type.View {qualifier = Binding.name "of_concept",
          parent = ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>order\<close>), where_ = []}]);
  (*names that were reserved for the more slot, for truncation and for the major parent's part
    are ordinary names now*)
  val _ =
    Concept_Type.declare
      (decl "foo" monoid
        [field "more" \<^typ>\<open>'a\<close>, field "truncate" \<^typ>\<open>'a\<close>, field "super" \<^typ>\<open>'a\<close>])
      thy;
  val _ = Concept_Type.declare (decl "bar_scheme" monoid [field "x" \<^typ>\<open>'a\<close>]) thy;
  (*the naming rules.  A component is not named as its concept, nor as a concept on the major
    chain: the major parent, one farther up, one that only a refinement leads to*)
  val comm_group = SOME ([\<^typ>\<open>'a\<close>], "Type_Layer_Test.comm_group");
  val _ =
    expect
      ("You cannot name a component as \"foo\" as it is the name of the concept itself\n" ^
        "Please use a different name for one of them, for example \"foo_struct\" for the concept")
      (decl "foo" monoid [field "foo" \<^typ>\<open>'a\<close>]);
  val _ =
    expect "You cannot name a component as \"group\" as it clashes with the group concept of \"bigroup\""
      (decl "bigroup" group [field "group" \<^typ>\<open>'a set\<close>]);
  val _ =
    expect "You cannot name a component as \"monoid\" as it clashes with the monoid concept of \"foo\""
      (decl "foo" group [field "monoid" \<^typ>\<open>'a set\<close>]);
  val _ =
    expect "You cannot name a component as \"group\" as it clashes with the group concept of \"foo\""
      (decl "foo" comm_group [field "group" \<^typ>\<open>'a set\<close>]);
  (*a concept is not named as a component it inherits, a field or a view with a qualifier, nor
    others*)
  val _ =
    expect
      ("You cannot name a concept as \"mult\" as it inherits a component of this name from the " ^
        "concept \"monoid\"\nPlease use a different name, for example \"mult_struct\"")
      (decl "mult" group [field "x" \<^typ>\<open>'a\<close>]);
  val _ =
    expect
      ("You cannot name a concept as \"ord\" as it inherits a component of this name from the " ^
        "concept \"ordered_group\"\nPlease use a different name, for example \"ord_struct\"")
      (decl "ord" (SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>)) [field "x" \<^typ>\<open>'a\<close>]);
  val _ =
    expect "Illegal concept name \"others\": this name is reserved"
      (decl "others" monoid [field "x" \<^typ>\<open>'a\<close>]);
  val _ =
    expect "Duplicate component \"x\" in concept \"foo\""
      (decl "foo" monoid [field "x" \<^typ>\<open>'a\<close>, field "x" \<^typ>\<open>'a\<close>]);
  val _ =
    expect
      ("The name \"carrier\" is already bound to \"monoid.carrier\" in concept \"monoid\"\n" ^
        "Concept \"foo\" inherits this name and cannot define it again\n" ^
        "Please use a different name")
      (decl "foo" group [field "carrier" \<^typ>\<open>'a set\<close>]);
  val _ =
    expect
      "Extra type variable 'b in concept \"foo\": every type variable must be a type parameter of the concept"
      (decl "foo" monoid [field "x" \<^typ>\<open>'b\<close>]);
  val _ =
    expect
      "Unused type parameter 'a of concept \"foo\": a type parameter must occur in the type of a component"
      (decl "foo" NONE [field "x" \<^typ>\<open>nat\<close>]);
  val _ =
    expect "Unknown parent concept \"nothing\" in concept \"foo\""
      (decl "foo" (SOME ([\<^typ>\<open>'a\<close>], "nothing")) [field "x" \<^typ>\<open>'a\<close>]);
  val _ =
    expect
      "Bad number of type arguments for parent concept \"monoid\" in concept \"foo\": 2 given, 1 expected"
      (decl "foo" (SOME ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'a\<close>], \<^type_name>\<open>monoid\<close>)) [field "x" \<^typ>\<open>'a\<close>]);
  (*the text prints a type and a sort: compared by its fixed parts*)
  val ill_sorted =
    error_of thy
      (decl "foo" (SOME ([\<^typ>\<open>'a \<Rightarrow> 'a\<close>], \<^type_name>\<open>ordmon\<close>)) [field "x" \<^typ>\<open>'a\<close>]);
  val _ = \<^assert> (String.isPrefix "Ill-sorted type " ill_sorted);
  val _ = \<^assert> (String.isSubstring " in concept \"foo\": " ill_sorted);
  val _ = \<^assert> (String.isSuffix ", as the type parameter 'a of \"ordmon\" requires" ill_sorted);
\<close>

subsection \<open>The selector simproc and the selector Simpset\<close>

text \<open>a leaf that the where clause of a view gives is rewritten to what was given\<close>

lemma "order.carrier (ordered_group.ord G) = monoid.carrier (group.monoid (ordered_group.group G))"
  by simp

text \<open>through two views, down to the leaf as users see it: the read through the first view that
  holds it\<close>

lemma
  "monoid.carrier (group.monoid (pointed.g (two.q X))) =
    monoid.carrier (group.monoid (pointed.g (two.p X)))"
  by simp

text \<open>the view of a major parent keeps the hidden field\<close>

lemma "concept (group.monoid (ordered_group.group G)) = concept G"
  by simp

ML \<open>
  val ctxt = \<^context>;
  fun cterm s = Thm.cterm_of ctxt (Syntax.read_term ctxt s);
  (*a leaf that the view stores has no equation: the term is its only form*)
  val le = cterm "order.le (ordered_group.ord (G :: 'a ordered_group))";
  val _ = \<^assert> (Thm.is_reflexive (Simplifier.rewrite ctxt le));
  val _ = \<^assert> (Thm.is_reflexive (the (Concept_Type.selector_rewrite ctxt le)));
  (*the selector Simpset has the simprocs, the rule of the major parent's view and its fixed
    rules (here True \<and> P), and no other rule of the theory's simpset (here x + 0)*)
  val carrier = cterm "order.carrier (ordered_group.ord (G :: 'a ordered_group))";
  val _ =
    \<^assert> (Thm.term_of (Thm.rhs_of (the (Concept_Type.selector_rewrite ctxt carrier))) aconv
      Syntax.read_term ctxt
        "monoid.carrier (group.monoid (ordered_group.group (G :: 'a ordered_group)))");
  val kept = cterm "concept (group.monoid (G :: 'a group)) \<and> True \<and> x + 0 = (x :: nat)";
  val _ =
    \<^assert> (Thm.term_of (Thm.rhs_of (the (Concept_Type.selector_rewrite ctxt kept))) aconv
      Syntax.read_term ctxt "concept (G :: 'a group) \<and> x + 0 = (x :: nat)");
  val _ = \<^assert> (Concept_Type.may_rewrite ctxt (Thm.term_of carrier));
  (*meta_true_conv: True premises and True conclusions, a premise False anywhere in a chain that
    ends in a Trueprop, a \<And> over a variable that does not occur, inside premises too; nothing
    else*)
  fun meta_true s =
    Thm.term_of (Thm.rhs_of (Concept_Type.meta_true_conv ctxt
      (Thm.cterm_of ctxt (Syntax.read_prop ctxt s))));
  val _ =
    \<^assert> (map meta_true
      ["True \<Longrightarrow> P", "P \<Longrightarrow> True", "False \<Longrightarrow> P \<Longrightarrow> Q", "P \<Longrightarrow> False \<Longrightarrow> Q",
       "\<And>x::'a. P", "(True \<Longrightarrow> P) \<Longrightarrow> Q", "(\<And>x::'a. P x) \<Longrightarrow> True \<and> Q",
       "\<And>x::'a. False \<Longrightarrow> P x \<Longrightarrow> Q \<Longrightarrow> R", "False \<Longrightarrow> (\<And>x::'a. P x)"] =
      map (Syntax.read_prop ctxt)
        ["P", "True", "True", "True", "P", "P \<Longrightarrow> Q", "(\<And>x::'a. P x) \<Longrightarrow> True \<and> Q", "True",
         "False \<Longrightarrow> (\<And>x::'a. P x)"]);
  val _ = \<^assert> (not (Concept_Type.may_rewrite ctxt (Syntax.read_term ctxt "x + (1 :: nat)")));
\<close>


text \<open>the type of the structures of a concept, and of a part of them by the concept that
  owns the part: none where that concept is not on the major chain\<close>

ML \<open>
  val thy = \<^theory>;
  val og = ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>);
  val _ = \<^assert> (Concept_Type.value_type thy og = \<^typ>\<open>'a ordered_group\<close>);
  val _ =
    \<^assert> (Concept_Type.part_type thy \<^type_name>\<open>ordered_group\<close> og = SOME \<^typ>\<open>'a ordered_group\<close>);
  val _ = \<^assert> (Concept_Type.part_type thy \<^type_name>\<open>group\<close> og = SOME \<^typ>\<open>'a group\<close>);
  val _ = \<^assert> (Concept_Type.part_type thy \<^type_name>\<open>monoid\<close> og = SOME \<^typ>\<open>'a monoid\<close>);
  val _ = \<^assert> (is_none (Concept_Type.part_type thy \<^type_name>\<open>order\<close> og));
\<close>


text \<open>Run on the bytes of concept.next4 (2026-12-04).\<close>

end
