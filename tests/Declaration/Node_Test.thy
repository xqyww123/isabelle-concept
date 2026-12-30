theory Node_Test
  imports Family_Test
begin

text \<open>A node below a view that the header gives as a whole, by a term whose hidden field is
  True, is that term.\<close>

ML \<open>
  val b = ("'b", \<^sort>\<open>type\<close>);
  fun view q parent where_ =
    Concept_Type.View {qualifier = Binding.name q, parent = parent,
      where_ = map (fn (path, rhs) => (I.path path, rhs)) where_};
\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>monoid_hom\<close>, args = [a, b], parent = NONE,
    items =
     [view "MA" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>monoid\<close>) [],
      view "MB" ([\<^typ>\<open>'b\<close>], \<^type_name>\<open>monoid\<close>) [],
      field "map" \<^typ>\<open>'a \<Rightarrow> 'b\<close>]} #> snd\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>group_hom\<close>, args = [a, b],
    parent = SOME ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>monoid_hom\<close>),
    items =
     (*the type layer alone reads no inherited name: written as the term that zone D's table
       gives*)
     [view "GA" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>)
        [("monoid", "monoid_hom.MA (group_hom.monoid_hom \<S>)")],
      view "GB" ([\<^typ>\<open>'b\<close>], \<^type_name>\<open>group\<close>)
        [("monoid", "monoid_hom.MB (group_hom.monoid_hom \<S>)")]]} #> snd\<close>

lemma "group.monoid (group_hom.GA h) = monoid_hom.MA (group_hom.monoid_hom h)" by simp
lemma "group.monoid (group_hom.GB h) = monoid_hom.MB (group_hom.monoid_hom h)" by simp
lemma
  "monoid.carrier (group.monoid (group_hom.GA h)) =
    monoid.carrier (monoid_hom.MA (group_hom.monoid_hom h))"
  by simp

lemmas node_GA = [[concept_selector "group.monoid (group_hom.GA h)"]]

ML \<open>
  val ctxt = \<^context>;
  val _ =
    \<^assert> (Thm.prop_of @{thm node_GA} aconv
      Logic.varify_global
        (Syntax.read_prop ctxt
          ("group.monoid (group_hom.GA (h :: ('a, 'b) group_hom)) = " ^
            "monoid_hom.MA (group_hom.monoid_hom h)")));
  (*the selector Simpset has it too; the view itself, and a leaf that it stores, stay*)
  fun rewritten s =
    Thm.term_of (Thm.rhs_of (the (Concept_Type.selector_rewrite ctxt
      (Thm.cterm_of ctxt (Syntax.read_term ctxt s)))));
  val _ =
    \<^assert> (rewritten "group.monoid (group_hom.GA (h :: ('a, 'b) group_hom))" aconv
      Syntax.read_term ctxt "monoid_hom.MA (group_hom.monoid_hom (h :: ('a, 'b) group_hom))");
  val stays = Syntax.read_term ctxt "group.inv (group_hom.GA (h :: ('a, 'b) group_hom))";
  val _ = \<^assert> (rewritten "group.inv (group_hom.GA (h :: ('a, 'b) group_hom))" aconv stays);
  val _ = \<^assert> (Concept_Type.has_projection_equation \<^theory> \<^const_name>\<open>group_hom.GA\<close>);
  val _ = \<^assert> (not (Concept_Type.has_projection_equation \<^theory> \<^const_name>\<open>monoid_hom.MA\<close>));
  (*a view whose header maps a leaf only has no equation of its own*)
  val _ =
    \<^assert> (is_none (Concept_Type.selector_equation ctxt
      (Syntax.read_term ctxt "ordered_group.ord (G :: 'a ordered_group)")));
\<close>

text \<open>an instance that gives such a view as a whole: the node that the node equation rewrites to
  has the node of the given term as its source\<close>

setup \<open>fn thy =>
  let
    val ctxt = Proof_Context.init_global thy |> fold (Variable.declare_typ o TFree) [a, b];
    val GT = Syntax.read_typ ctxt "'a group" and HT = Syntax.read_typ ctxt "'b group";
    val ([g, h], ctxt) = Proof_Context.add_fixes
      [(Binding.name "G", SOME GT, NoSyn), (Binding.name "H", SOME HT, NoSyn)] ctxt;
  in
    Concept_Type.define_instance ctxt
      {family = NONE, name = I.qb "gh" "of", define = true,
       concept = ([TFree a, TFree b], \<^type_name>\<open>group_hom\<close>),
       params = [Free (g, GT), Free (h, HT)],
       where_ =
        map (pair true o apfst I.path)
         [("GA", "G"), ("GB", "H"), ("map", "\<lambda>x. undefined")],
       premises = [], conditions = NONE} thy
    |> I.no_equalities thy |> snd
  end\<close>

lemma "concept G \<Longrightarrow> group_hom.GA (gh.of G H) = G" by simp
lemma "concept G \<Longrightarrow> monoid_hom.MA (group_hom.monoid_hom (gh.of G H)) = group.monoid G" by simp
lemma "concept H \<Longrightarrow> monoid_hom.MB (group_hom.monoid_hom (gh.of G H)) = group.monoid H" by simp
lemma "concept G \<Longrightarrow> group.monoid (group_hom.GA (gh.of G H)) = group.monoid G" by simp

ML \<open>
  val thy = \<^theory>;
  val paths = map #path (#sources (the (Concept_Type.get_instance thy \<^const_name>\<open>gh.of\<close>)));
  val mh = \<^const_name>\<open>group_hom.monoid_hom\<close>;
  val _ =
    \<^assert> (paths =
      [[\<^const_name>\<open>group_hom.GA\<close>], [\<^const_name>\<open>group_hom.GB\<close>],
       [mh, \<^const_name>\<open>monoid_hom.MA\<close>], [mh, \<^const_name>\<open>monoid_hom.MB\<close>]]);
\<close>

text \<open>A view of an ancestor named by its bare qualifier, in the where clause of a header and in
  a clause of an instance: the path that is recorded has the views of major parents that lead to
  the view, so it is the path that a term through the view has\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>og3\<close>, args = [a],
    parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>),
    items = [field "bound" \<^typ>\<open>'a\<close>]} #> snd\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>wide\<close>, args = [a], parent = NONE,
    items =
     [view "od" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>order\<close>) [],
      view "v" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>og3\<close>) [("ord", "od")]]} #> snd\<close>

lemma "ordered_group.ord (og3.ordered_group (wide.v S)) = wide.od S" by simp

setup \<open>
  I.def_global ("int", "og3") ([I.intT], \<^type_name>\<open>og3\<close>)
    [("mult", "(+)"), ("one", "0"), ("inv", "uminus"), ("ord", "int.order"),
     ("norm", "\<lambda>x. nat \<bar>x\<bar>"), ("bound", "0")] #> snd\<close>

lemma "ordered_group.ord (og3.ordered_group int.og3) = int.order" by simp

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val _ =
    \<^assert> (is_some (Concept_Type.selector_equation ctxt
      (Syntax.read_term ctxt "ordered_group.ord (og3.ordered_group (wide.v (S :: 'a wide)))")));
  val through = [\<^const_name>\<open>og3.ordered_group\<close>, \<^const_name>\<open>ordered_group.ord\<close>];
  val [{path, ...}] = #sources (the (Concept_Type.get_instance thy \<^const_name>\<open>int.og3\<close>));
  val _ = \<^assert> (path = through);
  val _ =
    \<^assert> (Option.map Thm.prop_of
        (Concept_Type.source_equation ctxt \<^term>\<open>ordered_group.ord (og3.ordered_group int.og3)\<close>) =
      SOME \<^prop>\<open>ordered_group.ord (og3.ordered_group int.og3) = int.order\<close>);
\<close>

text \<open>A node equation whose node lies below a view that maps a leaf: the node that it rewrites
  to has the node of the given term as its source, its leaves carried from those of the source
  of the view through the node equation.  Its condition is that of its right side, which a
  view with a qualifier makes True: it holds without the condition of the given term\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>ee\<close>, args = [a], parent = NONE,
    items =
     [view "od" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>order\<close>) [],
      view "v" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>) [("ord", "od")]]} #> snd\<close>

setup \<open>
  I.def_global ("int", "ee") ([I.intT], \<^type_name>\<open>ee\<close>) [("v", "int.og")] #> snd #>
  I.def_sub ("ee", "of") \<^type_name>\<open>ee\<close> "'a ordered_group" [("v", "G")] [] #> snd\<close>

lemma "ee.od int.ee = ordered_group.ord int.og" by simp
lemma "ee.od (ee.of G H) = ordered_group.ord G" by simp
lemma "concept G \<Longrightarrow> ee.v (ee.of G H) = G" by simp

ML \<open>
  val thy = \<^theory>;
  val sources = #sources (the (Concept_Type.get_instance thy \<^const_name>\<open>ee.of\<close>));
  val _ = \<^assert> (map #path sources = [[\<^const_name>\<open>ee.v\<close>], [\<^const_name>\<open>ee.od\<close>]]);
  val G = \<^term>\<open>G :: 'a ordered_group\<close>;
  val _ = \<^assert> (eq_list (op aconv) (map #term sources, [G, \<^Const>\<open>ordered_group.ord \<^typ>\<open>'a\<close> for G\<close>]));
  (*only the view itself is under the predicate of the given term*)
  val ctxt = \<^context>;
  fun premises t = Thm.nprems_of (the (Concept_Type.source_equation ctxt t));
  val _ = \<^assert> (premises \<^term>\<open>ee.od (ee.of G H)\<close> = 0);
  val _ = \<^assert> (premises \<^term>\<open>ee.v (ee.of G H)\<close> = 1);
\<close>

text \<open>The source of such a node does not depend on how its values are written: a leaf of the
  node that another clause gives too, in another writing, is compared the same where the
  instance is defined, and the source is there all the same\<close>

setup \<open>
  I.def_global ("int", "ee2") ([I.intT], \<^type_name>\<open>ee\<close>)
    [("v", "int.og"), ("od.le", "\<lambda>x y. x \<le> y")] #> snd\<close>

lemma "ee.od int.ee2 = ordered_group.ord int.og" by simp

text \<open>A leaf given three times, each time in another writing: the source of the view joins the
  value that is stored with the one that its own clause gives, by the theorem of exactly these
  two\<close>

setup \<open>
  I.def_global ("int", "ee3") ([I.intT], \<^type_name>\<open>ee\<close>)
    [("v.ord.le", "\<lambda>a. (\<le>) a"), ("od.le", "\<lambda>x y. x \<le> y"), ("v", "int.og")] #> snd\<close>

lemma "ee.od int.ee3 = ordered_group.ord int.og" by simp

setup \<open>fn thy =>
  let
    val ctxt = Proof_Context.init_global thy |> fold (Variable.declare_typ o TFree) [a, b];
    val GT = Syntax.read_typ ctxt "'a group" and HT = Syntax.read_typ ctxt "'b group";
    val ([g, h], ctxt) = Proof_Context.add_fixes
      [(Binding.name "G", SOME GT, NoSyn), (Binding.name "H", SOME HT, NoSyn)] ctxt;
  in
    Concept_Type.define_instance ctxt
      {family = NONE, name = I.qb "gh" "of2", define = true,
       concept = ([TFree a, TFree b], \<^type_name>\<open>group_hom\<close>),
       params = [Free (g, GT), Free (h, HT)],
       where_ =
        map (pair true o apfst I.path)
         [("GA", "G"), ("GB", "H"), ("map", "\<lambda>x. undefined"),
          ("MA.mult", "\<lambda>x y. monoid.mult (group.monoid G) x y")],
       premises = [], conditions = NONE} thy
    |> I.no_equalities thy |> snd
  end\<close>

lemma "concept G \<Longrightarrow> monoid_hom.MA (group_hom.monoid_hom (gh.of2 G H)) = group.monoid G" by simp

text \<open>Two levels of such sources, in a tower three levels high: the source of the bottom node
  is made of the one in the middle, which is made of the source of the view.  All the views on
  the way are views of major parents, so each is under the condition of the given term.  A leaf
  of the bottom node is given a second time, in another writing\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>og_hom\<close>, args = [a, b],
    parent = SOME ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>group_hom\<close>),
    items =
     [view "OA" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>)
        [("group", "group_hom.GA (og_hom.group_hom \<S>)")],
      view "OB" ([\<^typ>\<open>'b\<close>], \<^type_name>\<open>ordered_group\<close>)
        [("group", "group_hom.GB (og_hom.group_hom \<S>)")]]} #> snd\<close>

setup \<open>fn thy =>
  let
    val ctxt = Proof_Context.init_global thy |> fold (Variable.declare_typ o TFree) [a, b];
    val GT = Syntax.read_typ ctxt "'a ordered_group";
    val HT = Syntax.read_typ ctxt "'b ordered_group";
    val ([g, h], ctxt) = Proof_Context.add_fixes
      [(Binding.name "G", SOME GT, NoSyn), (Binding.name "H", SOME HT, NoSyn)] ctxt;
  in
    Concept_Type.define_instance ctxt
      {family = NONE, name = I.qb "oh" "of", define = true,
       concept = ([TFree a, TFree b], \<^type_name>\<open>og_hom\<close>),
       params = [Free (g, GT), Free (h, HT)],
       where_ =
        map (pair true o apfst I.path)
         [("OA", "G"), ("OB", "H"), ("map", "\<lambda>x. undefined"),
          ("MA.mult", "\<lambda>x y. monoid.mult (group.monoid (ordered_group.group G)) x y")],
       premises = [], conditions = NONE} thy
    |> I.no_equalities thy |> snd
  end\<close>

lemma "concept G \<Longrightarrow> og_hom.OA (oh.of G H) = G" by simp
lemma
  "concept G \<Longrightarrow> group_hom.GA (og_hom.group_hom (oh.of G H)) = ordered_group.group G"
  by simp
lemma
  "concept G \<Longrightarrow>
    monoid_hom.MA (group_hom.monoid_hom (og_hom.group_hom (oh.of G H))) =
      group.monoid (ordered_group.group G)"
  by simp
lemma
  "concept H \<Longrightarrow>
    monoid_hom.MB (group_hom.monoid_hom (og_hom.group_hom (oh.of G H))) =
      group.monoid (ordered_group.group H)"
  by simp

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val sources = #sources (the (Concept_Type.get_instance thy \<^const_name>\<open>oh.of\<close>));
  val gh = \<^const_name>\<open>og_hom.group_hom\<close> and mh = \<^const_name>\<open>group_hom.monoid_hom\<close>;
  val _ =
    \<^assert> (map #path sources =
      [[\<^const_name>\<open>og_hom.OA\<close>], [\<^const_name>\<open>og_hom.OB\<close>],
       [gh, \<^const_name>\<open>group_hom.GA\<close>], [gh, \<^const_name>\<open>group_hom.GB\<close>],
       [gh, mh, \<^const_name>\<open>monoid_hom.MA\<close>], [gh, mh, \<^const_name>\<open>monoid_hom.MB\<close>]]);
  val _ =
    \<^assert> (Thm.nprems_of (the (Concept_Type.source_equation ctxt
      \<^term>\<open>monoid_hom.MA (group_hom.monoid_hom (og_hom.group_hom (oh.of G H)))\<close>)) = 1);
\<close>

text \<open>Three levels, in a tower four levels high: og3 has ordered_group as its major parent.  Each
  source below the given view is made of the one above it, under the condition of the given term;
  a leaf of the bottom node is given a second time.  With a global instance as the given term
  no source has a condition\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>o3_hom\<close>, args = [a, b],
    parent = SOME ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>og_hom\<close>),
    items =
     [view "QA" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>og3\<close>)
        [("ordered_group", "og_hom.OA (o3_hom.og_hom \<S>)")],
      view "QB" ([\<^typ>\<open>'b\<close>], \<^type_name>\<open>og3\<close>)
        [("ordered_group", "og_hom.OB (o3_hom.og_hom \<S>)")]]} #> snd\<close>

setup \<open>fn thy =>
  let
    val ctxt = Proof_Context.init_global thy |> fold (Variable.declare_typ o TFree) [a, b];
    val GT = Syntax.read_typ ctxt "'a og3" and HT = Syntax.read_typ ctxt "'b og3";
    val ([g, h], ctxt) = Proof_Context.add_fixes
      [(Binding.name "G", SOME GT, NoSyn), (Binding.name "H", SOME HT, NoSyn)] ctxt;
  in
    Concept_Type.define_instance ctxt
      {family = NONE, name = I.qb "o3h" "of", define = true,
       concept = ([TFree a, TFree b], \<^type_name>\<open>o3_hom\<close>),
       params = [Free (g, GT), Free (h, HT)],
       where_ =
        map (pair true o apfst I.path)
         [("QA", "G"), ("QB", "H"), ("map", "\<lambda>x. undefined"),
          ("MA.mult",
           "\<lambda>x y. monoid.mult (group.monoid (ordered_group.group (og3.ordered_group G))) x y")],
       premises = [], conditions = NONE} thy
    |> I.no_equalities thy |> snd
  end\<close>

setup \<open>
  I.def_global ("int", "o3h") ([I.intT, I.intT], \<^type_name>\<open>o3_hom\<close>)
    [("QA", "int.og3"), ("QB", "int.og3"), ("map", "id")] #> snd\<close>

lemma "concept G \<Longrightarrow> o3_hom.QA (o3h.of G H) = G" by simp
lemma "concept G \<Longrightarrow> og_hom.OA (o3_hom.og_hom (o3h.of G H)) = og3.ordered_group G" by simp
lemma
  "concept G \<Longrightarrow>
    group_hom.GA (og_hom.group_hom (o3_hom.og_hom (o3h.of G H))) =
      ordered_group.group (og3.ordered_group G)"
  by simp
lemma
  "concept G \<Longrightarrow>
    monoid_hom.MA (group_hom.monoid_hom (og_hom.group_hom (o3_hom.og_hom (o3h.of G H)))) =
      group.monoid (ordered_group.group (og3.ordered_group G))"
  by simp
lemma
  "concept H \<Longrightarrow>
    monoid_hom.MB (group_hom.monoid_hom (og_hom.group_hom (o3_hom.og_hom (o3h.of G H)))) =
      group.monoid (ordered_group.group (og3.ordered_group H))"
  by simp
lemma
  "monoid_hom.MA (group_hom.monoid_hom (og_hom.group_hom (o3_hom.og_hom int.o3h))) =
    group.monoid (ordered_group.group (og3.ordered_group int.og3))"
  by simp

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val oh = \<^const_name>\<open>o3_hom.og_hom\<close> and gh = \<^const_name>\<open>og_hom.group_hom\<close>
  and mh = \<^const_name>\<open>group_hom.monoid_hom\<close>;
  val expected =
    [[\<^const_name>\<open>o3_hom.QA\<close>], [\<^const_name>\<open>o3_hom.QB\<close>],
     [oh, \<^const_name>\<open>og_hom.OA\<close>], [oh, \<^const_name>\<open>og_hom.OB\<close>],
     [oh, gh, \<^const_name>\<open>group_hom.GA\<close>], [oh, gh, \<^const_name>\<open>group_hom.GB\<close>],
     [oh, gh, mh, \<^const_name>\<open>monoid_hom.MA\<close>], [oh, gh, mh, \<^const_name>\<open>monoid_hom.MB\<close>]];
  fun paths c = map #path (#sources (the (Concept_Type.get_instance thy c)));
  val _ = \<^assert> (paths \<^const_name>\<open>o3h.of\<close> = expected);
  val _ = \<^assert> (paths \<^const_name>\<open>int.o3h\<close> = expected);
  fun nprems t = Thm.nprems_of (the (Concept_Type.source_equation ctxt t));
  val _ =
    \<^assert> (nprems
      \<^term>\<open>monoid_hom.MA (group_hom.monoid_hom (og_hom.group_hom (o3_hom.og_hom (o3h.of G H))))\<close> = 1);
  val _ =
    \<^assert> (nprems
      \<^term>\<open>monoid_hom.MA (group_hom.monoid_hom (og_hom.group_hom (o3_hom.og_hom int.o3h)))\<close> = 0);
\<close>

text \<open>Two levels again; the first passes a view with a qualifier, the second only the view of a
  major parent.  Neither source is under a condition: the first has none, and the second is
  made of the first\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>hw\<close>, args = [a, b], parent = NONE,
    items = [view "h" ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>group_hom\<close>) []]} #> snd\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>he\<close>, args = [a, b], parent = NONE,
    items =
     [view "mh" ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>monoid_hom\<close>) [],
      view "d" ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>group_hom\<close>) [("monoid_hom", "mh")],
      view "v" ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>hw\<close>) [("h", "d")]]} #> snd\<close>

lemma "hw.h (he.v S) = he.d S" by simp
lemma "group_hom.monoid_hom (he.d S) = he.mh S" by simp

setup \<open>fn thy =>
  let
    val ctxt = Proof_Context.init_global thy |> fold (Variable.declare_typ o TFree) [a, b];
    val KT = Syntax.read_typ ctxt "('a, 'b) hw";
    val ([k], ctxt) = Proof_Context.add_fixes [(Binding.name "K", SOME KT, NoSyn)] ctxt;
  in
    Concept_Type.define_instance ctxt
      {family = NONE, name = I.qb "he" "of", define = true,
       concept = ([TFree a, TFree b], \<^type_name>\<open>he\<close>), params = [Free (k, KT)],
       where_ = [(true, (I.path "v", "K"))], premises = [], conditions = NONE} thy
    |> I.no_equalities thy |> snd
  end\<close>

lemma "concept K \<Longrightarrow> he.v (he.of K) = K" by simp
lemma "he.d (he.of K) = hw.h K" by simp
lemma "he.mh (he.of K) = group_hom.monoid_hom (hw.h K)" by simp

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val sources = #sources (the (Concept_Type.get_instance thy \<^const_name>\<open>he.of\<close>));
  val _ =
    \<^assert> (map #path sources =
      [[\<^const_name>\<open>he.v\<close>], [\<^const_name>\<open>he.d\<close>], [\<^const_name>\<open>he.mh\<close>]]);
  fun premises t = Thm.nprems_of (the (Concept_Type.source_equation ctxt t));
  val _ = \<^assert> (premises \<^term>\<open>he.v (he.of K)\<close> = 1);
  val _ = \<^assert> (premises \<^term>\<open>he.d (he.of K)\<close> = 0);
  val _ = \<^assert> (premises \<^term>\<open>he.mh (he.of K)\<close> = 0);
\<close>

text \<open>The node of a node equation need not be read through the first view that holds its
  leaves: the header of el gives the order of the lattice of v, whose leaves the order of v
  holds first.  And two views of the parent of the view may share a leaf\<close>

ML \<open>
  fun order_view q wh =
    Concept_Type.View {qualifier = Binding.name q, parent = ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>order\<close>),
      where_ = map (apfst I.path) wh};
\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>lat\<close>, args = [a], parent = NONE,
    items = [order_view "order" [], field "meet" \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> 'a\<close>]} #> snd\<close>
setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>pl\<close>, args = [a], parent = NONE,
    items =
     [order_view "ord" [], view "h" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>lat\<close>) [("order", "ord")]]} #> snd\<close>
setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>el\<close>, args = [a], parent = NONE,
    items =
     [order_view "od" [], view "v" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>pl\<close>) [("h.order", "od")]]} #> snd\<close>
setup \<open>I.def_sub ("el", "of") \<^type_name>\<open>el\<close> "'a pl" [("v", "G")] [] #> snd\<close>

text \<open>the node equation of el is at the name that the node equation of pl gives the node\<close>
lemma "pl.ord (el.v S) = el.od S" by simp
lemma "lat.order (pl.h (el.v S)) = el.od S" by simp
lemma "el.od (el.of G H) = lat.order (pl.h G)" by simp
lemma "el.od (el.of G H) = pl.ord G" by simp

ML \<open>
  val thy = \<^theory>;
  val [_, {term, ...}] = #sources (the (Concept_Type.get_instance thy \<^const_name>\<open>el.of\<close>));
  val _ = \<^assert> (term aconv \<^term>\<open>pl.ord (G :: 'a pl)\<close>);
\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>two_orders\<close>, args = [a], parent = NONE,
    items = [order_view "o1" [], order_view "o2" [("le", "order.le o1")]]} #> snd\<close>
setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>eo2\<close>, args = [a], parent = NONE,
    items =
     [order_view "od" [],
      view "v" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>two_orders\<close>) [("o2", "od")]]} #> snd\<close>
setup \<open>I.def_sub ("eo2", "of") \<^type_name>\<open>eo2\<close> "'a two_orders" [("v", "G")] [] #> snd\<close>

lemma "two_orders.o2 (eo2.v S) = eo2.od S" by simp
lemma "eo2.od (eo2.of G H) = two_orders.o2 G" by simp

text \<open>Two nodes of the view given by one node of the structure: that node gets one source, of
  the first of the two.  Where the view is given by a term whose views o1 and o2 are not found
  the same, the equalities of their fields are left to prove\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>pair_order\<close>, args = [a], parent = NONE,
    items = [order_view "o1" [], order_view "o2" []]} #> snd\<close>
setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>eo3\<close>, args = [a], parent = NONE,
    items =
     [order_view "od" [],
      view "v" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>pair_order\<close>) [("o1", "od"), ("o2", "od")]]} #> snd\<close>
setup \<open>
  I.def_global ("int", "po") ([I.intT], \<^type_name>\<open>pair_order\<close>)
    [("o1", "int.order"), ("o2", "int.order")] #> snd\<close>
setup \<open>I.def_global ("int", "eo3") ([I.intT], \<^type_name>\<open>eo3\<close>) [("v", "int.po")] #> snd\<close>

lemma "eo3.od int.eo3 = pair_order.o1 int.po" by simp
lemma "eo3.od int.eo3 = pair_order.o2 int.po" by simp
lemma "eo3.od int.eo3 = int.order" by simp

ML \<open>
  val thy = \<^theory>;
  val sources = #sources (the (Concept_Type.get_instance thy \<^const_name>\<open>int.eo3\<close>));
  val _ = \<^assert> (map #path sources = [[\<^const_name>\<open>eo3.v\<close>], [\<^const_name>\<open>eo3.od\<close>]]);
  val _ = \<^assert> (#term (nth sources 1) aconv \<^term>\<open>pair_order.o1 int.po\<close>);
  val _ =
    I.expect_equalities
      (I.equalities_of
        (I.def_sub ("eo3", "of") \<^type_name>\<open>eo3\<close> "'a pair_order" [("v", "G")] []) thy)
      ["order.carrier (pair_order.o1 G) = order.carrier (pair_order.o2 G)",
       "order.le (pair_order.o1 G) = order.le (pair_order.o2 G)"];
  (*the two values of one clause, by their routes*)
  val _ =
    EQ.expect_about
      (EQ.start false false true ("eo3", "of2") ([I.a], \<^type_name>\<open>eo3\<close>)
        [("G", "'a pair_order")] [("v", "G")] [] thy)
      [[EQ.value_at "od.carrier" (SOME (0, "v.o1.carrier")) (0, "v.o2.carrier")],
       [EQ.value_at "od.le" (SOME (0, "v.o1.le")) (0, "v.o2.le")]];
  (*a header, however, cannot give v by a view whose o1 and o2 may differ: the closure of its
    node equations would reach od by two terms*)
  val twice =
    error_of thy
      {no_type_reuse = false, name = Binding.name "pe", args = [a], parent = NONE,
       items =
        [view "p" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>pair_order\<close>) [],
         view "e" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>eo3\<close>) [("v", "p")]]};
  val _ =
    I.check twice
      ("The component \"e.od.carrier\" is specified twice: by \"e.v.o1.carrier\" and by " ^
       "\"e.v.o2.carrier\"");
\<close>

text \<open>Headers that give two nodes of a view by one node, one inside the other: t2 gives both
  pair orders of its pp by its b, and both orders of b by its a.  int.t2 gives the pp: the
  closure makes two sources at b and four at a, one for each route; at each path the first is
  stored: through p1 at b, through p1 and o1 at a\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>pp\<close>, args = [a], parent = NONE,
    items =
     [view "p1" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>pair_order\<close>) [],
      view "p2" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>pair_order\<close>) []]} #> snd\<close>
setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>t2\<close>, args = [a], parent = NONE,
    items =
     [order_view "a" [],
      view "b" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>pair_order\<close>) [("o1", "a"), ("o2", "a")],
      view "v" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>pp\<close>) [("p1", "b"), ("p2", "b")]]} #> snd\<close>
setup \<open>
  I.def_global ("int", "pp") ([I.intT], \<^type_name>\<open>pp\<close>) [("p1", "int.po"), ("p2", "int.po")]
  #> snd #>
  I.def_global ("int", "t2") ([I.intT], \<^type_name>\<open>t2\<close>) [("v", "int.pp")] #> snd\<close>

lemma "t2.a int.t2 = int.order" by simp

ML \<open>
  (*whether the instance c stores these sources: each by its path, term and number of premises*)
  fun stores thy c expected =
    eq_list (fn ((path, t, n), (path', t', n')) => path = path' andalso t aconv t' andalso n = n')
      (map (fn {path, term, equation, ...} => (path, term, Thm.nprems_of equation))
        (#sources (the (Concept_Type.get_instance thy c))), expected);
  val _ =
    \<^assert> (stores \<^theory> \<^const_name>\<open>int.t2\<close>
      [([\<^const_name>\<open>t2.v\<close>], \<^term>\<open>int.pp\<close>, 0),
       ([\<^const_name>\<open>t2.b\<close>], \<^term>\<open>pp.p1 int.pp\<close>, 0),
       ([\<^const_name>\<open>t2.a\<close>], \<^term>\<open>pair_order.o1 (pp.p1 int.pp)\<close>, 0)]);
\<close>


text \<open>A clause that gives not the whole view but the node of its node equation: the node has
  two names, ordered_group.ord (ee.v X) and ee.od X, and the source is recorded by both.\<close>

setup \<open>
  I.def_global ("int", "ee7") ([I.intT], \<^type_name>\<open>ee\<close>)
    [("v.ord", "int.order"), ("v.mult", "(+)"), ("v.one", "0"), ("v.inv", "uminus"),
     ("v.norm", "\<lambda>x. nat \<bar>x\<bar>")] #> snd\<close>

lemma "ordered_group.ord (ee.v int.ee7) = int.order" by simp
lemma "ee.od int.ee7 = int.order" by simp

ML \<open>
  val thy = \<^theory>;
  val sources = #sources (the (Concept_Type.get_instance thy \<^const_name>\<open>int.ee7\<close>));
  val _ =
    \<^assert> (map #path sources =
      [[\<^const_name>\<open>ee.v\<close>, \<^const_name>\<open>ordered_group.ord\<close>], [\<^const_name>\<open>ee.od\<close>]]);
\<close>

text \<open>A clause that gives a view below the node of a node equation: GA of the group_hom h of
  v.  By the node equation of v that group_hom is d, so the source is also at GA of d.  The
  node equation of GA gives the monoid MA of its monoid_hom a source, and by the node equation
  of d that monoid_hom is mh.\<close>

setup \<open>fn thy =>
  let
    val ctxt = Proof_Context.init_global thy |> fold (Variable.declare_typ o TFree) [a, b];
    val GT = Syntax.read_typ ctxt "'a group" and HT = Syntax.read_typ ctxt "'b group";
    val ([g, h], ctxt) = Proof_Context.add_fixes
      [(Binding.name "G", SOME GT, NoSyn), (Binding.name "H", SOME HT, NoSyn)] ctxt;
  in
    Concept_Type.define_instance ctxt
      {family = NONE, name = I.qb "he" "of3", define = true,
       concept = ([TFree a, TFree b], \<^type_name>\<open>he\<close>), params = [Free (g, GT), Free (h, HT)],
       where_ =
        map (pair true o apfst I.path)
         [("v.h.GA", "G"), ("v.h.GB", "H"), ("v.h.map", "\<lambda>x. undefined")],
       premises = [], conditions = NONE} thy
    |> I.no_equalities thy |> snd
  end\<close>

ML \<open>
  val thy = \<^theory>;
  val sources = #sources (the (Concept_Type.get_instance thy \<^const_name>\<open>he.of3\<close>));
  val h = [\<^const_name>\<open>he.v\<close>, \<^const_name>\<open>hw.h\<close>];
  (*the two that the clauses give; each by its other name; the monoids, by the name that the
    selector Simpset gives them only*)
  val _ =
    \<^assert> (map #path sources =
      [h @ [\<^const_name>\<open>group_hom.GA\<close>], h @ [\<^const_name>\<open>group_hom.GB\<close>],
       [\<^const_name>\<open>he.d\<close>, \<^const_name>\<open>group_hom.GA\<close>], [\<^const_name>\<open>he.d\<close>, \<^const_name>\<open>group_hom.GB\<close>],
       [\<^const_name>\<open>he.mh\<close>, \<^const_name>\<open>monoid_hom.MA\<close>], [\<^const_name>\<open>he.mh\<close>, \<^const_name>\<open>monoid_hom.MB\<close>]]);
\<close>

lemma "concept G \<Longrightarrow> group_hom.GA (he.d (he.of3 G H)) = G" by simp
lemma "concept G \<Longrightarrow> group_hom.GA (hw.h (he.v (he.of3 G H))) = G" by simp
lemma "concept G \<Longrightarrow> monoid_hom.MA (he.mh (he.of3 G H)) = group.monoid G" by simp
lemma "concept H \<Longrightarrow> monoid_hom.MB (he.mh (he.of3 G H)) = group.monoid H" by simp


text \<open>A header's node equation whose node ends at a view with a node equation of its own is
  closed at the declaration: gw gives the ordered group of its ee as its own, so the order od
  of the ee, the other name of the order of that group, is the order of gw.w on a variable
  too.  A source that is moved is pulled from all the same: the source of int.gw at the view
  v of its ee is moved to gw.w, and the order od of the ee gets its source by the node
  equation of ee.  That source can be moved again, to the order of gw.w, which lies below the
  source at gw.w; that source has no premise, so the order of gw.w is reached only through it
  and nothing is stored there.\<close>

ML \<open>
  fun simp_proves ctxt s =
    let val prop = Syntax.read_prop ctxt s in
      can (fn () =>
        Goal.prove ctxt [] [] prop (fn {context = c, ...} => HEADGOAL (asm_full_simp_tac c))) ()
    end;
\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>gw\<close>, args = [a], parent = NONE,
    items =
     [view "w" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>) [],
      view "c" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ee\<close>) [("v", "w")]]} #> snd\<close>
setup \<open>I.def_global ("int", "gw") ([I.intT], \<^type_name>\<open>gw\<close>) [("c.v", "int.og")] #> snd\<close>

lemma "ordered_group.ord (ee.v (gw.c int.gw)) = int.order" by simp
lemma "ee.od (gw.c int.gw) = int.order" by simp

lemmas node_od = [[concept_selector "ee.od (gw.c S)"]]

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val _ =
    \<^assert> (map #path (#sources (the (Concept_Type.get_instance thy \<^const_name>\<open>int.gw\<close>))) =
      [[\<^const_name>\<open>gw.c\<close>, \<^const_name>\<open>ee.v\<close>], [\<^const_name>\<open>gw.w\<close>]]);
  (*the node equation that the declaration makes: by the user's simp, the selector Simpset and
    the attribute; both names of the order reach one term*)
  val _ = \<^assert> (simp_proves ctxt "ee.od (gw.c S) = ordered_group.ord (gw.w S)");
  val _ =
    \<^assert> (simp_proves ctxt "ordered_group.ord (ee.v (gw.c S)) = ee.od (gw.c S)");
  val _ =
    \<^assert> (Thm.term_of (Thm.rhs_of (the (Concept_Type.selector_rewrite ctxt
        (Thm.cterm_of ctxt (Syntax.read_term ctxt "ee.od (gw.c (S :: 'a gw))"))))) aconv
      Syntax.read_term ctxt "ordered_group.ord (gw.w (S :: 'a gw))");
  val _ =
    \<^assert> (Thm.prop_of @{thm node_od} aconv
      Logic.varify_global
        (Syntax.read_prop ctxt "ee.od (gw.c (S :: 'a gw)) = ordered_group.ord (gw.w S)"));
  (*the written node first, then the one made of it, each by the constants of its views*)
  val _ =
    \<^assert> (map #views (Concept_Type.provided_views thy \<^const_name>\<open>gw.c\<close>) =
      [[\<^const_name>\<open>ee.v\<close>], [\<^const_name>\<open>ee.od\<close>]]);
\<close>

text \<open>An instance that gives the ordered group of the ee of gw by a parameter: the source at gw.w
  needs concept G, so the source that the order od of the ee gets, moved to the order of gw.w,
  is stored below it.  Simp reaches that order whenever it cannot prove concept G.  Where the
  clause ends, at the upper name of the ordered group, the node equation of gw comes before the
  source of the clause, so both names of the ordered group reach one term without concept G.\<close>

setup \<open>I.def_sub ("gw", "k") \<^type_name>\<open>gw\<close> "'a ordered_group" [("c.v", "G")] [] #> snd\<close>

lemma "ee.od (gw.c (gw.k G H)) = ordered_group.ord G" by simp
lemma "ordered_group.ord (ee.v (gw.c (gw.k G H))) = ordered_group.ord G" by simp
lemma "ordered_group.ord (gw.w (gw.k G H)) = ordered_group.ord G" by simp
lemma "concept G \<Longrightarrow> gw.w (gw.k G H) = G" by simp
lemma "gw.w (gw.k G H) = ee.v (gw.c (gw.k G H))" by simp

ML \<open>
  val _ =
    \<^assert> (stores \<^theory> \<^const_name>\<open>gw.k\<close>
      [([\<^const_name>\<open>gw.c\<close>, \<^const_name>\<open>ee.v\<close>], \<^term>\<open>G :: 'a ordered_group\<close>, 1),
       ([\<^const_name>\<open>gw.w\<close>], \<^term>\<open>G :: 'a ordered_group\<close>, 1),
       ([\<^const_name>\<open>gw.w\<close>, \<^const_name>\<open>ordered_group.ord\<close>],
         \<^term>\<open>ordered_group.ord (G :: 'a ordered_group)\<close>, 0)]);
\<close>

text \<open>The ordered group of the ee of gw given by int.og after a carrier not found the same as
  its own: the source of that clause rests on the equality proved, but the hidden field of the
  instance is True, so its equation has no premise concept x, nor has the source moved to gw.w.
  As for int.gw, the order of gw.w is reached only through that source and nothing is stored
  there.\<close>

setup \<open>fn thy =>
  let
    val step =
      EQ.start false false true ("eqn", "gw") ([I.intT], \<^type_name>\<open>gw\<close>) []
        [("c.v.carrier", "{x. True}"), ("c.v", "int.og")] [] thy;
    val _ = EQ.expect step ["{x :: int. True} = UNIV"];
  in #2 (EQ.finish EQ.auto step thy) end\<close>

ML \<open>
  val _ =
    \<^assert> (stores \<^theory> \<^const_name>\<open>eqn.gw\<close>
      [([\<^const_name>\<open>gw.c\<close>, \<^const_name>\<open>ee.v\<close>], \<^term>\<open>int.og\<close>, 0),
       ([\<^const_name>\<open>gw.w\<close>], \<^term>\<open>int.og\<close>, 0)]);
\<close>

lemma "ee.od (gw.c eqn.gw) = int.order" by simp
lemma "ordered_group.ord (gw.w eqn.gw) = int.order" by simp

text \<open>A source made below a source of an alias: the header of kc gives the monoid of q2 as that of
  the group of q.  ku and km are given by q2 = int.group and others = kt.kc, recognised as a
  whole; the source at q is kt.kc's, and the clause of q2 makes a source of the monoid of the
  group of q.  Where the clause others is not transparent, as for ku, simp does not use the
  source at q, so the one made below it is stored, and both names of that monoid reach the
  monoid of int.group.  Where it is, as for km, simp reaches that monoid through the source at
  q, and the one made below it is not stored\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>kc\<close>, args = [a], parent = NONE,
    items =
     [view "q" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>) [],
      view "q2" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>)
        [("monoid", "group.monoid (ordered_group.group q)")]]} #> snd\<close>

setup \<open>fn thy =>
  let
    val kc = ([I.intT], \<^type_name>\<open>kc\<close>);
    val (_, thy) = I.def_global ("kt", "kc") kc [("q", "int.og"), ("q2.inv", "uminus")] thy;
    fun def q others_mark =
      I.def_marks false (q, "kc") kc
        [(false, ("q2", "int.group")), (others_mark, ("others", "kt.kc"))];
    val (_, thy) = def "ku" false thy;
    val (_, thy) = def "km" true thy;
  in thy end\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  (*the paths of the sources stored, each with whether simp uses it*)
  fun sources c =
    map (fn {path, in_simp, ...} => (path, in_simp))
      (#sources (the (Concept_Type.get_instance thy c)));
  val q = \<^const_name>\<open>kc.q\<close>;
  val q2 = \<^const_name>\<open>kc.q2\<close>;
  val monoid_of_q = [q, \<^const_name>\<open>ordered_group.group\<close>, \<^const_name>\<open>group.monoid\<close>];
  val _ =
    \<^assert> (sources \<^const_name>\<open>ku.kc\<close> =
      [([q2], true), ([], false), ([q], false), (monoid_of_q, true)]);
  val _ = \<^assert> (sources \<^const_name>\<open>km.kc\<close> = [([q2], true), ([], true), ([q], true)]);
  val _ =
    U.becomes_in ctxt "group.monoid (ordered_group.group (kc.q ku.kc))" "group.monoid int.group";
  val _ = U.becomes_in ctxt "group.monoid (kc.q2 ku.kc)" "group.monoid int.group";
\<close>

text \<open>A header two levels above gw: qg gives the ordered group of its gw as its own, and dq gives
  the ee of the gw of its qg as a whole.  The declaration of dq pulls that node equation through
  the node equations of gw.c, to gw.w and to the order of gw.w, and moves both by the node
  equation of qg.g, to qg.u and to the order of qg.u.  The two that are pulled can be moved
  again, so they are only steps on the way; the order of qg.u lies below the node equation at
  qg.u, which has no premise, so it is not stored either.  Both names of the order reach one
  term.\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>qg\<close>, args = [a], parent = NONE,
    items =
     [view "u" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>) [],
      view "g" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>gw\<close>) [("w", "u")]]} #> snd\<close>
setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>dq\<close>, args = [a], parent = NONE,
    items =
     [view "E" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ee\<close>) [],
      view "q" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>qg\<close>) [("g.c", "E")]]} #> snd\<close>

lemma "qg.u (dq.q S) = ee.v (dq.E S)" by simp
lemma "ordered_group.ord (qg.u (dq.q S)) = ee.od (dq.E S)" by simp
lemma "ordered_group.ord (gw.w (qg.g (dq.q S))) = ee.od (gw.c (qg.g (dq.q S)))" by simp

ML \<open>
  val _ =
    \<^assert> (map #views (Concept_Type.provided_views \<^theory> \<^const_name>\<open>dq.q\<close>) =
      [[\<^const_name>\<open>qg.g\<close>, \<^const_name>\<open>gw.c\<close>], [\<^const_name>\<open>qg.u\<close>]]);
\<close>

text \<open>A header in the composition shape: the hom g of hcomp starts at the group GB of f, so the
  monoid MA of g is the monoid MB of f.  hce gives g of its hcomp by its own hom h.  Its
  declaration reaches the monoid MB of f by two routes, with two terms, and stores one of them;
  both names of that monoid reach the monoid MA of h.  Which of the two terms is stored is left
  open, and not tested.\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>hcomp\<close>,
    args = [a, b, ("'c", \<^sort>\<open>type\<close>)], parent = NONE,
    items =
     [view "f" ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>group_hom\<close>) [],
      view "g" ([\<^typ>\<open>'b\<close>, \<^typ>\<open>'c\<close>], \<^type_name>\<open>group_hom\<close>) [("GA", "group_hom.GB f")]]}
  #> snd\<close>

lemma
  "monoid_hom.MA (group_hom.monoid_hom (hcomp.g S)) =
    monoid_hom.MB (group_hom.monoid_hom (hcomp.f S))"
  by simp

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>hce\<close>,
    args = [a, b, ("'c", \<^sort>\<open>type\<close>)], parent = NONE,
    items =
     [view "h" ([\<^typ>\<open>'b\<close>, \<^typ>\<open>'c\<close>], \<^type_name>\<open>group_hom\<close>) [],
      view "d" ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>, \<^typ>\<open>'c\<close>], \<^type_name>\<open>hcomp\<close>) [("g", "h")]]}
  #> snd\<close>

lemma
  "monoid_hom.MB (group_hom.monoid_hom (hcomp.f (hce.d S))) =
    monoid_hom.MA (group_hom.monoid_hom (hce.h S))"
  by simp
lemma
  "group.monoid (group_hom.GB (hcomp.f (hce.d S))) =
    monoid_hom.MA (group_hom.monoid_hom (hce.h S))"
  by simp

ML \<open>
  val mh = \<^const_name>\<open>group_hom.monoid_hom\<close>;
  val _ =
    \<^assert> (map #views (Concept_Type.provided_views \<^theory> \<^const_name>\<open>hcomp.g\<close>) =
      [[\<^const_name>\<open>group_hom.GA\<close>], [mh, \<^const_name>\<open>monoid_hom.MA\<close>]]);
  val _ =
    \<^assert> (map #views (Concept_Type.provided_views \<^theory> \<^const_name>\<open>hce.d\<close>) =
      [[\<^const_name>\<open>hcomp.g\<close>], [\<^const_name>\<open>hcomp.f\<close>, \<^const_name>\<open>group_hom.GB\<close>],
       [\<^const_name>\<open>hcomp.f\<close>, mh, \<^const_name>\<open>monoid_hom.MB\<close>]]);
\<close>

text \<open>A header that gives the top of a tower of homs as a whole: the declaration closes its node
  equation through every level below it, each level by the name of the endpoint\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>goh\<close>, args = [a, b], parent = NONE,
    items =
     [view "OG" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>) [],
      view "k" ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>og_hom\<close>) [("OA", "OG")]]} #> snd\<close>

lemma "group_hom.GA (og_hom.group_hom (goh.k S)) = ordered_group.group (goh.OG S)" by simp
lemma
  "monoid_hom.MA (group_hom.monoid_hom (og_hom.group_hom (goh.k S))) =
    group.monoid (ordered_group.group (goh.OG S))"
  by simp
lemma
  "group.monoid (group_hom.GA (og_hom.group_hom (goh.k S))) =
    monoid_hom.MA (group_hom.monoid_hom (og_hom.group_hom (goh.k S)))"
  by simp

ML \<open>
  val gh = \<^const_name>\<open>og_hom.group_hom\<close> and mh = \<^const_name>\<open>group_hom.monoid_hom\<close>;
  val _ =
    \<^assert> (map #views (Concept_Type.provided_views \<^theory> \<^const_name>\<open>goh.k\<close>) =
      [[\<^const_name>\<open>og_hom.OA\<close>], [gh, \<^const_name>\<open>group_hom.GA\<close>],
       [gh, mh, \<^const_name>\<open>monoid_hom.MA\<close>]]);
\<close>

text \<open>A header that gives both endpoints of a hom: the monoids of the hom are those of the
  endpoints.  An instance that gives the hom as a whole by a parameter reaches them without
  its premise; one that gives the endpoints of the hom by parameters stores the monoid below
  each of them too, as the source of the endpoint needs a premise\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>gp\<close>, args = [a, b], parent = NONE,
    items =
     [view "G" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>) [],
      view "H" ([\<^typ>\<open>'b\<close>], \<^type_name>\<open>group\<close>) [],
      view "h" ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>group_hom\<close>) [("GA", "G"), ("GB", "H")]]}
  #> snd\<close>

lemma "monoid_hom.MA (group_hom.monoid_hom (gp.h S)) = group.monoid (gp.G S)" by simp
lemma "monoid_hom.MB (group_hom.monoid_hom (gp.h S)) = group.monoid (gp.H S)" by simp

ML \<open>
  (*an instance gp.name with parameters of these names and types*)
  fun gp_instance name params clauses thy =
    let
      val ctxt = Proof_Context.init_global thy |> fold (Variable.declare_typ o TFree) [a, b];
      val Ts = map (Syntax.read_typ ctxt o #2) params;
      val (xs, ctxt) =
        Proof_Context.add_fixes
          (map2 (fn (x, _) => fn T => (Binding.name x, SOME T, NoSyn)) params Ts) ctxt;
    in
      Concept_Type.define_instance ctxt
        {family = NONE, name = I.qb "gp" name, define = true,
         concept = ([TFree a, TFree b], \<^type_name>\<open>gp\<close>), params = map Free (xs ~~ Ts),
         where_ = map (pair true o apfst I.path) clauses,
         premises = [], conditions = NONE} thy
      |> I.no_equalities thy |> snd
    end;
\<close>

setup \<open>
  gp_instance "of" [("F", "('a, 'b) group_hom")] [("h", "F")] #>
  gp_instance "of2" [("K", "'a group"), ("L", "'b group")]
    [("h.GA", "K"), ("h.GB", "L"), ("h.map", "\<lambda>x. undefined")]\<close>

lemma
  "monoid_hom.MA (group_hom.monoid_hom (gp.h (gp.of F))) = monoid_hom.MA (group_hom.monoid_hom F)"
  by simp

ML \<open>
  val thy = \<^theory>;
  fun paths c = map #path (#sources (the (Concept_Type.get_instance thy c)));
  val G = \<^const_name>\<open>gp.G\<close> and H = \<^const_name>\<open>gp.H\<close> and h = \<^const_name>\<open>gp.h\<close>
  and monoid = \<^const_name>\<open>group.monoid\<close>;
  val _ = \<^assert> (map #views (Concept_Type.provided_views thy h) =
    [[\<^const_name>\<open>group_hom.GA\<close>], [\<^const_name>\<open>group_hom.GB\<close>],
     [\<^const_name>\<open>group_hom.monoid_hom\<close>, \<^const_name>\<open>monoid_hom.MA\<close>],
     [\<^const_name>\<open>group_hom.monoid_hom\<close>, \<^const_name>\<open>monoid_hom.MB\<close>]]);
  val _ = \<^assert> (paths \<^const_name>\<open>gp.of\<close> = [[h], [G], [H]]);
  val _ =
    \<^assert> (paths \<^const_name>\<open>gp.of2\<close> =
      [[h, \<^const_name>\<open>group_hom.GA\<close>], [h, \<^const_name>\<open>group_hom.GB\<close>], [G], [H],
       [G, monoid], [H, monoid]]);
\<close>

text \<open>Where the clauses of gp.of2 end, at the upper names of the endpoints, the node equations of
  gp.h come before the sources of the clauses, whose premises simp cannot prove here: both names
  of an endpoint reach one term without concept K, and the step there comes from the concept, in
  the selector Simpset too.  So a simp rule on an endpoint by its lower name applies at the
  upper name; one written by its upper name is stored by its lower name, and so applies at both.
  The instance stores its sources at both names of each endpoint and at their monoids, each with
  its premise\<close>

definition gp_tag :: "'a group \<Rightarrow> bool" where "gp_tag G = True"

lemma gp_tag_G [simp]: "gp_tag (gp.G S)" by (simp add: gp_tag_def)

lemma "group_hom.GA (gp.h (gp.of2 K L)) = gp.G (gp.of2 K L)" by simp
lemma "group_hom.GB (gp.h (gp.of2 K L)) = gp.H (gp.of2 K L)" by simp
lemma "gp_tag (group_hom.GA (gp.h (gp.of2 K L)))" by simp
lemma gp_tag_GB [simp]: "gp_tag (group_hom.GB (gp.h (gp.of2 K L)))" by (simp add: gp_tag_def)
lemma "gp_tag (gp.H (gp.of2 K L))" by simp
lemma "gp_tag (group_hom.GB (gp.h (gp.of2 K L)))" by simp
lemma "concept K \<Longrightarrow> group_hom.GA (gp.h (gp.of2 K L)) = K" by simp

ML \<open>
  val _ =
    let
      val ctxt = \<^context>;
      val upper = "group_hom.GA (gp.h (gp.of2 (K :: 'a group) (L :: 'b group)))";
      val lower = "gp.G (gp.of2 (K :: 'a group) (L :: 'b group))";
      val k = \<^term>\<open>K :: 'a group\<close> and l = \<^term>\<open>L :: 'b group\<close>;
      val GA = \<^const_name>\<open>group_hom.GA\<close> and GB = \<^const_name>\<open>group_hom.GB\<close>;
    in
      U.expect_at_head ctxt upper
        (SOME (lower, Concept_Type.Comes_From_Concept \<^type_name>\<open>gp\<close>));
      U.becomes_in ctxt upper lower;
      \<^assert> (stores \<^theory> \<^const_name>\<open>gp.of2\<close>
        [([h, GA], k, 1), ([h, GB], l, 1), ([G], k, 1), ([H], l, 1),
         ([G, monoid], \<^term>\<open>group.monoid (K :: 'a group)\<close>, 1),
         ([H, monoid], \<^term>\<open>group.monoid (L :: 'b group)\<close>, 1)])
    end;
\<close>

text \<open>Views given by clauses beside views recognised of others = t: a source made both of a
  clause and of a view recognised of others is made of the clause.  dq8 says that GA of its
  views h and k is its view G, that h of m2 is h, and that mon of m is the monoid of G.  dq8.x
  gives m2 and mon of m by clauses and the rest by others = dq8.y M, not transparent, which simp
  does not use.  At G the clause of m2 makes GA (hw.h M), and the view k recognised of others
  GA (dq8.k (dq8.y M)); the one that simp uses is stored, so every way of writing G and its
  monoid reaches one term.  No field of G has a name, since the source stored there is made of
  a clause, not of others; the other fields of the views recognised of others keep theirs.
  dq8.x2 gives GA of h by K beside others = dq8.y2 K L, whose own G is K: the sources made of
  the clause at G and at its monoid need concept K and are stored, not those made of others,
  whose hidden field is True.
  A request for dq8.x2 also reads its views recognised of others: there GA of k reaches G of
  dq8.y2 K L, while G, whose source needs concept K, stays.  dq8.xd gives h of m2 as the view k
  of dq8.y M, beside others = dq8.y M, and dq8.xc gives GA of h of m2 as GA of that view: the
  clause and the view k recognised of others make one source at G, made of the clause, so simp
  uses it and no field of G has a name.  dq8.xt gives m2 by a clause and the rest by
  others = dq8.y M, transparent: simp uses both terms at G, but those made of others come last,
  so the one stored is made of the clause and no field of G has a name\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>monwrap\<close>, args = [a],
    parent = NONE, items = [view "mon" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>monoid\<close>) []]} #> snd\<close>
setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>dq8\<close>, args = [a, b], parent = NONE,
    items =
     [view "G" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>) [],
      view "h" ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>group_hom\<close>) [("GA", "G")],
      view "k" ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>group_hom\<close>) [("GA", "G")],
      view "m2" ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>hw\<close>) [("h", "h")],
      view "m" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>monwrap\<close>) [("mon", "group.monoid G")]]}
  #> snd\<close>

ML \<open>
  (*an instance dq8.name with parameters of these names and types; each clause with whether it
    is transparent*)
  fun dq8_instance name params clauses thy =
    let
      val ctxt = Proof_Context.init_global thy |> fold (Variable.declare_typ o TFree) [a, b];
      val Ts = map (Syntax.read_typ ctxt o #2) params;
      val (xs, ctxt) =
        Proof_Context.add_fixes
          (map2 (fn (x, _) => fn T => (Binding.name x, SOME T, NoSyn)) params Ts) ctxt;
    in
      Concept_Type.define_instance ctxt
        {family = NONE, name = I.qb "dq8" name, define = true,
         concept = ([TFree a, TFree b], \<^type_name>\<open>dq8\<close>), params = map Free (xs ~~ Ts),
         where_ = map (apsnd (apfst I.path)) clauses, premises = [], conditions = NONE} thy
      |> I.no_equalities thy |> snd
    end;
\<close>

setup \<open>
  let
    val M = [("M", "('a, 'b) hw")] and KL = [("K", "'a group"), ("L", "'b group")];
    val monoid = "group.monoid (group_hom.GA (hw.h M))";
    val undef = "\<lambda>x. undefined";
  in
    dq8_instance "y" M [(true, ("m2", "M")), (true, ("m.mon", monoid)), (true, ("k", "hw.h M"))] #>
    dq8_instance "x" M
      [(true, ("m2", "M")), (true, ("m.mon", monoid)), (false, ("others", "dq8.y M"))] #>
    dq8_instance "y2" KL
      [(true, ("G", "K")), (true, ("h.GB", "L")), (true, ("h.map", undef)),
       (true, ("k.GB", "L")), (true, ("k.map", undef))] #>
    dq8_instance "x2" KL [(true, ("h.GA", "K")), (false, ("others", "dq8.y2 K L"))] #>
    dq8_instance "xd" M [(true, ("m2.h", "dq8.k (dq8.y M)")), (false, ("others", "dq8.y M"))] #>
    dq8_instance "xc" M
      [(true, ("m2.h.GA", "group_hom.GA (dq8.k (dq8.y M))")), (false, ("others", "dq8.y M"))] #>
    dq8_instance "xt" M [(true, ("m2", "M")), (true, ("others", "dq8.y M"))]
  end\<close>

lemma "dq8.G (dq8.x M) = group_hom.GA (hw.h M)" by simp
lemma "group_hom.GA (dq8.k (dq8.x M)) = group_hom.GA (hw.h M)" by simp
lemma "group.monoid (dq8.G (dq8.x M)) = monoid_hom.MA (group_hom.monoid_hom (hw.h M))" by simp
lemma "monwrap.mon (dq8.m (dq8.x M)) = monoid_hom.MA (group_hom.monoid_hom (hw.h M))" by simp
lemma "concept K \<Longrightarrow> dq8.G (dq8.x2 K L) = K" by simp
lemma "concept K \<Longrightarrow> group_hom.GA (dq8.h (dq8.x2 K L)) = K" by simp
lemma "dq8.G (dq8.xd M) = group_hom.GA (hw.h M)" by simp
lemma "dq8.G (dq8.xd M) = group_hom.GA (dq8.h (dq8.xd M))" by simp
lemma "dq8.G (dq8.xc M) = group_hom.GA (hw.h M)" by simp
lemma "group.monoid (dq8.G (dq8.xc M)) = monoid_hom.MA (group_hom.monoid_hom (hw.h M))" by simp

ML \<open>
  val _ =
    let
      val thy = \<^theory>;
      val ctxt = \<^context>;
      val G = \<^const_name>\<open>dq8.G\<close> and h = \<^const_name>\<open>dq8.h\<close>
      and k = \<^const_name>\<open>dq8.k\<close> and m2 = \<^const_name>\<open>dq8.m2\<close>
      and GA = \<^const_name>\<open>group_hom.GA\<close> and hw_h = \<^const_name>\<open>hw.h\<close>;
      val M = \<^term>\<open>M :: ('a, 'b) hw\<close> and y = \<^term>\<open>dq8.y (M :: ('a, 'b) hw)\<close>
      and y_k = \<^term>\<open>dq8.k (dq8.y (M :: ('a, 'b) hw))\<close>
      and M_h = \<^term>\<open>hw.h (M :: ('a, 'b) hw)\<close>
      and K = \<^term>\<open>K :: 'a group\<close>;
      (*whether simp uses each source stored*)
      fun in_simp c = map #in_simp (#sources (the (Concept_Type.get_instance thy c)));
      (*the fields with a name of the view q, a hom, each with whether it unfolds*)
      fun hom q unfolds =
        map (fn f => (q ^ "." ^ f, unfolds)) ["MB.carrier", "MB.mult", "MB.one", "map", "GB.inv"];
      fun simp s =
        Thm.term_of (Thm.rhs_of
          (Simplifier.rewrite ctxt (Thm.cterm_of ctxt (Syntax.read_term ctxt s))));
      val KL = "(K :: 'a group) (L :: 'b group)";
      val request = U.request [\<^const_name>\<open>dq8.x2\<close>] ctxt;
    in
      \<^assert> (stores thy \<^const_name>\<open>dq8.x\<close>
        [([m2], M, 1),
         ([\<^const_name>\<open>dq8.m\<close>, \<^const_name>\<open>monwrap.mon\<close>],
          \<^term>\<open>group.monoid (group_hom.GA (hw.h (M :: ('a, 'b) hw)))\<close>, 0),
         ([], y, 0), ([k], y_k, 0), ([h], M_h, 0),
         ([G], \<^term>\<open>group_hom.GA (hw.h (M :: ('a, 'b) hw))\<close>, 0)]);
      \<^assert> (in_simp \<^const_name>\<open>dq8.x\<close> = [true, true, false, false, true, true]);
      \<^assert> (stores thy \<^const_name>\<open>dq8.x2\<close>
        [([h, GA], K, 1), ([], \<^term>\<open>dq8.y2 (K :: 'a group) (L :: 'b group)\<close>, 0),
         ([h], \<^term>\<open>dq8.h (dq8.y2 (K :: 'a group) (L :: 'b group))\<close>, 0),
         ([k], \<^term>\<open>dq8.k (dq8.y2 (K :: 'a group) (L :: 'b group))\<close>, 0),
         ([m2], \<^term>\<open>dq8.m2 (dq8.y2 (K :: 'a group) (L :: 'b group))\<close>, 0),
         ([G], K, 1),
         ([G, \<^const_name>\<open>group.monoid\<close>], \<^term>\<open>group.monoid (K :: 'a group)\<close>, 1)]);
      \<^assert> (in_simp \<^const_name>\<open>dq8.x2\<close> = [true, false, false, false, false, true, true]);
      \<^assert> (stores thy \<^const_name>\<open>dq8.xd\<close>
        [([m2, hw_h], y_k, 0), ([], y, 0), ([k], y_k, 0), ([h], y_k, 0),
         ([G], \<^term>\<open>group_hom.GA (dq8.k (dq8.y (M :: ('a, 'b) hw)))\<close>, 0)]);
      \<^assert> (in_simp \<^const_name>\<open>dq8.xd\<close> = [true, false, false, true, true]);
      \<^assert> (stores thy \<^const_name>\<open>dq8.xc\<close>
        [([m2, hw_h, GA], \<^term>\<open>group_hom.GA (dq8.k (dq8.y (M :: ('a, 'b) hw)))\<close>, 0),
         ([], y, 0), ([h], \<^term>\<open>dq8.h (dq8.y (M :: ('a, 'b) hw))\<close>, 0), ([k], y_k, 0),
         ([m2], \<^term>\<open>dq8.m2 (dq8.y (M :: ('a, 'b) hw))\<close>, 0),
         ([G], \<^term>\<open>group_hom.GA (dq8.k (dq8.y (M :: ('a, 'b) hw)))\<close>, 0)]);
      \<^assert> (in_simp \<^const_name>\<open>dq8.xc\<close> = [true, false, false, false, false, true]);
      \<^assert> (stores thy \<^const_name>\<open>dq8.xt\<close>
        [([m2], M, 1), ([], y, 0), ([k], y_k, 0), ([h], M_h, 0),
         ([G], \<^term>\<open>group_hom.GA (hw.h (M :: ('a, 'b) hw))\<close>, 0)]);
      \<^assert> (in_simp \<^const_name>\<open>dq8.xt\<close> = [true, true, true, true, true]);
      \<^assert> (U.named_fields thy \<^const_name>\<open>dq8.x\<close> = hom "k" false);
      \<^assert> (U.named_fields thy \<^const_name>\<open>dq8.x2\<close> = hom "h" false @ hom "k" false);
      \<^assert> (U.named_fields thy \<^const_name>\<open>dq8.xt\<close> = hom "k" true);
      \<^assert> (U.named_fields thy \<^const_name>\<open>dq8.xd\<close> = hom "k" false);
      \<^assert> (U.named_fields thy \<^const_name>\<open>dq8.xc\<close> = hom "h" false @ hom "k" false);
      \<^assert> (simp "monwrap.mon (dq8.m (dq8.x (M :: ('a, 'b) hw)))" aconv
        \<^term>\<open>monoid_hom.MA (group_hom.monoid_hom (hw.h (M :: ('a, 'b) hw)))\<close>);
      U.becomes_in request
        ("group_hom.GA (dq8.k (dq8.x2 " ^ KL ^ "))") ("dq8.G (dq8.y2 " ^ KL ^ ")");
      U.stays_in request ("dq8.G (dq8.x2 " ^ KL ^ ")")
    end;
\<close>

text \<open>What is stored does not depend on the order of the clauses: both instances store the same
  sources, whichever of the two clauses comes first.  The sources at d and at mh, Hm and its
  monoid_hom, need concept Hm, so the sources made below them, at GA of d and at MA of mh, are
  stored too, and hold without that premise.\<close>

ML \<open>
  fun he_instance name clauses thy =
    let
      val ctxt = Proof_Context.init_global thy |> fold (Variable.declare_typ o TFree) [a, b];
      val T = Syntax.read_typ ctxt "('a, 'b) group_hom";
      val ([m], ctxt) = Proof_Context.add_fixes [(Binding.name "Hm", SOME T, NoSyn)] ctxt;
    in
      Concept_Type.define_instance ctxt
        {family = NONE, name = I.qb "he" name, define = true,
         concept = ([TFree a, TFree b], \<^type_name>\<open>he\<close>), params = [Free (m, T)],
         where_ = map (pair true o apfst I.path) clauses,
         premises = [], conditions = NONE} thy
      |> I.no_equalities thy |> snd
    end;
\<close>

setup \<open>
  he_instance "o1" [("v.h.GA", "group_hom.GA Hm"), ("v.h", "Hm")] #>
  he_instance "o2" [("v.h", "Hm"), ("v.h.GA", "group_hom.GA Hm")]\<close>

lemma "concept Hm \<Longrightarrow> group_hom.GA (he.d (he.o1 Hm)) = group_hom.GA Hm" by simp
lemma "concept Hm \<Longrightarrow> group_hom.GA (he.d (he.o2 Hm)) = group_hom.GA Hm" by simp

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  fun paths c = map #path (#sources (the (Concept_Type.get_instance thy c)));
  val v = \<^const_name>\<open>he.v\<close> and h = \<^const_name>\<open>hw.h\<close> and d = \<^const_name>\<open>he.d\<close>
  and GA = \<^const_name>\<open>group_hom.GA\<close> and mh = \<^const_name>\<open>he.mh\<close>
  and MA = \<^const_name>\<open>monoid_hom.MA\<close>;
  val _ =
    \<^assert> (paths \<^const_name>\<open>he.o1\<close> = [[v, h, GA], [v, h], [d, GA], [d], [mh], [mh, MA]]);
  val _ =
    \<^assert> (paths \<^const_name>\<open>he.o2\<close> = [[v, h], [v, h, GA], [d], [d, GA], [mh], [mh, MA]]);
  val _ =
    ["he.o1", "he.o2"] |> List.app (fn c =>
      (\<^assert> (simp_proves ctxt ("group_hom.GA (he.d (" ^ c ^ " Hm)) = group_hom.GA Hm"));
       \<^assert> (simp_proves ctxt
        ("monoid_hom.MA (he.mh (" ^ c ^ " Hm)) = monoid_hom.MA (group_hom.monoid_hom Hm)"))));
\<close>

text \<open>A source above the node of a node equation, but below the view: the clause gives the
  lattice h of v, and the header says that the order of that lattice is od.\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>lh\<close>, args = [a], parent = NONE,
    items = [view "h" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>lat\<close>) []]} #> snd\<close>
setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>el2\<close>, args = [a], parent = NONE,
    items =
     [order_view "od" [], view "v" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>lh\<close>) [("h.order", "od")]]} #> snd\<close>
setup \<open>I.def_sub ("el2", "of") \<^type_name>\<open>el2\<close> "'a lat" [("v.h", "G")] [] #> snd\<close>

lemma "el2.od (el2.of G H) = lat.order G" by simp

text \<open>The path of a header's node is renamed until no node equation applies: here twice, by
  the node equation of pl and then by that of el.\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>xo\<close>, args = [a], parent = NONE,
    items =
     [order_view "od2" [],
      view "w" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>el\<close>) [("v.h.order", "od2")]]} #> snd\<close>

lemma "el.od (xo.w S) = xo.od2 S" by simp


text \<open>Two clauses of which one gives a node below the other make one path, gw.w, with two
  terms.  The one whose hidden field is True is stored, whichever clause comes first: its
  equation has no condition.  A source that a clause gives keeps its path; gw.p3 stores the
  order of gw.w below it, made by the node equation that the declaration of gw makes, as the
  source at gw.w needs concept G.\<close>

setup \<open>
  I.def_sub ("gw", "p1") \<^type_name>\<open>gw\<close> "'a ordered_group" [("c", "ee.of G H"), ("c.v", "G")] [] #> snd #>
  I.def_sub ("gw", "p2") \<^type_name>\<open>gw\<close> "'a ordered_group" [("c.v", "G"), ("c", "ee.of G H")] [] #> snd #>
  I.def_sub ("gw", "p3") \<^type_name>\<open>gw\<close> "'a ordered_group" [("w", "G"), ("c", "ee.of G H")] [] #> snd\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  fun at_w c =
    #term (the (find_first (fn {path, ...} => path = [\<^const_name>\<open>gw.w\<close>])
      (#sources (the (Concept_Type.get_instance thy c)))));
  val _ = \<^assert> (at_w \<^const_name>\<open>gw.p1\<close> aconv \<^term>\<open>ee.v (ee.of (G :: 'a ordered_group) H)\<close>);
  val _ = \<^assert> (at_w \<^const_name>\<open>gw.p2\<close> aconv \<^term>\<open>ee.v (ee.of (G :: 'a ordered_group) H)\<close>);
  val _ = \<^assert> (simp_proves ctxt "ordered_group.ord (gw.w (gw.p1 G H)) = ordered_group.ord G");
  val _ = \<^assert> (simp_proves ctxt "gw.w (gw.p1 G H) = ee.v (ee.of G H)");
  val _ = \<^assert> (simp_proves ctxt "ordered_group.ord (gw.w (gw.p2 G H)) = ordered_group.ord G");
  val _ = \<^assert> (simp_proves ctxt "gw.w (gw.p2 G H) = ee.v (ee.of G H)");
  (*the path that a clause gives: once, with the term of the clause*)
  val at_w3 =
    filter (fn {path, ...} => path = [\<^const_name>\<open>gw.w\<close>])
      (#sources (the (Concept_Type.get_instance thy \<^const_name>\<open>gw.p3\<close>)));
  val _ = \<^assert> (length at_w3 = 1 andalso #term (hd at_w3) aconv \<^term>\<open>G :: 'a ordered_group\<close>);
  fun paths c = map #path (#sources (the (Concept_Type.get_instance thy c)));
  val gw_w = \<^const_name>\<open>gw.w\<close> and gw_c = \<^const_name>\<open>gw.c\<close>;
  val _ =
    \<^assert> (paths \<^const_name>\<open>gw.p1\<close> = [[gw_c], [gw_c, \<^const_name>\<open>ee.v\<close>], [gw_w]]);
  val _ =
    \<^assert> (paths \<^const_name>\<open>gw.p3\<close> =
      [[gw_w], [gw_c], [gw_w, \<^const_name>\<open>ordered_group.ord\<close>]]);
  val _ = \<^assert> (simp_proves ctxt "ordered_group.ord (gw.w (gw.p3 G H)) = ordered_group.ord G");
\<close>

text \<open>A source of the instance's own type, at the empty path, is no source on the way to the
  sources that are made: a refinement of ee whose instance takes all from int.ee and gives v
  again gets the source of od by the node equation.\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>eer\<close>, args = [a],
    parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ee\<close>), items = []} #> snd\<close>
setup \<open>
  I.def_global ("int", "eer") ([I.intT], "Node_Test.eer") [("ee", "int.ee"), ("v", "int.og")]
  #> snd\<close>

lemma "ee.od int.eer = int.order" by simp

ML \<open>
  val _ =
    \<^assert> (map #path (#sources (the (Concept_Type.get_instance \<^theory> \<^const_name>\<open>int.eer\<close>))) =
      [[], [\<^const_name>\<open>ee.v\<close>], [\<^const_name>\<open>ee.od\<close>]]);
\<close>

text \<open>A source whose path has views of major parents only, and whose term has the hidden field
  True, still has a premise on an instance with a premise: those views keep the hidden field of
  the instance.  So a refinement of ee with a type of its own, whose instance takes all of ee
  from ee.of and gives v again, stores the source made below it, which needs no premise.\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>eeo\<close>, args = [a],
    parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ee\<close>), items = [field "tag" \<^typ>\<open>'a set\<close>]}
  #> snd\<close>
setup \<open>
  I.def_sub ("eeo", "p") \<^type_name>\<open>eeo\<close> "'a ordered_group"
    [("ee", "ee.of G H"), ("v", "G"), ("tag", "H")] ["finite H"] #> snd\<close>

lemma "ee.od (eeo.ee (eeo.p G H)) = ordered_group.ord G" by simp

ML \<open>
  val E = \<^const_name>\<open>eeo.ee\<close>;
  val _ =
    \<^assert> (map #path (#sources (the (Concept_Type.get_instance \<^theory> \<^const_name>\<open>eeo.p\<close>))) =
      [[E], [E, \<^const_name>\<open>ee.v\<close>], [E, \<^const_name>\<open>ee.od\<close>]]);
\<close>


text \<open>Where no term that is made for a path has the hidden field True, the first made is
  stored, so the order of the clauses decides there: two views that give their major parent by
  one node, the one given by a parameter, the other by an instance with a premise.\<close>

setup \<open>Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>g2m\<close>, args = [a], parent = NONE,
  items = [view "m" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>monoid\<close>) [],
           view "g1" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>) [("monoid", "m")],
           view "g2" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>) [("monoid", "m")]]} #> snd\<close>
setup \<open>
  I.def_sub ("g2m", "q1") \<^type_name>\<open>g2m\<close> "'a group" [("g1", "G"), ("g2", "grp.res G H")] [] #> snd #>
  I.def_sub ("g2m", "q2") \<^type_name>\<open>g2m\<close> "'a group" [("g2", "grp.res G H"), ("g1", "G")] [] #> snd\<close>

ML \<open>
  fun at_m c =
    filter (fn {path, ...} => path = [\<^const_name>\<open>g2m.m\<close>])
      (#sources (the (Concept_Type.get_instance \<^theory> c)));
  val [m1] = at_m \<^const_name>\<open>g2m.q1\<close> and [m2] = at_m \<^const_name>\<open>g2m.q2\<close>;
  val _ = \<^assert> (#term m1 aconv \<^term>\<open>group.monoid (G :: 'a group)\<close>);
  val _ = \<^assert> (#term m2 aconv \<^term>\<open>group.monoid (grp.res (G :: 'a group) H)\<close>);
\<close>

text \<open>The term whose hidden field is True is stored also where the other one, with a condition,
  is the parameter itself: ee.lf gives its view v leaf by leaf, so it has no source at v, and
  gw.w of the two instances is ee.v (ee.lf G H) in both orders of the clauses.  That it is G
  under concept G is then not proved (plan of the type layer, section 13).\<close>

setup \<open>
  I.def_sub ("ee", "lf") \<^type_name>\<open>ee\<close> "'a ordered_group"
    [("v.ord", "ordered_group.ord G"),
     ("v.mult", "monoid.mult (group.monoid (ordered_group.group G))"),
     ("v.one", "monoid.one (group.monoid (ordered_group.group G))"),
     ("v.inv", "group.inv (ordered_group.group G)"), ("v.norm", "ordered_group.norm G")] [] #> snd #>
  I.def_sub ("gw", "p4") \<^type_name>\<open>gw\<close> "'a ordered_group" [("c.v", "G"), ("c", "ee.lf G H")] [] #> snd #>
  I.def_sub ("gw", "p5") \<^type_name>\<open>gw\<close> "'a ordered_group" [("c", "ee.lf G H"), ("c.v", "G")] [] #> snd\<close>

ML \<open>
  val ctxt = \<^context>;
  val results =
    ["gw.p4", "gw.p5"] |> maps (fn c =>
      [("L " ^ c, simp_proves ctxt ("concept G \<Longrightarrow> gw.w (" ^ c ^ " G H) = G")),
       ("D " ^ c, simp_proves ctxt ("gw.w (" ^ c ^ " G H) = ee.v (ee.lf G H)")),
       ("A " ^ c,
         simp_proves ctxt ("ordered_group.ord (gw.w (" ^ c ^ " G H)) = ordered_group.ord G"))]);
  val _ =
    if map #2 results = [false, true, true, false, true, true] then ()
    else error (commas (map (fn (name, holds) => name ^ ": " ^ Value.print_bool holds) results));
  (*both names of the part reach the term stored at gw.w, under concept G too*)
  val _ =
    ["gw.p4", "gw.p5"] |> List.app (fn c =>
      let val prop = "ee.v (gw.c (" ^ c ^ " G H)) = gw.w (" ^ c ^ " G H)" in
        \<^assert> (simp_proves ctxt prop andalso simp_proves ctxt ("concept G \<Longrightarrow> " ^ prop))
      end);
\<close>


text \<open>The equations that the definition of a concept gives (concept_equations), for the
  completion of the intro table: the node equations of its own views as stored, a view's
  written ones first, then the equations of the leaves that a header maps or gives, unless the
  read of the leaf passes a node with a node equation.  None has a premise or a hypothesis,
  and every variable is schematic.  The view of pw gives one leaf by a value that begins with
  a pattern, which has no equation, and another by a plain value\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>pw\<close>, args = [a], parent = NONE,
    items =
     [field "base" \<^typ>\<open>'a\<close>,
      view "m" ([\<^typ>\<open>'a \<times> 'a\<close>], \<^type_name>\<open>monoid\<close>)
        [("mult", "\<lambda>(a, b) (c, d). (a, d)"), ("one", "(base, base)")]]} #> snd\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  (*the equations of the concept are props, read together, in this order, up to the names of
    the schematic variables; each closed and unconditional*)
  fun equations_are name props =
    let
      val eqs = Concept_Type.concept_equations thy name;
      fun closed th =
        Thm.nprems_of th = 0 andalso null (Thm.hyps_of th) andalso
        null (Term.add_frees (Thm.prop_of th) []) andalso
        null (Term.add_tfrees (Thm.prop_of th) []);
    in
      forall closed eqs andalso
      eq_list (Pattern.equiv thy)
        (map Thm.prop_of eqs, map Logic.varify_global (Syntax.read_props ctxt props))
    end;
  (*no view of its own: a concept without views, a refinement, and og3, whose major parent
    ordered_group gives one*)
  val _ = \<^assert> (equations_are \<^type_name>\<open>monoid\<close> []);
  val _ = \<^assert> (equations_are \<^type_abbrev>\<open>comm_group\<close> []);
  val _ = \<^assert> (equations_are \<^type_name>\<open>og3\<close> []);
  (*a mapped leaf; the order le of the view, which the header neither maps nor gives, has none*)
  val _ =
    \<^assert> (equations_are \<^type_name>\<open>ordered_group\<close>
      ["order.carrier (ordered_group.ord (S :: 'a ordered_group)) = " ^
       "monoid.carrier (group.monoid (ordered_group.group S))"]);
  (*a leaf given by a plain value; the value that begins with a pattern and the carrier, which
    is neither mapped nor given, have none*)
  val _ =
    \<^assert> (equations_are \<^type_name>\<open>pw\<close>
      ["monoid.one (pw.m (S :: 'a pw)) = (pw.base S, pw.base S)"]);
  (*the node equation of ee.v; of the leaves of its parent, le is read through that node and
    left out, while the carrier is read by its selector, which passes no node*)
  val _ =
    \<^assert> (equations_are \<^type_name>\<open>ee\<close>
      ["ordered_group.ord (ee.v (S :: 'a ee)) = ee.od S",
       "monoid.carrier (group.monoid (ordered_group.group (ee.v (S :: 'a ee)))) = " ^
       "order.carrier (ee.od S)"]);
  (*node equations through the view of a major parent, below a concept with a major parent;
    the group leaves below them are left out*)
  val _ =
    \<^assert> (equations_are \<^type_name>\<open>group_hom\<close>
      ["group.monoid (group_hom.GA (S :: ('a, 'b) group_hom)) = " ^
       "monoid_hom.MA (group_hom.monoid_hom S)",
       "group.monoid (group_hom.GB (S :: ('a, 'b) group_hom)) = " ^
       "monoid_hom.MB (group_hom.monoid_hom S)"]);
  (*a view of a view given as a whole*)
  val _ =
    \<^assert> (equations_are \<^type_name>\<open>two\<close>
      ["pointed.g (two.q (S :: 'a two)) = pointed.g (two.p S)"]);
  (*the written node equation and the one made of it; the leaves of the order od, read
    through the node made, are left out*)
  val _ =
    \<^assert> (equations_are \<^type_name>\<open>gw\<close>
      ["ee.v (gw.c (S :: 'a gw)) = gw.w S",
       "ee.od (gw.c (S :: 'a gw)) = ordered_group.ord (gw.w S)"]);
  (*the written ones, then those made of them, in the order of the written ones*)
  val _ =
    \<^assert> (equations_are \<^type_name>\<open>gp\<close>
      ["group_hom.GA (gp.h (S :: ('a, 'b) gp)) = gp.G S",
       "group_hom.GB (gp.h (S :: ('a, 'b) gp)) = gp.H S",
       "monoid_hom.MA (group_hom.monoid_hom (gp.h (S :: ('a, 'b) gp))) = group.monoid (gp.G S)",
       "monoid_hom.MB (group_hom.monoid_hom (gp.h (S :: ('a, 'b) gp))) = group.monoid (gp.H S)"]);
  (*made through every level of a tower below the written one*)
  val _ =
    \<^assert> (equations_are \<^type_name>\<open>goh\<close>
      ["og_hom.OA (goh.k (S :: ('a, 'b) goh)) = goh.OG S",
       "group_hom.GA (og_hom.group_hom (goh.k (S :: ('a, 'b) goh))) = " ^
       "ordered_group.group (goh.OG S)",
       "monoid_hom.MA (group_hom.monoid_hom (og_hom.group_hom (goh.k (S :: ('a, 'b) goh)))) = " ^
       "group.monoid (ordered_group.group (goh.OG S))"]);
  (*a node two views deep, and the one made of it by the node equations of the views on its
    path; the leaves of the parent, all read through qg.u, are left out*)
  val _ =
    \<^assert> (equations_are \<^type_name>\<open>dq\<close>
      ["gw.c (qg.g (dq.q (S :: 'a dq))) = dq.E S",
       "qg.u (dq.q (S :: 'a dq)) = ee.v (dq.E S)"]);
\<close>

text \<open>The equations of an instance with its sources (instance_equations), for the completion
  of the intro table: for each source, in the order stored, the equation that the selector
  simproc makes at the views of its path on the instance; for a source of the type of the
  instance, at the view of the major parent of that type, where it has one; none where the
  simproc takes a node equation there.  Each premise is concept _, and the parameters are
  schematic\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  (*th is at a view, and the equation that the selector simprocs give at its left side, its
    variables fixed as in a goal, is th so fixed*)
  fun made_by_simproc th =
    let
      val ((_, [th']), ctxt') = Variable.import true [th] ctxt;
      val prop = Thm.prop_of th';
      val lhs = #1 (HOLogic.dest_eq (HOLogic.dest_Trueprop (Logic.strip_imp_concl prop)));
    in
      is_some (Concept_Type.dest_view thy lhs) andalso
      (case Concept_Type.selector_equation ctxt' lhs of
        SOME eq => Thm.prop_of eq aconv prop
      | NONE => false)
    end;
  fun concept_premise (Const (\<^const_name>\<open>Trueprop\<close>, _) $ (Const (c, _) $ _)) =
        c = \<^const_name>\<open>concept\<close>
    | concept_premise _ = false;
  (*the equations of the instance are props, read together, in this order, up to the names of
    the schematic variables; none has a hypothesis or a free variable, each premise is
    concept _, and each is made by the selector simprocs*)
  fun instance_equations_are name props =
    let
      val eqs = Concept_Type.instance_equations thy name;
      fun closed th =
        null (Thm.hyps_of th) andalso
        null (Term.add_frees (Thm.prop_of th) []) andalso
        null (Term.add_tfrees (Thm.prop_of th) []) andalso
        forall concept_premise (Thm.prems_of th);
    in
      forall closed eqs andalso forall made_by_simproc eqs andalso
      eq_list (Pattern.equiv thy)
        (map Thm.prop_of eqs, map Logic.varify_global (Syntax.read_props ctxt props))
    end;
  (*a source that a clause gives, through the view of a major parent: both sides have the
    hidden field True, so there is no premise*)
  val _ =
    \<^assert> (instance_equations_are \<^const_name>\<open>int.og3\<close>
      ["ordered_group.ord (og3.ordered_group int.og3) = int.order"]);
  (*the source that a clause gives at v, under concept G; after it, the one that the node
    equation of ee makes of it at od, without premise*)
  val _ =
    \<^assert> (instance_equations_are \<^const_name>\<open>ee.of\<close>
      ["concept (G :: 'a ordered_group) \<Longrightarrow> ee.v (ee.of G (H :: 'a set)) = G",
       "ee.od (ee.of (G :: 'a ordered_group) (H :: 'a set)) = ordered_group.ord G"]);
  (*two sources made by node equations, each after the one that it is made of*)
  val _ =
    \<^assert> (instance_equations_are \<^const_name>\<open>he.of\<close>
      ["concept (K :: ('a, 'b) hw) \<Longrightarrow> he.v (he.of K) = K",
       "he.d (he.of (K :: ('a, 'b) hw)) = hw.h K",
       "he.mh (he.of (K :: ('a, 'b) hw)) = group_hom.monoid_hom (hw.h K)"]);
  (*a source of the type of the instance: the equation at the view of the major parent of that
    type, under the premise of the source.  The equation of the instance itself with its
    source, which simp does not use, is not among them*)
  val _ =
    \<^assert> (instance_equations_are \<^const_name>\<open>cg.of\<close>
      ["concept (G :: 'a group) \<Longrightarrow> " ^
       "group.monoid (cg.of G (H :: 'a set)) = group.monoid G"]);
  val _ =
    \<^assert> (instance_equations_are \<^const_name>\<open>cg.int\<close>
      ["group.monoid cg.int = group.monoid int.group"]);
  (*ee, the concept owning the type of int.eer, has no major parent: the source of that type
    gives none*)
  val _ =
    \<^assert> (instance_equations_are \<^const_name>\<open>int.eer\<close>
      ["ee.v int.eer = int.og", "ee.od int.eer = ordered_group.ord int.og"]);
  (*instances with a premise: concept of the instance where the hidden field of the left side
    is not True, and concept of the source unless the implication of the instance gives it.
    Below a view with a qualifier the left side has no condition, and the implication is not
    used*)
  val _ =
    \<^assert> (instance_equations_are \<^const_name>\<open>grp.res\<close>
      ["concept (grp.res (G :: 'a group) (H :: 'a set)) \<Longrightarrow> " ^
       "group.monoid (grp.res G H) = group.monoid G"]);
  val _ =
    \<^assert> (instance_equations_are \<^const_name>\<open>grp.res2\<close>
      ["concept (grp.res2 (G :: 'a group) (H :: 'a set)) \<Longrightarrow> " ^
       "concept G \<Longrightarrow> group.monoid (grp.res2 G H) = group.monoid G"]);
  val _ =
    \<^assert> (instance_equations_are \<^const_name>\<open>og.r\<close>
      ["concept (G :: 'a order) \<Longrightarrow> ordered_group.ord (og.r G (H :: 'a set)) = G"]);
  (*a source that a clause gives at the upper name of a node is left out: the selector simproc
    takes the node equation there.  The sources of that node by its lower name stay*)
  val _ =
    \<^assert> (instance_equations_are \<^const_name>\<open>gp.of2\<close>
      ["concept (K :: 'a group) \<Longrightarrow> gp.G (gp.of2 K (L :: 'b group)) = K",
       "concept (L :: 'b group) \<Longrightarrow> gp.H (gp.of2 (K :: 'a group) L) = L",
       "concept (K :: 'a group) \<Longrightarrow> " ^
       "group.monoid (gp.G (gp.of2 K (L :: 'b group))) = group.monoid K",
       "concept (L :: 'b group) \<Longrightarrow> " ^
       "group.monoid (gp.H (gp.of2 (K :: 'a group) L)) = group.monoid L"]);
  val _ =
    \<^assert> (instance_equations_are \<^const_name>\<open>gw.k\<close>
      ["concept (G :: 'a ordered_group) \<Longrightarrow> gw.w (gw.k G (H :: 'a set)) = G",
       "ordered_group.ord (gw.w (gw.k (G :: 'a ordered_group) (H :: 'a set))) = " ^
       "ordered_group.ord G"]);
  val _ =
    \<^assert> (map (map Thm.nprems_of o Concept_Type.instance_equations thy)
        [\<^const_name>\<open>grp.res\<close>, \<^const_name>\<open>grp.res2\<close>, \<^const_name>\<open>og.r\<close>] =
      [[1], [2], [1]]);
  (*what the sources store: the equation without premise where the term and the views of the
    path applied to the instance both have the hidden field True: int.og3, cg.int, int.eer's
    three (the first of its own type), ee.of's made source, and eeo.p's at od, an instance with
    conditions below a view with a qualifier; else the equation under the premises that
    at_source_fixed gives on c xs: concept of the term below the views of major parents where
    that is a parameter (ee.of and eeo.p at v, og.r at ord), concept of the instance where the
    path stays on the major chain of an instance with conditions (eeo.p at ee, grp.res, whose
    implication gives that of its source)*)
  fun stored_premises name =
    map (Thm.nprems_of o #equation) (#sources (the (Concept_Type.get_instance thy name)));
  val stored =
    map stored_premises
      [\<^const_name>\<open>int.og3\<close>, \<^const_name>\<open>cg.int\<close>, \<^const_name>\<open>int.eer\<close>,
       \<^const_name>\<open>ee.of\<close>, \<^const_name>\<open>og.r\<close>, \<^const_name>\<open>grp.res\<close>,
       \<^const_name>\<open>eeo.p\<close>];
  val _ =
    if stored = [[0], [0], [0, 0, 0], [1, 0], [1], [1], [1, 1, 0]] then ()
    else error ("The premises of the stored sources: " ^ \<^make_string> stored);
  (*none for an instance without sources, and for a name that is no instance constant: a view,
    a constant that is no structure, a declaration without define, which makes no constant*)
  fun no_equations thy' name = null (Concept_Type.instance_equations thy' name);
  val _ = \<^assert> (no_equations thy \<^const_name>\<open>int.group\<close>);
  val _ = \<^assert> (no_equations thy \<^const_name>\<open>group_hom.GA\<close>);
  val _ = \<^assert> (no_equations thy \<^const_name>\<open>plus\<close>);
  val (_, thy') =
    Concept_Type.define_instance (Proof_Context.init_global thy)
      {family = SOME "z", name = I.qb "z" "group2", define = false,
       concept = ([I.intT], \<^type_name>\<open>group\<close>), params = [],
       where_ =
        map (pair true o apfst I.path) [("inv", "uminus"), ("one", "0")],
       premises = [], conditions = NONE} thy
    |> I.no_equalities thy;
  val _ = \<^assert> (no_equations thy' (Sign.full_name thy' (I.qb "z" "group2")));
\<close>

text \<open>A header that gives a node as an instance applied to an abstraction: the definition of the
  instance, instantiated there, is beta-reduced, so that the proof of the node equation reads
  the node on as it reads it through any other instance\<close>

setup \<open>fn thy =>
  let
    val ctxt = Proof_Context.init_global thy |> fold (Variable.declare_typ o TFree) [a, b];
    val FT = Syntax.read_typ ctxt "nat \<Rightarrow> ('a, 'b) monoid_hom";
    val ([f], ctxt) = Proof_Context.add_fixes [(Binding.name "F", SOME FT, NoSyn)] ctxt;
  in
    Concept_Type.define_instance ctxt
      {family = NONE, name = I.qb "mh" "at", define = true,
       concept = ([TFree a, TFree b], \<^type_name>\<open>monoid_hom\<close>), params = [Free (f, FT)],
       where_ =
        map (pair true o apfst I.path)
         [("MA", "monoid_hom.MA (F 0)"), ("MB", "monoid_hom.MB (F 0)"),
          ("map", "monoid_hom.map (F 0)")],
       premises = [], conditions = NONE} thy
    |> I.no_equalities thy |> snd
  end\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>holder\<close>, args = [a, b],
    parent = NONE,
    items =
     [view "v" ([\<^typ>\<open>'a\<close>, \<^typ>\<open>'b\<close>], \<^type_name>\<open>monoid_hom\<close>)
        [("MA", "monoid_hom.MA (mh.at (\<lambda>n. (undefined :: ('a, 'b) monoid_hom)))")]]} #> snd\<close>

lemma
  "monoid_hom.MA (holder.v (S :: ('a, 'b) holder)) =
    monoid_hom.MA (undefined :: ('a, 'b) monoid_hom)"
  by simp


text \<open>Values compared under the conditions of the instance (CONCEPT_DESIGN_C_INSTANCE.md 5).
  Where the instance assumes concept K, G of wg8.idw K is K, so the inverse written through it is
  that of pickg8 K, which G = pickg8 K gives.  The source of G rests on that agreement: its
  equation has the premise concept (wg8.wt ?K) besides concept (pickg8 ?K).  The twin, whose
  inverse is that of pickg8 K up to eta, agrees without conditions and has only the second.
  Without the conditions the equality of the two inverses is left to prove\<close>

consts pickg8 :: "'a group \<Rightarrow> 'a group"

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>wg8\<close>, args = [a], parent = NONE,
    items = [view "G" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>) []]} #> snd\<close>

ML \<open>
  (*an instance wg8.name on K :: 'a group, each clause transparent; where conditional, with the
    premise concept K, which a context assumes as concept_instance assumes a condition*)
  fun wg8_instance conditional name clauses thy =
    let
      val T = \<^typ>\<open>'a group\<close>;
      val (k, ctxt) =
        Proof_Context.init_global thy |> Variable.declare_typ (TFree a)
        |> Proof_Context.add_fixes [(Binding.name "K", SOME T, NoSyn)] |>> the_single;
      val concept_K = HOLogic.mk_Trueprop (Concept_Type.holds \<^const_name>\<open>concept\<close> (Free (k, T)));
      val (_, assumed) =
        ctxt
        |> Config.put Concept_Package.auto_extraction true
        |> Proof_Context.set_stmt true
        |> Proof_Context.add_assms Assumption.assume_export
            [((Binding.empty, []), [(concept_K, [])])]
        ||> Proof_Context.restore_stmt ctxt
        ||> Config.restore Concept_Package.auto_extraction ctxt;
    in
      Concept_Type.define_instance ctxt
        {family = NONE, name = I.qb "wg8" name, define = true,
         concept = ([TFree a], \<^type_name>\<open>wg8\<close>), params = [Free (k, T)],
         where_ = map (pair true o apfst I.path) clauses,
         premises = if conditional then [HOLogic.dest_Trueprop concept_K] else [],
         conditions =
          if conditional then
            SOME {assumed = SOME assumed, given = fn eq => fn cx => [@{thm iffD1} OF [eq, cx]]}
          else NONE} thy
      |> I.no_equalities thy
      |> snd
    end;
  val written = [("G.inv", "group.inv (pickg8 (wg8.G (wg8.idw K)))"), ("G", "pickg8 K")];
\<close>

setup \<open>
  wg8_instance false "idw" [("G", "K")] #>
  wg8_instance true "wt" written #>
  wg8_instance true "wtt" [("G.inv", "\<lambda>x. group.inv (pickg8 K) x"), ("G", "pickg8 K")]\<close>

ML \<open>
  val thy = \<^theory>;
  (*the constants at the heads of the structures of the premises of the equation of the source
    of G*)
  fun premises_at_G c =
    (case
      filter (fn {path, ...} => path = [\<^const_name>\<open>wg8.G\<close>])
        (#sources (the (Concept_Type.get_instance thy c)))
     of
      [{equation, ...}] =>
        map (dest_Const_name o Term.head_of o #2 o Term.dest_comb o HOLogic.dest_Trueprop)
          (Thm.prems_of equation)
    | _ => error "Not one source at G");
  val _ =
    \<^assert> (premises_at_G \<^const_name>\<open>wg8.wt\<close> =
      [\<^const_name>\<open>wg8.wt\<close>, \<^const_name>\<open>pickg8\<close>]);
  val _ = \<^assert> (premises_at_G \<^const_name>\<open>wg8.wtt\<close> = [\<^const_name>\<open>pickg8\<close>]);
  val _ =
    I.expect_equalities (I.equalities_of (wg8_instance false "wn" written) thy)
      ["group.inv (pickg8 (wg8.G (wg8.idw K))) = group.inv (pickg8 K)"];
\<close>

end
