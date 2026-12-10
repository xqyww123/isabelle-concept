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
     [view "GA" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>) [("monoid", "MA")],
      view "GB" ([\<^typ>\<open>'b\<close>], \<^type_name>\<open>group\<close>) [("monoid", "MB")]]} #> snd\<close>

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
  val _ = \<^assert> (Concept_Type.has_node_equation \<^theory> \<^const_name>\<open>group_hom.GA\<close>);
  val _ = \<^assert> (not (Concept_Type.has_node_equation \<^theory> \<^const_name>\<open>monoid_hom.MA\<close>));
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
        Concept_Type.Clauses
          (map (apfst I.path) [("GA", "G"), ("GB", "H"), ("map", "\<lambda>x. undefined")]),
       premises = []} thy |> snd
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
        Concept_Type.Clauses
          (map (apfst I.path)
            [("GA", "G"), ("GB", "H"), ("map", "\<lambda>x. undefined"),
             ("MA.mult", "\<lambda>x y. monoid.mult (group.monoid G) x y")]),
       premises = []} thy |> snd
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
     [view "OA" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>) [("group", "GA")],
      view "OB" ([\<^typ>\<open>'b\<close>], \<^type_name>\<open>ordered_group\<close>) [("group", "GB")]]} #> snd\<close>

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
        Concept_Type.Clauses
          (map (apfst I.path)
            [("OA", "G"), ("OB", "H"), ("map", "\<lambda>x. undefined"),
             ("MA.mult", "\<lambda>x y. monoid.mult (group.monoid (ordered_group.group G)) x y")]),
       premises = []} thy |> snd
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
     [view "QA" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>og3\<close>) [("ordered_group", "OA")],
      view "QB" ([\<^typ>\<open>'b\<close>], \<^type_name>\<open>og3\<close>) [("ordered_group", "OB")]]} #> snd\<close>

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
        Concept_Type.Clauses
          (map (apfst I.path)
            [("QA", "G"), ("QB", "H"), ("map", "\<lambda>x. undefined"),
             ("MA.mult",
              "\<lambda>x y. monoid.mult (group.monoid (ordered_group.group (og3.ordered_group G))) x y")]),
       premises = []} thy |> snd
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
       where_ = Concept_Type.Clauses [(I.path "v", "K")], premises = []} thy |> snd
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
  the first of the two.  The view cannot be given by a term whose two nodes differ\<close>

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
  val refused =
    I.error_of (I.def_sub ("eo3", "of") \<^type_name>\<open>eo3\<close> "'a pair_order" [("v", "G")] []) thy;
  val _ =
    I.check refused
      ("The same component \"od.carrier\" of \"eo3.of\" is given different values\n" ^
       "  v.o1.carrier = order.carrier (pair_order.o1 G)\n" ^
       "  v.o2.carrier = order.carrier (pair_order.o2 G)\n" ^
       "The specifications must be identical in term\n" ^
       "The same component \"od.le\" of \"eo3.of\" is given different values\n" ^
       "  v.o1.le = order.le (pair_order.o1 G)\n" ^
       "  v.o2.le = order.le (pair_order.o2 G)\n" ^
       "The specifications must be identical in term");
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
        Concept_Type.Clauses
          (map (apfst I.path)
            [("v.h.GA", "G"), ("v.h.GB", "H"), ("v.h.map", "\<lambda>x. undefined")]),
       premises = []} thy |> snd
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


text \<open>A source that is moved is pulled from all the same: gw gives the ordered group of its ee
  as its own, so the source of int.gw at that view is moved to gw.w; the order od of the ee is
  below the part that the move takes away, and gets its source by the node equation of ee.
  A header's node equation whose node ends at a view with a node equation of its own leaves
  the other name of that node without an equation on a variable: a gap that is known and not
  closed (plan of the type layer, section 13).\<close>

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

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (map #path (#sources (the (Concept_Type.get_instance thy \<^const_name>\<open>int.gw\<close>))) =
      [[\<^const_name>\<open>gw.c\<close>, \<^const_name>\<open>ee.v\<close>], [\<^const_name>\<open>gw.w\<close>],
       [\<^const_name>\<open>gw.c\<close>, \<^const_name>\<open>ee.od\<close>]]);
  (*the known gap*)
  val _ =
    \<^assert> (not (simp_proves \<^context> "ordered_group.ord (ee.v (gw.c S)) = ee.od (gw.c S)"));
\<close>

text \<open>What is stored does not depend on the order of the clauses: a made source below a source
  is not stored, whichever of the two the clauses give first.  Below the source of d, GA of d
  is reached only through that source, under its condition.\<close>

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
         where_ = Concept_Type.Clauses (map (apfst I.path) clauses), premises = []} thy |> snd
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
  and GA = \<^const_name>\<open>group_hom.GA\<close> and mh = \<^const_name>\<open>he.mh\<close>;
  val _ = \<^assert> (paths \<^const_name>\<open>he.o1\<close> = [[v, h, GA], [v, h], [d], [mh]]);
  val _ = \<^assert> (paths \<^const_name>\<open>he.o2\<close> = [[v, h], [v, h, GA], [d], [mh]]);
  val _ = \<^assert> (not (simp_proves ctxt "group_hom.GA (he.d (he.o1 Hm)) = group_hom.GA Hm"));
  val _ = \<^assert> (not (simp_proves ctxt "group_hom.GA (he.d (he.o2 Hm)) = group_hom.GA Hm"));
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
  equation has no condition.  A source that a clause gives keeps its path.\<close>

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
\<close>

end
