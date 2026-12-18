(*test of Concept_Type.provided_nodes (concept A1, 2026-12-06): the nodes of a structure that
  another structure provides, for the import of zone E*)
theory Provided_Nodes_Test
  imports Node_Test
begin

text \<open>a concept two steps up the major chain alone, by its name and through its descendant's;
  with the major parent, which takes fewer steps, written second and written first\<close>
setup \<open>
  I.def_sub ("og", "ss") \<^type_name>\<open>ordered_group\<close> "'a monoid"
    [("monoid", "G"), ("inv", "\<lambda>x. x"), ("ord.le", "\<lambda>x y. x = y"),
     ("norm", "\<lambda>x. 0")] [] #> snd #>
  I.def_sub ("og", "ss2") \<^type_name>\<open>ordered_group\<close> "'a monoid"
    [("group.monoid", "G"), ("inv", "\<lambda>x. x"), ("ord.le", "\<lambda>x y. x = y"),
     ("norm", "\<lambda>x. 0")] [] #> snd #>
  I.def_sub ("og", "both") \<^type_name>\<open>ordered_group\<close> "'a group"
    [("monoid", "group.monoid G"), ("group", "G"), ("ord.le", "\<lambda>x y. x = y"),
     ("norm", "\<lambda>x. 0")] [] #> snd #>
  I.def_sub ("og", "both2") \<^type_name>\<open>ordered_group\<close> "'a group"
    [("group", "G"), ("monoid", "group.monoid G"), ("ord.le", "\<lambda>x y. x = y"),
     ("norm", "\<lambda>x. 0")] [] #> snd\<close>

text \<open>two clauses that reach one node with two terms of the same value.  Through a refinement
  and past it: the one with fewer steps is the source, whichever is written first.  By the
  name of a concept and through its descendant's, equal steps: the one written first\<close>
setup \<open>
  I.def_sub ("rng", "c1") "Type_Layer_Test.ring" "'a group"
    [("comm_group", "G"), ("group", "ordered_group.group (og.triv G H)"),
     ("times", "\<lambda>x y. x"), ("unit", "monoid.one (group.monoid G)")] [] #> snd #>
  I.def_sub ("rng", "c2") "Type_Layer_Test.ring" "'a group"
    [("group", "ordered_group.group (og.triv G H)"), ("comm_group", "G"),
     ("times", "\<lambda>x y. x"), ("unit", "monoid.one (group.monoid G)")] [] #> snd #>
  I.def_sub ("og", "tie1") \<^type_name>\<open>ordered_group\<close> "'a group"
    [("monoid", "group.monoid G"),
     ("group.monoid", "group.monoid (ordered_group.group (og.triv G H))"),
     ("inv", "group.inv G"), ("ord.le", "\<lambda>x y. x = y"), ("norm", "\<lambda>x. 0")] [] #> snd #>
  I.def_sub ("og", "tie2") \<^type_name>\<open>ordered_group\<close> "'a group"
    [("group.monoid", "group.monoid (ordered_group.group (og.triv G H))"),
     ("monoid", "group.monoid G"),
     ("inv", "group.inv G"), ("ord.le", "\<lambda>x y. x = y"), ("norm", "\<lambda>x. 0")] [] #> snd\<close>

text \<open>a refinement of group with a view of its own whose header gives all its leaves, and an
  instance of it by the name of its major parent\<close>
setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>rg\<close>, args = [a],
    parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>),
    items =
     [view "cg" ([\<^typ>\<open>'a\<close>], "Type_Layer_Test.comm_group") [("group", "\<S>")]]} #> snd #>
  I.def_global ("int", "rg") ([I.intT], "Provided_Nodes_Test.rg") [("group", "int.group")]
  #> snd\<close>

ML \<open>
local

val thy = \<^theory>;
fun shown {views, concept} = "[" ^ commas views ^ "] " ^ concept;
fun check_in thy' label name expected =
  let val found = map shown (Concept_Type.provided_nodes thy' name) in
    if found = map shown expected then ()
    else
      error ("provided_nodes, " ^ label ^ ": " ^ commas_quote found ^
        "\nexpected: " ^ commas_quote (map shown expected))
  end;
val check = check_in thy;

in

(*a view with a qualifier whose header gives a node as a whole: the node of its equation*)
val _ =
  check "a view with a node equation" \<^const_name>\<open>group_hom.GA\<close>
    [{views = [\<^const_name>\<open>group.monoid\<close>], concept = \<^type_name>\<open>monoid\<close>}];
val _ = check "a view without one" \<^const_name>\<open>monoid_hom.MA\<close> [];
(*the node by the name that the selector Simpset gives it: the clause of el.v says h.order,
  which pl gives as its view ord*)
val _ =
  check "the name that the selector Simpset gives the node" \<^const_name>\<open>el.v\<close>
    [{views = [\<^const_name>\<open>pl.ord\<close>], concept = \<^type_name>\<open>order\<close>}];
val _ =
  check "a view with two nodes" \<^const_name>\<open>eo3.v\<close>
    [{views = [\<^const_name>\<open>pair_order.o1\<close>], concept = \<^type_name>\<open>order\<close>},
     {views = [\<^const_name>\<open>pair_order.o2\<close>], concept = \<^type_name>\<open>order\<close>}];
val _ =
  check "a view whose clause gives its major parent's part" \<^const_name>\<open>he.d\<close>
    [{views = [\<^const_name>\<open>group_hom.monoid_hom\<close>], concept = \<^type_name>\<open>monoid_hom\<close>}];
val _ = check "the view of a major parent" \<^const_name>\<open>group.monoid\<close> [];

(*an instance: the node that its clause on the major parent gives*)
val _ =
  check "the major parent of an instance" \<^const_name>\<open>og.triv\<close>
    [{views = [\<^const_name>\<open>ordered_group.group\<close>], concept = \<^type_name>\<open>group\<close>}];
val _ =
  check "the major parent given a term of a descendant" \<^const_name>\<open>grp.copy\<close>
    [{views = [\<^const_name>\<open>group.monoid\<close>], concept = \<^type_name>\<open>monoid\<close>}];
(*a concept two steps up alone, by its name or through its descendant's: the node two major
  steps down*)
val two_steps =
  [{views = [\<^const_name>\<open>ordered_group.group\<close>, \<^const_name>\<open>group.monoid\<close>],
    concept = \<^type_name>\<open>monoid\<close>}];
val _ = check "two steps alone" \<^const_name>\<open>og.ss\<close> two_steps;
val _ = check "two steps alone, through the major parent" \<^const_name>\<open>og.ss2\<close> two_steps;
(*two steps with the major parent: only the chosen clause, that of the major parent, which takes
  fewer steps, in either order*)
val one_step =
  [{views = [\<^const_name>\<open>ordered_group.group\<close>], concept = \<^type_name>\<open>group\<close>}];
val _ = check "two steps with one, the one written second" \<^const_name>\<open>og.both\<close> one_step;
val _ = check "two steps with one, the one written first" \<^const_name>\<open>og.both2\<close> one_step;
(*one node for both clauses of a pair, so the term of the source tells which was chosen*)
fun chosen label name expected =
  let
    val terms =
      #sources (the (Concept_Type.get_instance thy name))
      |> map_filter (fn {term, origin, ...} =>
          (case origin of Concept_Type.From_Major_Clause _ => SOME term | _ => NONE));
    val t = Syntax.read_term (Proof_Context.init_global thy) expected;
  in
    (case terms of
      [u] => if u aconv t then () else error ("the source, " ^ label ^ ": " ^ name)
    | _ => error ("the source, " ^ label ^ ": " ^ name ^ ", " ^ string_of_int (length terms)))
  end;
(*through a refinement and past it: the one with fewer steps*)
val _ = chosen "through a refinement" \<^const_name>\<open>rng.c1\<close> "G :: 'a group";
val _ = chosen "through a refinement" \<^const_name>\<open>rng.c2\<close> "G :: 'a group";
(*equal steps: the one written first*)
val _ = chosen "equal steps" \<^const_name>\<open>og.tie1\<close> "group.monoid (G :: 'a group)";
val _ =
  chosen "equal steps" \<^const_name>\<open>og.tie2\<close>
    "group.monoid (ordered_group.group (og.triv (G :: 'a group) (H :: 'a set)))";
(*a member of a family that continues no other member: the command keeps its monoid = t*)
val (_, thy_y) =
  F.member ("y", "group") ([I.intT], \<^type_name>\<open>group\<close>)
    [("monoid", "int2.monoid"), ("inv", "uminus")] thy;
val _ =
  check_in thy_y "the major parent of a member of a family" (Sign.full_name thy_y (I.qb "y" "group"))
    [{views = [\<^const_name>\<open>group.monoid\<close>], concept = \<^type_name>\<open>monoid\<close>}];
(*a refinement: its major parent is the whole instance; the clause on a view with a qualifier,
  and the source that its node equation makes, are not listed*)
val _ =
  check "the major parent of an instance of a refinement" \<^const_name>\<open>int.eer\<close>
    [{views = [], concept = \<^type_name>\<open>ee\<close>}];
(*a refinement with a view of its own: only its major parent, not that view*)
val _ =
  check "the major parent of a refinement with a view of its own" \<^const_name>\<open>int.rg\<close>
    [{views = [], concept = \<^type_name>\<open>group\<close>}];
(*an instance without a clause on the major chain alone, and a name that is neither*)
val _ = check "an instance without a clause on the major chain" \<^const_name>\<open>int.og\<close> [];
val _ = check "a constant that is no structure" \<^const_name>\<open>plus\<close> [];

(*nodes that a source gives without a clause on the major chain alone: none is listed.  Members of a family
  that continue a member, with or without a constant of their own; others = t recognised as a
  node; the whole instance by a named clause; a view given as a whole by an instance*)
val const = Sign.intern_const thy;
(*an instance with sources, of which none is listed*)
fun none_of label name has_sources =
  let
    val sources =
      (case Concept_Type.get_instance thy name of SOME {sources, ...} => sources | NONE => []);
  in
    if not (null sources) = has_sources then check label name []
    else error ("sources, " ^ label ^ ": " ^ string_of_int (length sources))
  end;
val _ = none_of "a member that continues a member" (const "z.group") true;
val _ = none_of "a member below a view of a member" (const "z.og") true;
val _ = none_of "a member of a refinement" (const "z.comm_group") true;
val _ = none_of "others = t recognised as a node" \<^const_name>\<open>int.og2\<close> true;
val _ = none_of "others = t recognised as the whole" \<^const_name>\<open>cg.int\<close> true;
val _ = none_of "the whole instance by a named clause" (const "m.of") true;
val _ = none_of "a view given as a whole by an instance" \<^const_name>\<open>int.ee\<close> true;

end
\<close>

text \<open>A node equation is in force before the import at a view, which the command concept runs
  once the declaration is done (13 of the type layer plan): a rule of nqc on its major parent's
  part as a whole, copied at the view v of nqd, whose header gives that part as the instance znq,
  has znq in place of that part\<close>

concept 'a nqm = nqone :: 'a
concept 'a nqc = "'a nqm" + nqflag :: bool
definition tag_nq :: "'a nqm \<Rightarrow> bool" where "tag_nq x = True"
lemma (in nqc) nq_rule [simp]: "tag_nq (nqc.nqm \<S>)"
  by (simp add: tag_nq_def)
concept_instance znq: nqm where nqone = "1 :: int" (transparent) by -
concept 'a nqd = nqzero :: 'a + v: "int nqc" where nqm = znq

ML_val \<open>
  val thy = \<^theory>;
  val const = Sign.intern_const thy;
  fun has c = Term.exists_Const (fn (c', _) => c' = c);
  val part = const "nqc.nqm";
  val _ = \<^assert> (Sign.declared_const thy part andalso has part (Thm.prop_of @{thm nqc.nq_rule}));
  val made =
    Concept_Import.notes_of thy (const "nqd") |> filter (is_some o #origin)
    |> map (Thm.prop_of o #rule) |> filter (has \<^const_name>\<open>tag_nq\<close>);
  val _ = \<^assert> (not (null made));
  val _ = \<^assert> (forall (has (const "znq")) made andalso not (exists (has part) made));
\<close>

end
