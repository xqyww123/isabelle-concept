(*test of Concept_Type.provided_nodes (concept A1, 2026-12-06): the nodes of a structure that
  another structure provides, for the import of zone E*)
theory Provided_Nodes_Test
  imports Node_Test
begin

text \<open>super.super alone; super.super with super, the shorter written second\<close>
setup \<open>
  I.def_sub ("og", "ss") \<^type_name>\<open>ordered_group\<close> "'a monoid"
    [("super.super", "G"), ("inv", "\<lambda>x. x"), ("ord.le", "\<lambda>x y. x = y"),
     ("norm", "\<lambda>x. 0")] [] #> snd #>
  I.def_sub ("og", "both") \<^type_name>\<open>ordered_group\<close> "'a group"
    [("super.super", "group.monoid G"), ("super", "G"), ("ord.le", "\<lambda>x y. x = y"),
     ("norm", "\<lambda>x. 0")] [] #> snd\<close>

text \<open>a refinement of group with a view of its own whose header gives all its leaves, and an
  instance of it by super\<close>
setup \<open>
  Concept_Type.declare {name = \<^binding>\<open>rg\<close>, args = [a],
    parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>),
    items =
     [view "cg" ([\<^typ>\<open>'a\<close>], "Type_Layer_Test.comm_group") [("super", "\<S>")]]} #> snd #>
  I.def_global ("int", "rg") ([I.intT], "Provided_Nodes_Test.rg") [("super", "int.group")]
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
  check "a view whose clause on super gives its major parent's part" \<^const_name>\<open>he.d\<close>
    [{views = [\<^const_name>\<open>group_hom.monoid_hom\<close>], concept = \<^type_name>\<open>monoid_hom\<close>}];
val _ = check "the view of a major parent" \<^const_name>\<open>group.monoid\<close> [];

(*an instance: the node that its clause on super gives*)
val _ =
  check "super of an instance" \<^const_name>\<open>og.triv\<close>
    [{views = [\<^const_name>\<open>ordered_group.group\<close>], concept = \<^type_name>\<open>group\<close>}];
val _ =
  check "super given a term of a descendant" \<^const_name>\<open>grp.copy\<close>
    [{views = [\<^const_name>\<open>group.monoid\<close>], concept = \<^type_name>\<open>monoid\<close>}];
(*super.super alone: the node two major steps down*)
val _ =
  check "super.super alone" \<^const_name>\<open>og.ss\<close>
    [{views = [\<^const_name>\<open>ordered_group.group\<close>, \<^const_name>\<open>group.monoid\<close>],
      concept = \<^type_name>\<open>monoid\<close>}];
(*super.super with super: only the chosen clause, super, the shorter*)
val _ =
  check "super.super with super" \<^const_name>\<open>og.both\<close>
    [{views = [\<^const_name>\<open>ordered_group.group\<close>], concept = \<^type_name>\<open>group\<close>}];
(*a member of a family that continues no other member: the command keeps its super = t*)
val (_, thy_y) =
  F.member ("y", "group") ([I.intT], \<^type_name>\<open>group\<close>)
    [("super", "int2.monoid"), ("inv", "uminus")] thy;
val _ =
  check_in thy_y "super of a member of a family" (Sign.full_name thy_y (I.qb "y" "group"))
    [{views = [\<^const_name>\<open>group.monoid\<close>], concept = \<^type_name>\<open>monoid\<close>}];
(*a refinement: super is the whole instance; the clause on a view with a qualifier, and the
  source that its node equation makes, are not listed*)
val _ =
  check "super of an instance of a refinement" \<^const_name>\<open>int.eer\<close>
    [{views = [], concept = \<^type_name>\<open>ee\<close>}];
(*a refinement with a view of its own: only super, not that view*)
val _ =
  check "super of a refinement with a view of its own" \<^const_name>\<open>int.rg\<close>
    [{views = [], concept = \<^type_name>\<open>group\<close>}];
(*an instance without a clause on super, and a name that is neither*)
val _ = check "an instance without super" \<^const_name>\<open>int.og\<close> [];
val _ = check "a constant that is no structure" \<^const_name>\<open>plus\<close> [];

(*nodes that a source gives without a clause on super: none is listed.  Members of a family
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

end
