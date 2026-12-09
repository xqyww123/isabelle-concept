(*the names of the concepts on the major chain in the where clauses of a header, and the path
  that the type layer walks (concept A1, 2026-12-10; ai-artifacts/CONCEPT_MAJOR_PARENT_NAME_PLAN.md
  3).  The option no_type_reuse: Composite_Name_Test*)
theory Major_Name_Test
  imports Provided_Nodes_Test
begin

section \<open>where clauses of a header that name a part by a concept on the major chain\<close>

text \<open>the major parent's node of a concept owning its type; a concept two steps up, by its name
  and through its descendant's; the node of a refinement; a concept that only a refinement leads
  to, and the refinement itself; the value written as the structure of a descendant and under
  the view: each gives the same node\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>mn1\<close>, args = [a], parent = NONE,
    items =
     [view "m" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>monoid\<close>) [],
      view "g" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>) [("monoid", "m")],
      view "o1" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>) [("monoid", "m")],
      view "o2" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>) [("group.monoid", "m")],
      view "c" ([\<^typ>\<open>'a\<close>], "Type_Layer_Test.comm_group") [("group", "g")],
      view "r1" ([\<^typ>\<open>'a\<close>], "Type_Layer_Test.ring") [("comm_group", "g")],
      view "r2" ([\<^typ>\<open>'a\<close>], "Type_Layer_Test.ring") [("group", "g")],
      view "o3" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>) [("monoid", "g")],
      view "o4" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>) [("monoid", "group.monoid g")]]}
  #> snd\<close>

lemma "group.monoid (mn1.g S) = mn1.m S" by simp
lemma "group.monoid (ordered_group.group (mn1.o1 S)) = mn1.m S" by simp
lemma "group.monoid (ordered_group.group (mn1.o2 S)) = mn1.m S" by simp
lemma "mn1.c S = mn1.g S" by simp
lemma "ring.comm_group (mn1.r1 S) = mn1.g S" by simp
lemma "ring.comm_group (mn1.r2 S) = mn1.g S" by simp
lemma "group.monoid (ordered_group.group (mn1.o3 S)) = group.monoid (mn1.g S)" by simp
lemma "group.monoid (ordered_group.group (mn1.o4 S)) = group.monoid (mn1.g S)" by simp

text \<open>the structure of the concept being declared, of a descendant of the node, as a whole and
  under the views written out: the same leaves.  A node given by \<S> has no node equation, its
  hidden field not being True\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>mn2\<close>, args = [a],
    parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>),
    items =
     [view "o1" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>) [("group", "\<S>")],
      view "o2" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>) [("monoid", "\<S>")],
      view "o3" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>)
        [("monoid", "group.monoid (mn2.group \<S>)")]]}
  #> snd\<close>

lemma "group.inv (ordered_group.group (mn2.o1 S)) = group.inv (mn2.group S)" by simp
lemma
  "monoid.mult (group.monoid (ordered_group.group (mn2.o2 S))) =
    monoid.mult (group.monoid (mn2.group S))"
  by simp
lemma
  "monoid.mult (group.monoid (ordered_group.group (mn2.o3 S))) =
    monoid.mult (group.monoid (mn2.group S))"
  by simp

ML \<open>
  (*the path code: a field, a concept on the major chain, none*)
  val thy = \<^theory>;
  val og = ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>);
  val walk = Concept_Type.walk_path thy og;
  val _ =
    \<^assert> (walk ["monoid"] =
      SOME {node = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>monoid\<close>), major = [true], steps = 2});
  val _ =
    \<^assert> (walk ["group", "monoid"] =
      SOME {node = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>monoid\<close>), major = [true, true], steps = 2});
  val _ =
    \<^assert> (walk ["ord", "le"] = SOME {node = NONE, major = [false, false], steps = 0});
  val _ =
    \<^assert> (walk ["group", "carrier"] = SOME {node = NONE, major = [true, false], steps = 1});
  val _ = \<^assert> (walk ["foo"] = NONE);
  (*through a refinement: two steps to group, one to comm_group, both to the same node*)
  val ring = ([\<^typ>\<open>'a\<close>], "Type_Layer_Test.ring");
  val _ =
    \<^assert> (Concept_Type.walk_path thy ring ["group"] =
      SOME {node = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>), major = [true], steps = 2});
  val _ =
    \<^assert> (Concept_Type.walk_path thy ring ["comm_group"] =
      SOME {node = SOME ([\<^typ>\<open>'a\<close>], "Type_Layer_Test.comm_group"), major = [true], steps = 1});
  (*others = t reads only the components of t: dg's view group is no component of an ordered
    group, though group is on its major chain; only the three fields of the monoid pair*)
  val dg =
    Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>dg\<close>, args = [a],
      parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>monoid\<close>),
      items = [view "group" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>group\<close>) []]} thy
    |> #2;
  val pairs =
    Concept_Type.others_types dg ([\<^typ>\<open>'a\<close>], Sign.full_name dg \<^binding>\<open>dg\<close>)
      \<^typ>\<open>int ordered_group\<close>;
  val _ = \<^assert> (length pairs = 3);
  (*a concept without a major parent has no such segment; super is no segment*)
  val order = ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>order\<close>);
  val _ = \<^assert> (Concept_Type.walk_path thy order ["monoid"] = NONE);
  val _ = \<^assert> (walk ["super"] = NONE);
\<close>

end
