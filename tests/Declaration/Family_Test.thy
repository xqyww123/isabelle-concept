theory Family_Test
  imports Instance_Test
begin

ML \<open>
structure F =
struct
  val member = I.def true;
  val member_params = I.def_params true;
  fun equation ctxt s =
    Concept_Type.source_equation ctxt (Syntax.read_term ctxt s) |> Option.map Thm.prop_of;
  fun expect ctxt s prop = \<^assert> (equation ctxt s = SOME (Syntax.read_prop ctxt prop));
end
\<close>

subsection \<open>Members without parameters\<close>

text \<open>a member takes the nearest node of its major chain that the family provides from the
  member providing it\<close>

setup \<open>fn thy =>
  let
    val (_, thy) = F.member ("z", "monoid") ([I.intT], \<^type_name>\<open>monoid\<close>)
      [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0")] thy;
    val (_, thy) = F.member ("z", "group") ([I.intT], \<^type_name>\<open>group\<close>)
      [("inv", "uminus")] thy;
    val (_, thy) = F.member ("z", "og") ([I.intT], \<^type_name>\<open>ordered_group\<close>)
      [("ord", "int.order"), ("norm", "\<lambda>x. nat \<bar>x\<bar>")] thy;
    (*a member of a refinement: it has the type of the member that it continues*)
    val (_, thy) = F.member ("z", "comm_group") ([I.intT], "Type_Layer_Test.comm_group") [] thy;
  in thy end\<close>

lemma "monoid.mult (group.monoid z.group) = (+)" by simp
lemma "group.inv z.group = uminus" by simp
lemma "group.monoid z.group = z.monoid" by simp
lemma "ordered_group.group z.og = z.group" by simp
lemma "group.monoid (ordered_group.group z.og) = z.monoid" by simp
lemma "monoid.one (group.monoid (ordered_group.group z.og)) = 0" by simp
lemma "group.inv z.comm_group = uminus" by simp

text \<open>a member of a refinement has the member that it continues as a source of its own type:
  the view of its major parent is that view of the source\<close>
lemma "group.monoid z.comm_group = z.monoid" by simp
value "monoid.mult (group.monoid (ordered_group.group z.og)) 2 3"

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  fun sources c = #sources (the (Concept_Type.get_instance thy c));
  (*the first member has no source; the others one, at the views to the node*)
  val _ = \<^assert> (null (sources \<^const_name>\<open>z.monoid\<close>));
  val [{path, term, forward, ...}] = sources \<^const_name>\<open>z.group\<close>;
  val _ = \<^assert> (path = [\<^const_name>\<open>group.monoid\<close>]);
  val _ = \<^assert> (term aconv \<^term>\<open>z.monoid\<close> andalso is_none forward);
  (*the nearest node: that of group for og; the view given as a whole is a source too*)
  val [{path = path1, term = term1, ...}, {path = path2, term = term2, ...}] =
    sources \<^const_name>\<open>z.og\<close>;
  val _ = \<^assert> (path1 = [\<^const_name>\<open>ordered_group.group\<close>] andalso term1 aconv \<^term>\<open>z.group\<close>);
  val _ = \<^assert> (path2 = [\<^const_name>\<open>ordered_group.ord\<close>] andalso term2 aconv \<^term>\<open>int.order\<close>);
  (*the source of the type of the member: an equation that simp does not use*)
  val [{path = [], term = term3, ...}] = sources \<^const_name>\<open>z.comm_group\<close>;
  val _ = \<^assert> (term3 aconv \<^term>\<open>z.group\<close>);
  val _ = F.expect ctxt "z.comm_group" "z.comm_group = z.group";
  val _ = \<^assert> (Thm.is_reflexive (Simplifier.rewrite ctxt \<^cterm>\<open>z.comm_group\<close>));

  (*what the instance command asks: the node of a concept, and the first node of its major
    chain that the family provides, each with its member*)
  val comm_group = "Type_Layer_Test.comm_group";
  val _ =
    \<^assert> (Concept_Type.own_layer thy {family = "z", concept = \<^type_name>\<open>group\<close>} =
      (\<^type_name>\<open>group\<close>,
        SOME {layer = \<^type_name>\<open>group\<close>, member = \<^const_name>\<open>z.group\<close>, exact = true}));
  val _ =
    \<^assert> (Concept_Type.own_layer thy {family = "z", concept = comm_group} =
      (\<^type_name>\<open>group\<close>,
        SOME {layer = \<^type_name>\<open>group\<close>, member = \<^const_name>\<open>z.group\<close>, exact = true}));
  val _ =
    \<^assert> (Concept_Type.own_layer thy {family = "z", concept = \<^type_name>\<open>ring\<close>} =
      (\<^type_name>\<open>ring\<close>, NONE));
  val _ =
    \<^assert> (Concept_Type.covered_layer thy {family = "z", concept = \<^type_name>\<open>ring\<close>} =
      SOME {layer = \<^type_name>\<open>group\<close>, member = \<^const_name>\<open>z.group\<close>, exact = true});
  val _ =
    \<^assert> (Concept_Type.covered_layer thy {family = "nothing", concept = \<^type_name>\<open>ring\<close>} = NONE);
\<close>

text \<open>without define no constant is made: the values are checked against the member\<close>

ML \<open>
  val thy = \<^theory>;
  fun again wh =
    Concept_Type.define_instance (Proof_Context.init_global thy)
      {family = SOME "z", name = I.qb "z" "group2", define = false,
       concept = ([I.intT], \<^type_name>\<open>group\<close>), params = [],
       where_ = Concept_Type.Clauses (map (pair true o apfst I.path) wh), premises = []};
  val ({instance = {name, ...}, term}, thy') = again [("inv", "uminus"), ("one", "0")] thy;
  val _ = \<^assert> (name = \<^const_name>\<open>z.group\<close>);
  (*the structure that the declaration stands for: the member*)
  val _ = \<^assert> (term aconv \<^term>\<open>z.group\<close>);
  val _ = \<^assert> (length (Concept_Type.instances thy') = length (Concept_Type.instances thy));
  val differs = I.error_of (again [("one", "1")]) thy;
  val _ = writeln differs;
  val _ =
    \<^assert> (differs =
      "The component \"one\" of \"z.group2\" has been defined as \"0\", but here you specified a different value \"1\"");
\<close>

text \<open>a value of the member that the selector Simpset changes only by beta-eta is shown as it
  stands, not as \<open>Collect ((\<le>) 0)\<close>\<close>

setup \<open>
  F.member ("zn", "monoid") ([I.intT], \<^type_name>\<open>monoid\<close>)
    [("carrier", "{x :: int. 0 \<le> x}"), ("mult", "(+)"), ("one", "0")] #> snd\<close>

ML \<open>
  val differs =
    I.error_of (Concept_Type.define_instance (Proof_Context.init_global \<^theory>)
      {family = SOME "zn", name = I.qb "zn" "monoid2", define = false,
       concept = ([I.intT], \<^type_name>\<open>monoid\<close>), params = [],
       where_ = Concept_Type.Clauses [(true, (I.path "carrier", "UNIV"))],
       premises = []}) \<^theory>;
  val _ = writeln differs;
  val _ =
    \<^assert> (differs =
      "The component \"carrier\" of \"zn.monoid2\" has been defined as \"{x. 0 \<le> x}\", but here you specified a different value \"UNIV\"");
\<close>

text \<open>a value of the member that the selector Simpset changes is shown as it is changed: \<open>z.og\<close>
  has \<open>ord = int.order\<close>, so its \<open>ord.le\<close> is shown as \<open>(\<le>)\<close>, not as
  \<open>order.le int.order\<close>\<close>

ML \<open>
  val differs =
    I.error_of (Concept_Type.define_instance (Proof_Context.init_global \<^theory>)
      {family = SOME "z", name = I.qb "z" "og2", define = false,
       concept = ([I.intT], \<^type_name>\<open>ordered_group\<close>), params = [],
       where_ = Concept_Type.Clauses [(true, (I.path "ord.le", "(<)"))],
       premises = []}) \<^theory>;
  val _ = writeln differs;
  val _ =
    \<^assert> (differs =
      "The component \"ord.le\" of \"z.og2\" has been defined as \"(\<le>)\", but here you specified a different value \"(<)\"");
\<close>

subsection \<open>Members with parameters\<close>

text \<open>a parameter that is a structure is put under the views to the type that the member
  continued takes\<close>

setup \<open>
  F.member_params ("sub", "monoid") \<^type_name>\<open>monoid\<close> ("'a monoid", "'a set")
    [("carrier", "H"), ("mult", "monoid.mult G"), ("one", "monoid.one G")]
    ["H \<subseteq> monoid.carrier G"] #> snd\<close>

text \<open>the part must have the type of the member providing it\<close>

ML \<open>
  val thy = \<^theory>;
  val list_param =
    I.error_of
      (F.member_params ("sub", "group2") \<^type_name>\<open>group\<close> ("'a group", "'a list")
        [("inv", "group.inv G")] [])
      thy;
  val _ =
    I.check list_param
      ("Cannot define \"sub.group2\": its monoid part must equal sub.monoid, but:\n" ^
       "  sub.monoid :: \"'a monoid \<Rightarrow> 'a set \<Rightarrow> 'a monoid\"\n" ^
       "  the monoid part of sub.group2 :: \"'a monoid \<Rightarrow> 'a list \<Rightarrow> 'a monoid\"\n" ^
       "Please check your type declarations");
\<close>

setup \<open>
  F.member_params ("sub", "group") \<^type_name>\<open>group\<close> ("'a group", "'a set")
    [("inv", "group.inv G")] ["H \<subseteq> monoid.carrier (group.monoid G)"] #> snd\<close>

text \<open>the parameters as a member takes them; what a declaration stands for on its parameters:
  the new constant on them, or without define the member that is continued\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = Proof_Context.init_global thy |> Variable.declare_typ I.a;
  val (_, ctxt) =
    Proof_Context.add_fixes
      [(Binding.name "G", SOME (Syntax.read_typ ctxt "'a group"), NoSyn),
       (Binding.name "H", SOME (Syntax.read_typ ctxt "'a set"), NoSyn)] ctxt;
  val read = Syntax.read_term ctxt;
  val params = map read ["G", "H"];
  (*sub.monoid takes a monoid: the group under the view of its major parent*)
  val _ =
    \<^assert> (eq_list (op aconv)
      (Concept_Type.passed_to thy \<^const_name>\<open>sub.monoid\<close> params,
        [read "group.monoid G", read "H"]));
  val _ =
    \<^assert> (eq_list (op aconv)
      (Concept_Type.passed_to thy \<^const_name>\<open>sub.group\<close> params, params));
  fun declared name define wh =
    Concept_Type.define_instance ctxt
      {family = SOME "sub", name = I.qb "sub" name, define = define,
       concept = ([I.a], \<^type_name>\<open>group\<close>), params = params,
       where_ = Concept_Type.Clauses (map (pair true o apfst I.path) wh),
       premises = [read "H \<subseteq> monoid.carrier (group.monoid G)"]} thy;
  val ({instance = {name, ...}, term}, _) = declared "group3" false [];
  val _ = \<^assert> (name = \<^const_name>\<open>sub.group\<close> andalso term aconv read "sub.group G H");
  val ({instance = {name, ...}, term}, _) = declared "group4" true [("inv", "group.inv G")];
  val _ =
    \<^assert> (Long_Name.base_name name = "group4" andalso
      (case strip_comb term of
        (Const (c, _), args) => c = name andalso eq_list (op aconv) (args, params)
      | _ => false));
\<close>

lemma "monoid.carrier (group.monoid (sub.group G H)) = H" by simp
lemma "monoid.mult (group.monoid (sub.group G H)) = monoid.mult (group.monoid G)" by simp
lemma "group.inv (sub.group G H) = group.inv G" by simp

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val [{path, term, ...}] = #sources (the (Concept_Type.get_instance thy \<^const_name>\<open>sub.group\<close>));
  val _ = \<^assert> (path = [\<^const_name>\<open>group.monoid\<close>]);
  val _ =
    \<^assert> (term aconv Syntax.read_term ctxt "sub.monoid (group.monoid (G :: 'a group)) H");
  (*both sides have a premise: each has its own*)
  val _ =
    F.expect ctxt "group.monoid (sub.group (G :: 'a group) H)"
      ("concept (sub.group (G :: 'a group) H) \<Longrightarrow> concept (sub.monoid (group.monoid G) H) \<Longrightarrow> " ^
        "group.monoid (sub.group G H) = sub.monoid (group.monoid G) H");
\<close>

text \<open>the implication that the instance command hands in leaves the premise of the instance\<close>

setup \<open>fn thy =>
  let
    val ctxt = Proof_Context.init_global thy;
    fun eq c = #concept_eq (the (Concept_Type.get_instance thy c));
    val implication =
      Goal.prove_global thy ["G", "H"] []
        (Syntax.read_prop ctxt
          "concept (sub.group G H) \<Longrightarrow> concept (sub.monoid (group.monoid G) H)")
        (fn {context = ctxt', ...} =>
          asm_full_simp_tac
            (put_simpset HOL_basic_ss ctxt'
              |> Simplifier.add_simps [eq \<^const_name>\<open>sub.group\<close>, eq \<^const_name>\<open>sub.monoid\<close>]) 1);
  in Concept_Type.add_implication \<^const_name>\<open>sub.group\<close> implication thy end\<close>

ML \<open>
  val ctxt = \<^context>;
  val _ =
    F.expect ctxt "group.monoid (sub.group (G :: 'a group) H)"
      ("concept (sub.group (G :: 'a group) H) \<Longrightarrow> " ^
        "group.monoid (sub.group G H) = sub.monoid (group.monoid G) H");
\<close>

lemma "concept (sub.group G H) \<Longrightarrow> group.monoid (sub.group G H) = sub.monoid (group.monoid G) H"
  by simp

subsection \<open>A member with a named clause\<close>

text \<open>the source stays the member that it continues; the equation with the term of the clause
  is proved from the comparison of the values taken over with those of the term\<close>

setup \<open>fn thy =>
  Concept_Type.define_instance (Proof_Context.init_global thy)
    {family = SOME "z", name = I.qb "z" "cg2", define = true,
     concept = ([I.intT], "Type_Layer_Test.comm_group"), params = [],
     where_ = Concept_Type.Named [(true, (("h", Position.none), \<^term>\<open>int.group\<close>))],
     premises = []} thy
  |> snd\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val [{path = [], term, ...}] = #sources (the (Concept_Type.get_instance thy \<^const_name>\<open>z.cg2\<close>));
  val _ = \<^assert> (term aconv \<^term>\<open>z.group\<close>);
  val _ =
    \<^assert> (Option.map Thm.prop_of (Concept_Type.whole_equation ctxt \<^term>\<open>z.cg2\<close>) =
      SOME \<^prop>\<open>concept z.cg2 \<Longrightarrow> concept int.group \<Longrightarrow> z.cg2 = int.group\<close>);
  (*a term whose values differ from those taken over*)
  val differs =
    I.error_of (fn thy =>
      Concept_Type.define_instance (Proof_Context.init_global thy)
        {family = SOME "z", name = I.qb "z" "cg3", define = true,
         concept = ([I.intT], "Type_Layer_Test.comm_group"), params = [],
         where_ = Concept_Type.Named [(true, (("h", Position.none), \<^term>\<open>int.g4\<close>))],
         premises = []} thy) thy;
  val _ =
    I.check differs
      ("The component \"one\" of \"z.cg3\" has been defined as \"0\", but here you specified a different value \"1\"\n" ^
       "The value comes from \"h\"");
  (*a term of the concept at other type arguments: an ordinary type error, not a complaint
    about values*)
  val other_arguments =
    I.error_of (fn thy =>
      Concept_Type.define_instance (Proof_Context.init_global thy)
        {family = SOME "z", name = I.qb "z" "cg4", define = true,
         concept = ([I.intT], "Type_Layer_Test.comm_group"), params = [],
         where_ = Concept_Type.Named [(true, (("h", Position.none), \<^term>\<open>undefined :: nat group\<close>))],
         premises = []} thy) thy;
  val _ = \<^assert> (String.isPrefix "Type unification failed" other_arguments);
\<close>

subsection \<open>The complaints\<close>

ML \<open>
  val thy = \<^theory>;
  val group = \<^type_name>\<open>group\<close>;
  (*the part must have the type of the member providing it: the nearest node that the family
    provides is named*)
  val (_, thy_y) =
    F.member ("y", "monoid") ([I.intT], \<^type_name>\<open>monoid\<close>)
      [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0")] thy;
  val at_nat =
    I.error_of (F.member ("y", "g3") ([\<^typ>\<open>nat\<close>], group) [("inv", "\<lambda>x. x")]) thy_y;
  val _ =
    I.check at_nat
      ("Cannot define \"y.g3\": its monoid part must equal y.monoid, but:\n" ^
       "  y.monoid :: \"int monoid\"\n" ^
       "  the monoid part of y.g3 :: \"nat monoid\"\n" ^
       "Please check your type declarations");
  val at_group =
    I.error_of (F.member ("z", "g3") ([\<^typ>\<open>nat\<close>], group) [("inv", "\<lambda>x. x")]) thy;
  val _ =
    I.check at_group
      ("Cannot define \"z.g3\": its group part must equal z.group, but:\n" ^
       "  z.group :: \"int group\"\n" ^
       "  the group part of z.g3 :: \"nat group\"\n" ^
       "Please check your type declarations");
  (*a value that differs from the one taken over*)
  val differs =
    I.error_of (F.member ("y", "g4") ([I.intT], group) [("one", "1"), ("inv", "uminus")]) thy_y;
  val _ =
    I.check differs
      "The component \"one\" of \"y.g4\" has been defined as \"0\", but here you specified a different value \"1\"";
  (*the major parent by its name in place of the member: the member is not the source*)
  val (_, thy') =
    F.member ("y", "g5") ([I.intT], group) [("monoid", "int2.monoid"), ("inv", "uminus")] thy_y;
  val [{term, ...}] =
    #sources (the (Concept_Type.get_instance thy' (Sign.full_name thy' (I.qb "y" "g5"))));
  val _ = \<^assert> (term aconv \<^term>\<open>int2.monoid\<close>);
\<close>


subsection \<open>Members with clauses that are not transparent\<close>

text \<open>A leaf that a member takes over from the member that it continues is read on that member,
  and that member decides whether it unfolds.  zu.group continues zu.monoid, no clause of which
  is transparent; zu.comm_group continues zu.group at its own type; zw.group continues
  zw.monoid, every clause of which is\<close>

setup \<open>fn thy =>
  let
    val monoid = ([I.intT], \<^type_name>\<open>monoid\<close>);
    val group = ([I.intT], \<^type_name>\<open>group\<close>);
    val values = [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0")];
    val (_, thy) = I.def_marks true ("zu", "monoid") monoid (map (pair false) values) thy;
    val (_, thy) = I.def_marks true ("zu", "group") group [(false, ("inv", "uminus"))] thy;
    val (_, thy) =
      I.def_marks true ("zu", "comm_group") ([I.intT], "Type_Layer_Test.comm_group") [] thy;
    val (_, thy) = I.def_marks true ("zw", "monoid") monoid (map (pair true) values) thy;
    val (_, thy) = I.def_marks true ("zw", "group") group [(false, ("inv", "uminus"))] thy;
  in thy end\<close>

ML \<open>
  val ctxt = \<^context>;
  val becomes = U.becomes_in ctxt and stays = U.stays_in ctxt;
  val _ = becomes "monoid.carrier (group.monoid zu.group)" "monoid.carrier zu.monoid";
  val _ = stays "group.inv zu.group";
  val _ = becomes "group.inv zu.comm_group" "group.inv zu.group";
  val _ = becomes "monoid.one (group.monoid zu.comm_group)" "monoid.one zu.monoid";
  val _ = becomes "monoid.carrier (group.monoid zw.group)" "UNIV :: int set";
  val _ = stays "group.inv zw.group";
  (*one step at the head: the leaf read on the member, or at once its value where the leaf of the
    member unfolds; from that member*)
  val from_member = Concept_Type.Comes_From_Instance;
  val _ =
    U.expect_at_head ctxt "monoid.carrier (group.monoid zu.group)"
      (SOME ("monoid.carrier zu.monoid", from_member \<^const_name>\<open>zu.monoid\<close>));
  val _ =
    U.expect_at_head ctxt "group.inv zu.comm_group"
      (SOME ("group.inv zu.group", from_member \<^const_name>\<open>zu.group\<close>));
  val _ =
    U.expect_at_head ctxt "monoid.carrier (group.monoid zw.group)"
      (SOME ("UNIV :: int set", from_member \<^const_name>\<open>zw.monoid\<close>));
  val _ = U.expect_at_head ctxt "group.inv zu.group" NONE;
  (*a request: the values of the instances that it names; a member takes its own over*)
  val _ =
    U.becomes_in (U.request [\<^const_name>\<open>zu.group\<close>] ctxt)
      "monoid.carrier (group.monoid zu.group)" "monoid.carrier zu.monoid";
  val _ =
    U.becomes_in (U.request [\<^const_name>\<open>zu.group\<close>, \<^const_name>\<open>zu.monoid\<close>] ctxt)
      "monoid.carrier (group.monoid zu.group)" "UNIV :: int set";
  val _ =
    U.becomes_in (U.request [\<^const_name>\<open>zu.comm_group\<close>] ctxt)
      "group.inv zu.comm_group" "uminus :: int \<Rightarrow> int";
  val _ =
    U.becomes_in (Concept_Type.request_values Concept_Type.All_Instances ctxt)
      "group.inv zu.comm_group" "uminus :: int \<Rightarrow> int";
\<close>

text \<open>Such a member is rewritten by simp, through its source: a leaf taken over has no name\<close>

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (map (Concept_Type.rewritten_by_simp thy)
      [\<^const_name>\<open>zu.monoid\<close>, \<^const_name>\<open>zu.group\<close>, \<^const_name>\<open>zu.comm_group\<close>,
       \<^const_name>\<open>zw.group\<close>] =
      [false, true, true, true]);
  val _ =
    \<^assert> (#unfolds (the (Concept_Type.get_instance thy \<^const_name>\<open>zw.group\<close>)) =
      [true, true, true, false]);
  val _ =
    \<^assert> (U.named_leaves thy \<^const_name>\<open>zu.monoid\<close> =
      [("carrier", false), ("mult", false), ("one", false)]);
  val _ = \<^assert> (U.named_leaves thy \<^const_name>\<open>zu.group\<close> = [("inv", false)]);
  val _ = \<^assert> (null (U.named_leaves thy \<^const_name>\<open>zu.comm_group\<close>));
\<close>

text \<open>The same with parameters and premises: subu.group continues subu.monoid and subu.comm_group
  continues subu.group, no clause transparent.  A leaf taken over is read on the member, on the
  arguments that it passes; so is the carrier of subu.group, whose source has a premise that
  simp cannot prove here.  The equation of a leaf that has a name has no premise\<close>

setup \<open>fn thy =>
  let
    fun member qn concept types wh prems =
      I.def_params_marks true qn concept types (map (pair false) wh) prems;
    val (_, thy) =
      member ("subu", "monoid") \<^type_name>\<open>monoid\<close> ("'a monoid", "'a set")
        [("carrier", "H"), ("mult", "monoid.mult G"), ("one", "monoid.one G")]
        ["H \<subseteq> monoid.carrier G"] thy;
    val (_, thy) =
      member ("subu", "group") \<^type_name>\<open>group\<close> ("'a group", "'a set")
        [("inv", "group.inv G")] ["H \<subseteq> monoid.carrier (group.monoid G)"] thy;
    val (_, thy) =
      member ("subu", "comm_group") "Type_Layer_Test.comm_group" ("'a group", "'a set") []
        ["H \<subseteq> monoid.carrier (group.monoid G)"] thy;
  in thy end\<close>

ML \<open>
  val ctxt = \<^context>;
  val thy = \<^theory>;
  val becomes = U.becomes_in ctxt and stays = U.stays_in ctxt;
  val carrier_on_member = "monoid.carrier (subu.monoid (group.monoid (G :: 'a group)) H)";
  val _ =
    becomes "group.inv (subu.comm_group (G :: 'a group) H)"
      "group.inv (subu.group (G :: 'a group) H)";
  val _ = stays "group.inv (subu.group (G :: 'a group) H)";
  val _ = becomes "monoid.carrier (group.monoid (subu.group (G :: 'a group) H))" carrier_on_member;
  val _ =
    becomes "monoid.carrier (group.monoid (subu.comm_group (G :: 'a group) H))" carrier_on_member;
  val _ =
    U.expect_at_head ctxt "group.inv (subu.comm_group (G :: 'a group) H)"
      (SOME ("group.inv (subu.group (G :: 'a group) H)", from_member \<^const_name>\<open>subu.group\<close>));
  val _ =
    U.expect_at_head ctxt "monoid.carrier (group.monoid (subu.group (G :: 'a group) H))"
      (SOME (carrier_on_member, from_member \<^const_name>\<open>subu.monoid\<close>));
  val _ =
    U.becomes_in (U.request [\<^const_name>\<open>subu.comm_group\<close>] ctxt)
      "group.inv (subu.comm_group (G :: 'a group) H)" "group.inv (G :: 'a group)";
  val _ =
    \<^assert> (map (Concept_Type.rewritten_by_simp thy)
      [\<^const_name>\<open>subu.monoid\<close>, \<^const_name>\<open>subu.group\<close>,
       \<^const_name>\<open>subu.comm_group\<close>] =
      [false, true, true]);
  val _ =
    \<^assert> (U.named_leaves thy \<^const_name>\<open>subu.monoid\<close> =
      [("carrier", false), ("mult", false), ("one", false)]);
  val _ = \<^assert> (U.named_leaves thy \<^const_name>\<open>subu.group\<close> = [("inv", false)]);
  fun prop s = Logic.varify_global (Syntax.read_prop ctxt s);
  val _ =
    \<^assert> (U.leaf_equation thy \<^const_name>\<open>subu.group\<close> "inv" aconv
      prop "group.inv (subu.group (G :: 'a group) H) = group.inv G");
  val _ =
    \<^assert> (U.leaf_equation thy \<^const_name>\<open>subu.monoid\<close> "carrier" aconv
      prop "monoid.carrier (subu.monoid (G :: 'a monoid) H) = H");
\<close>

end
