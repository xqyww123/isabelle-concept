theory Instance_Test
  imports Type_Layer_Test
begin

ML \<open>
structure I =
struct
  fun path s = map (rpair Position.none) (space_explode "." s);
  fun qb q n = Binding.qualify true q (Binding.name n);
  (*an instance q.n without parameters, outside any family or a member of the family q*)
  fun def family (q, n) p wh thy =
    Concept_Type.define_instance (Proof_Context.init_global thy)
      {family = if family then SOME q else NONE, name = qb q n, define = true, concept = p,
       params = [], where_ = Concept_Type.Clauses (map (apfst path) wh), premises = []} thy;
  val def_global = def false;
  val intT = \<^typ>\<open>int\<close>;
  val a = TFree ("'a", \<^sort>\<open>type\<close>);
  (*an instance q.n of a concept at 'a with the parameters G and H of the given types, under the
    premises*)
  fun with_params family (q, n) concept (GT, HT) wheres prems thy =
    let
      val ctxt = Proof_Context.init_global thy |> Variable.declare_typ a;
      val GT = Syntax.read_typ ctxt GT and HT = Syntax.read_typ ctxt HT;
      val ([g, h], ctxt) = Proof_Context.add_fixes
        [(Binding.name "G", SOME GT, NoSyn), (Binding.name "H", SOME HT, NoSyn)] ctxt;
    in
      Concept_Type.define_instance ctxt
        {family = if family then SOME q else NONE, name = qb q n, define = true,
         concept = ([a], concept), params = [Free (g, GT), Free (h, HT)],
         where_ = wheres ctxt, premises = map (Syntax.read_term ctxt) prems} thy
    end;
  fun def_params family qn concept types wh =
    with_params family qn concept types (K (Concept_Type.Clauses (map (apfst path) wh)));
  fun def_sub qn concept GT = def_params false qn concept (GT, "'a set");
  (*the same by named clauses, each a name and a term as it is written*)
  fun def_named family qn concept types named =
    with_params family qn concept types (fn ctxt =>
      Concept_Type.Named
        (map (fn (name, t) => ((name, Position.none), Syntax.read_term ctxt t)) named));
  fun error_of f thy = (f thy; "no error") handle ERROR msg => Protocol_Message.clean_output msg;
  (*the text is the expected one; else it is shown*)
  fun check actual expected =
    if actual = expected then () else error ("Unexpected text:\n" ^ actual);
end
\<close>

subsection \<open>Global instances\<close>

setup \<open>fn thy =>
  let
    val (_, thy) = I.def_global ("int", "monoid") ([I.intT], \<^type_name>\<open>monoid\<close>)
      [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0")] thy;
    val (_, thy) = I.def_global ("int", "group") ([I.intT], \<^type_name>\<open>group\<close>)
      [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0"), ("inv", "uminus")] thy;
    val (_, thy) = I.def_global ("int", "order") ([I.intT], \<^type_name>\<open>order\<close>)
      [("carrier", "UNIV"), ("le", "(\<le>)")] thy;
    (*the carrier comes through the view: the header of ordered_group maps it*)
    val (_, thy) = I.def_global ("int", "og") ([I.intT], \<^type_name>\<open>ordered_group\<close>)
      [("mult", "(+)"), ("one", "0"), ("inv", "uminus"), ("ord", "int.order"),
       ("norm", "\<lambda>x. nat \<bar>x\<bar>")] thy;
    (*values written as lambda terms and set comprehensions*)
    val (_, thy) = I.def_global ("int2", "monoid") ([I.intT], \<^type_name>\<open>monoid\<close>)
      [("carrier", "{x. 0 < x}"), ("mult", "\<lambda>x y. x + y"), ("one", "0")] thy;
  in thy end\<close>

term "int.group"
term "int.og"
value "monoid.mult (group.monoid int.group) 2 3"
value "group.inv int.group 5"
value "order.le (ordered_group.ord int.og) 1 2"
value "ordered_group.norm int.og (- 4)"

text \<open>the selector simproc reads the values\<close>

lemma "monoid.mult int.monoid = (+)" by simp
lemma "monoid.carrier (group.monoid int.group) = UNIV" by simp
lemma "group.inv int.group = uminus" by simp
lemma "monoid.mult (group.monoid int.group) 2 3 = 5" by simp
lemma "order.le (ordered_group.ord int.og) = (\<le>)" by simp
lemma "order.carrier (ordered_group.ord int.og) = UNIV" by simp
lemma "monoid.carrier (group.monoid (ordered_group.group int.og)) = UNIV" by simp
lemma "ordered_group.norm int.og (- 4) = 4" by simp
lemma "monoid.mult int2.monoid = (+)" by simp
lemma "monoid.carrier int2.monoid = {x. 0 < x}" by simp

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val SOME {name, concept = (_, D), params, constraint, concept_eq, sources, ...} =
    Concept_Type.get_instance thy \<^const_name>\<open>int.group\<close>;
  val _ = \<^assert> (D = \<^type_name>\<open>group\<close> andalso null params andalso null sources);
  val _ = \<^assert> (constraint = \<^Const>\<open>True\<close>);
  val _ =
    \<^assert> (Thm.prop_of concept_eq aconv
      HOLogic.mk_Trueprop (Syntax.read_term ctxt "concept int.group = True"));
  (*the hidden field of an instance without premises is True: the predicate holds, under the
    views of major parents too*)
  fun holds s =
    Concept_Type.concept_holds ctxt (Syntax.read_term ctxt s) |> Option.map Thm.prop_of;
  val _ =
    \<^assert> (holds "int.group" = SOME (HOLogic.mk_Trueprop (Syntax.read_term ctxt "concept int.group")));
  val _ =
    \<^assert> (holds "group.monoid int.group" =
      SOME (HOLogic.mk_Trueprop (Syntax.read_term ctxt "concept (group.monoid int.group)")));
  val _ =
    \<^assert> (holds "ordered_group.ord (G :: 'a ordered_group)" =
      SOME (HOLogic.mk_Trueprop
        (Syntax.read_term ctxt "concept (ordered_group.ord (G :: 'a ordered_group))")));
  val _ = \<^assert> (is_none (holds "G :: 'a group"));
  val _ = \<^assert> (length (Concept_Type.instances thy) = 5);
\<close>

subsection \<open>Parameters and premises\<close>

setup \<open>
  I.def_sub ("group", "sub") \<^type_name>\<open>group\<close> "'a group"
    [("carrier", "H"), ("mult", "monoid.mult (group.monoid G)"),
     ("one", "monoid.one (group.monoid G)"), ("inv", "group.inv G")]
    ["H \<subseteq> monoid.carrier (group.monoid G)", "monoid.one (group.monoid G) \<in> H"] #> snd\<close>

lemma "monoid.carrier (group.monoid (group.sub G H)) = H" by simp
lemma "monoid.mult (group.monoid (group.sub G H)) = monoid.mult (group.monoid G)" by simp
lemma "group.inv (group.sub G H) = group.inv G" by simp
lemma "group.inv (group.sub int.group UNIV) = uminus" by simp

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val SOME {concept_eq, ...} = Concept_Type.get_instance thy \<^const_name>\<open>group.sub\<close>;
  (*the hidden field is the conjunction of the premises*)
  val expected =
    Logic.varify_global
      (HOLogic.mk_Trueprop
        (Syntax.read_term ctxt
          ("concept (group.sub (G :: 'a group) H) = " ^
            "(H \<subseteq> monoid.carrier (group.monoid G) \<and> monoid.one (group.monoid G) \<in> H)")));
  val _ = \<^assert> (Thm.prop_of concept_eq aconv expected);
  val _ =
    \<^assert> (is_none
      (Concept_Type.concept_holds ctxt (Syntax.read_term ctxt "group.sub (G :: 'a group) H")));
\<close>

subsection \<open>A part given as a whole\<close>

text \<open>the name of the major parent names its part; a term of the type of a descendant is put
  under the views to it\<close>

setup \<open>
  I.def_sub ("og", "triv") \<^type_name>\<open>ordered_group\<close> "'a group"
    [("group", "G"), ("ord.le", "\<lambda>x y. x = y"), ("norm", "\<lambda>x. 0")] [] #> snd\<close>

lemma "group.inv (ordered_group.group (og.triv G H)) = group.inv G" by simp
lemma
  "monoid.carrier (group.monoid (ordered_group.group (og.triv G H))) =
    monoid.carrier (group.monoid G)"
  by simp
lemma "order.le (ordered_group.ord (og.triv G H)) x y = (x = y)" by simp
lemma "order.carrier (ordered_group.ord (og.triv G H)) = monoid.carrier (group.monoid G)" by simp

setup \<open>
  I.def_sub ("grp", "copy") \<^type_name>\<open>group\<close> "'a ordered_group"
    [("monoid", "G"), ("inv", "group.inv (ordered_group.group G)")] [] #> snd\<close>

lemma
  "monoid.mult (group.monoid (grp.copy G H)) =
    monoid.mult (group.monoid (ordered_group.group G))"
  by simp

subsection \<open>Sources\<close>

text \<open>a node that a clause gives as a whole is the term of the clause: under the predicate of
  either side unless its hidden field is True\<close>

lemma "ordered_group.ord int.og = int.order" by simp
lemma "concept G \<Longrightarrow> ordered_group.group (og.triv G H) = G" by simp
lemma "ordered_group.group (og.triv int.group UNIV) = int.group" by simp
lemma "concept G \<Longrightarrow> group.monoid (grp.copy G H) = group.monoid (ordered_group.group G)" by simp

text \<open>an instance of a refinement by the name of its major parent: the source has the type of
  the instance\<close>

setup \<open>
  I.def_sub ("cg", "of") "Type_Layer_Test.comm_group" "'a group" [("group", "G")] [] #> snd\<close>

text \<open>an instance whose predicate gives that of its source\<close>

setup \<open>
  I.def_sub ("grp", "res") \<^type_name>\<open>group\<close> "'a group"
    [("monoid", "G"), ("inv", "group.inv G")] ["concept G"] #> snd\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val schematic = Proof_Context.set_mode Proof_Context.mode_schematic ctxt;
  fun equation_of ctxt' s =
    Concept_Type.source_equation ctxt' (Syntax.read_term ctxt' s) |> Option.map Thm.prop_of;
  fun expect ctxt' s prop =
    \<^assert> (equation_of ctxt' s = SOME (Syntax.read_prop ctxt' prop));
  val _ = expect ctxt "ordered_group.ord int.og" "ordered_group.ord int.og = int.order";
  val _ =
    expect ctxt "ordered_group.group (og.triv (G :: 'a group) H)"
      "concept (G :: 'a group) \<Longrightarrow> ordered_group.group (og.triv G H) = G";
  (*the schematic variables stay*)
  val _ =
    expect schematic "ordered_group.group (og.triv (?G :: ?'a group) ?H)"
      "concept (?G :: ?'a group) \<Longrightarrow> ordered_group.group (og.triv ?G ?H) = ?G";
  (*the condition of the source is stated below the views of major parents at its head*)
  val _ =
    expect ctxt "group.monoid (grp.copy (G :: 'a ordered_group) H)"
      ("concept (G :: 'a ordered_group) \<Longrightarrow> " ^
        "group.monoid (grp.copy G H) = group.monoid (ordered_group.group G)");
  (*a source of the type of the instance: the equation is there, and simp does not use it*)
  val _ =
    expect ctxt "cg.of (G :: 'a group) H" "concept (G :: 'a group) \<Longrightarrow> cg.of G H = G";
  val _ =
    \<^assert> (Thm.is_reflexive
      (Simplifier.rewrite ctxt (Thm.cterm_of ctxt (Syntax.read_term ctxt "cg.of (G :: 'a group) H"))));
  (*the view of the major parent of such an instance has the view of its source, under the same
    premise; simp uses that one*)
  val _ =
    expect ctxt "group.monoid (cg.of (G :: 'a group) H)"
      "concept (G :: 'a group) \<Longrightarrow> group.monoid (cg.of G H) = group.monoid G";
  (*no source at these views, and none for a term that is no instance under views*)
  val _ = \<^assert> (is_none (equation_of ctxt "group.monoid (ordered_group.group (og.triv (G :: 'a group) H))"));
  val _ = \<^assert> (is_none (equation_of ctxt "group.monoid (G :: 'a group)"));
  (*both sides have their premise*)
  val _ =
    expect ctxt "group.monoid (grp.res (G :: 'a group) H)"
      ("concept (grp.res (G :: 'a group) H) \<Longrightarrow> concept G \<Longrightarrow> " ^
        "group.monoid (grp.res G H) = group.monoid G");
\<close>

text \<open>the implication from the instance to its source leaves the premise of the instance only\<close>

setup \<open>fn thy =>
  let
    val SOME {concept_eq, ...} = Concept_Type.get_instance thy \<^const_name>\<open>grp.res\<close>;
  in Concept_Type.add_implication \<^const_name>\<open>grp.res\<close> (concept_eq RS @{thm iffD1}) thy end\<close>

ML \<open>
  val ctxt = \<^context>;
  val _ =
    \<^assert> (Option.map Thm.prop_of
        (Concept_Type.source_equation ctxt
          (Syntax.read_term ctxt "group.monoid (grp.res (G :: 'a group) H)")) =
      SOME (Syntax.read_prop ctxt
        ("concept (grp.res (G :: 'a group) H) \<Longrightarrow> " ^
          "group.monoid (grp.res G H) = group.monoid G")));
  val SOME {sources = [{forward = SOME _, path, ...}], ...} =
    Concept_Type.get_instance \<^theory> \<^const_name>\<open>grp.res\<close>;
  val _ = \<^assert> (path = [\<^const_name>\<open>group.monoid\<close>]);
\<close>

lemma "concept (grp.res G H) \<Longrightarrow> monoid.one (group.monoid (grp.res G H)) = monoid.one (group.monoid G)"
  by simp

lemma "concept G \<Longrightarrow> group.monoid (cg.of G H) = group.monoid G" by simp

text \<open>only one view of a major parent has that equation: views above it follow by the
  congruence of the simplifier, and a view with a qualifier has none\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>ogr\<close>, args = [a],
    parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>ordered_group\<close>), items = []} #> snd\<close>

setup \<open>
  I.def_sub ("ogr", "of") "Instance_Test.ogr" "'a ordered_group" [("ordered_group", "G")] [] #> snd\<close>

lemma
  "concept G \<Longrightarrow>
    group.monoid (ordered_group.group (ogr.of G H)) = group.monoid (ordered_group.group G)"
  by simp

ML \<open>
  val ctxt = \<^context>;
  val _ =
    expect ctxt "ordered_group.group (ogr.of (G :: 'a ordered_group) H)"
      "concept (G :: 'a ordered_group) \<Longrightarrow> ordered_group.group (ogr.of G H) = ordered_group.group G";
  val _ =
    \<^assert> (is_none (equation_of ctxt
      "group.monoid (ordered_group.group (ogr.of (G :: 'a ordered_group) H))"));
  val _ =
    \<^assert> (is_none (equation_of ctxt "ordered_group.ord (ogr.of (G :: 'a ordered_group) H)"));
\<close>

text \<open>below a view with a qualifier the left side has no condition, so the implication is not
  used there: it would put the predicate of the instance, which asks for more, in the place of
  that of the source\<close>

setup \<open>
  I.def_sub ("og", "r") \<^type_name>\<open>ordered_group\<close> "'a order"
    [("ord", "G"), ("mult", "\<lambda>x y. x"), ("one", "undefined"), ("inv", "\<lambda>x. x"), ("norm", "\<lambda>x. 0")]
    ["concept G", "H \<subseteq> order.carrier G"] #> snd\<close>

lemma before_implication: "concept G \<Longrightarrow> ordered_group.ord (og.r G H) = G" by simp

setup \<open>fn thy =>
  let val SOME {concept_eq, ...} = Concept_Type.get_instance thy \<^const_name>\<open>og.r\<close> in
    Concept_Type.add_implication \<^const_name>\<open>og.r\<close>
      ((concept_eq RS @{thm iffD1}) RS @{thm conjunct1}) thy
  end\<close>

lemma "concept G \<Longrightarrow> ordered_group.ord (og.r G H) = G" by simp

ML \<open>
  val ctxt = \<^context>;
  val t = Syntax.read_term ctxt "ordered_group.ord (og.r (G :: 'a order) H)";
  val _ =
    \<^assert> (Option.map Thm.prop_of (Concept_Type.source_equation ctxt t) =
      SOME (Syntax.read_prop ctxt
        "concept (G :: 'a order) \<Longrightarrow> ordered_group.ord (og.r G H) = G"));
  (*the hidden field of the instance is True: an implication gives the predicate of the source
    outright, and no premise is left*)
  val u = Syntax.read_term ctxt "ordered_group.group (og.triv (G :: 'a group) H)";
  val ctxt' =
    Variable.declare_term u ctxt
    |> Concept_Type.assume_implications
        [Syntax.read_prop ctxt "concept (og.triv (G :: 'a group) H) \<Longrightarrow> concept G"];
  val _ = \<^assert> (Thm.nprems_of (the (Concept_Type.source_equation ctxt' u)) = 0);
  val _ = \<^assert> (Thm.nprems_of (the (Concept_Type.source_equation ctxt u)) = 1);
\<close>

subsection \<open>others, and named clauses\<close>

text \<open>others = t gives the leaves that nothing else gives; the nearest node of the major chain
  whose leaves are all stored as they are read of t has the part of t there as its source\<close>

setup \<open>fn thy =>
  let
    val (_, thy) = I.def_global ("cg", "int") ([I.intT], "Type_Layer_Test.comm_group")
      [("others", "int.group")] thy;
    (*the carrier comes through the mapping of ord: it is the same as that of int.group, but
      not as it stands*)
    val (_, thy) = I.def_global ("int", "og2") ([I.intT], \<^type_name>\<open>ordered_group\<close>)
      [("others", "int.group"), ("ord", "int.order"), ("norm", "\<lambda>x. nat \<bar>x\<bar>")] thy;
    (*every leaf is written: others gives none, and its term is no source*)
    val (_, thy) = I.def_global ("int", "g3") ([I.intT], \<^type_name>\<open>group\<close>)
      [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0"), ("inv", "uminus"),
       ("others", "int.group")] thy;
    (*a leaf that differs: the term of others is no source of that node*)
    val (_, thy) = I.def_global ("int", "g4") ([I.intT], \<^type_name>\<open>group\<close>)
      [("one", "1"), ("others", "int.group")] thy;
  in thy end\<close>

lemma "group.inv cg.int = uminus" by simp
lemma "ordered_group.group int.og2 = int.group" by simp
lemma "monoid.one (group.monoid int.g4) = 1" by simp
lemma "monoid.mult (group.monoid int.g4) = (+)" by simp

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  fun sources c = #sources (the (Concept_Type.get_instance thy c));
  val [{path = [], term, ...}] = sources \<^const_name>\<open>cg.int\<close>;
  val _ = \<^assert> (term aconv \<^term>\<open>int.group\<close>);
  val _ =
    \<^assert> (Option.map Thm.prop_of (Concept_Type.source_equation ctxt \<^term>\<open>cg.int\<close>) =
      SOME \<^prop>\<open>cg.int = int.group\<close>);
  val _ =
    \<^assert> (map #path (sources \<^const_name>\<open>int.og2\<close>) =
      [[\<^const_name>\<open>ordered_group.ord\<close>], [\<^const_name>\<open>ordered_group.group\<close>]]);
  val _ = \<^assert> (null (sources \<^const_name>\<open>int.g3\<close>));
  val _ = \<^assert> (null (sources \<^const_name>\<open>int.g4\<close>));
  val twice =
    I.error_of
      (I.def_global ("int", "g5") ([I.intT], \<^type_name>\<open>group\<close>)
        [("others", "int.group"), ("others", "int.group")]) thy;
  val _ = I.check twice "The component \"others\" of \"int.g5\" is specified twice";
\<close>

text \<open>a named clause gives every leaf; outside a family its term, under the views to the type of
  the instance, is the source of the whole instance\<close>

setup \<open>
  I.def_named false ("m", "of") \<^type_name>\<open>monoid\<close> ("'a group", "'a set")
    [("h", "group.sub G H")] ["concept (group.sub G H)"] #> snd\<close>

lemma "monoid.carrier (m.of G H) = H" by simp

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val x = Syntax.read_term ctxt "m.of (G :: 'a group) H";
  val [{path = [], term, ...}] = #sources (the (Concept_Type.get_instance thy \<^const_name>\<open>m.of\<close>));
  val _ =
    \<^assert> (term aconv Syntax.read_term ctxt "group.monoid (group.sub (G :: 'a group) H)");
  (*the equation that the instance command replaces the instance by its source with: both
    premises, the second on the source as it stands*)
  val _ =
    \<^assert> (Option.map Thm.prop_of (Concept_Type.whole_equation ctxt x) =
      SOME (Syntax.read_prop ctxt
        ("concept (m.of (G :: 'a group) H) \<Longrightarrow> concept (group.monoid (group.sub G H)) \<Longrightarrow> " ^
          "m.of G H = group.monoid (group.sub G H)")));
  val _ = \<^assert> (is_none (Concept_Type.whole_equation ctxt \<^term>\<open>int.group\<close>));
  (*a term of the type of an ancestor does not give every leaf: a type error*)
  val ancestor =
    I.error_of
      (I.def_named false ("g", "of") \<^type_name>\<open>group\<close> ("'a monoid", "'a set") [("h", "G")] []) thy;
  val _ = \<^assert> (String.isPrefix "Type unification failed" ancestor);
  (*a term of the concept at other type arguments: the same ordinary type error, which shows
    nothing of the representation*)
  val other_arguments =
    I.error_of
      (Concept_Type.define_instance ctxt
        {family = NONE, name = I.qb "m" "nat", define = true,
         concept = ([\<^typ>\<open>nat\<close>], \<^type_name>\<open>monoid\<close>), params = [],
         where_ = Concept_Type.Named [(("h", Position.none), \<^term>\<open>int.group\<close>)],
         premises = []}) thy;
  val _ = \<^assert> (String.isPrefix "Type unification failed" other_arguments);
  val _ = \<^assert> (not (String.isSubstring "representation" other_arguments));
\<close>

text \<open>an implication that a context assumes is used as that of the record will be\<close>

setup \<open>
  I.def_sub ("grp", "res2") \<^type_name>\<open>group\<close> "'a group"
    [("monoid", "G"), ("inv", "group.inv G")] ["concept G"] #> snd\<close>

ML \<open>
  val ctxt = \<^context>;
  val t = Syntax.read_term ctxt "group.monoid (grp.res2 (G :: 'a group) H)";
  val ctxt' =
    Variable.declare_term t ctxt
    |> Concept_Type.assume_implications
        [Syntax.read_prop ctxt "concept (grp.res2 (G :: 'a group) H) \<Longrightarrow> concept G"];
  val SOME eq = Concept_Type.source_equation ctxt' t;
  val _ =
    \<^assert> (Thm.prop_of eq aconv
      Syntax.read_prop ctxt
        ("concept (grp.res2 (G :: 'a group) H) \<Longrightarrow> " ^
          "group.monoid (grp.res2 G H) = group.monoid G"));
  val _ = \<^assert> (length (Thm.hyps_of eq) = 1);
  (*without it both sides have their premise*)
  val _ = \<^assert> (Thm.nprems_of (the (Concept_Type.source_equation ctxt t)) = 2);
\<close>

subsection \<open>Selector equations by name\<close>

lemmas inv_int = [[concept_selector "group.inv int.group"]]
lemmas mult_sub = [[concept_selector "monoid.mult (group.monoid (group.sub G H))"]]
lemmas group_triv = [[concept_selector "ordered_group.group (og.triv G H)"]]
lemmas cg_of = [[concept_selector "cg.of G H"]]

lemma holds_int: "concept int.group"
  by (tactic \<open>
    resolve_tac \<^context>
      [the (Concept_Type.concept_holds \<^context> \<^term>\<open>int.group\<close>)] 1\<close>)

lemmas inv_of_fact = holds_int[concept_selector "group.inv"]

ML \<open>
  val ctxt = \<^context>;
  fun prop s = Logic.varify_global (Syntax.read_prop ctxt s);
  val _ = \<^assert> (Thm.prop_of @{thm inv_int} aconv prop "group.inv int.group = uminus");
  val _ = \<^assert> (Thm.prop_of @{thm inv_of_fact} aconv prop "group.inv int.group = uminus");
  val _ =
    \<^assert> (Thm.prop_of @{thm mult_sub} aconv
      prop "monoid.mult (group.monoid (group.sub (G :: 'a group) H)) = monoid.mult (group.monoid G)");
  val _ =
    \<^assert> (Thm.prop_of @{thm group_triv} aconv
      prop "concept (G :: 'a group) \<Longrightarrow> ordered_group.group (og.triv G H) = G");
  val _ =
    \<^assert> (Thm.prop_of @{thm cg_of} aconv
      prop "concept (G :: 'a group) \<Longrightarrow> cg.of G H = G");
  (*a term without an equation, and a fact that is no concept fact*)
  fun named s =
    (Sledgehammer_Util.thms_of_name ctxt ("[[concept_selector \"" ^ s ^ "\"]]"); "no error")
    handle ERROR msg => Protocol_Message.clean_output msg;
  val _ = I.check (named "group.inv int.group") "no error";
  val _ = I.check (named "group.inv (G :: 'a group)") "No selector equation for \"group.inv G\"";
\<close>

text \<open>The right side of the equation is rewritten by the selector Simpset: a field read in two
  steps, by the source of m.of and by the value of group.sub, is one equation, and one under the
  premise of the first step\<close>

lemmas carrier_of = [[concept_selector "monoid.carrier (m.of G H)"]]
lemmas monoid_res =
  [[concept_selector "group.monoid (grp.res (ordered_group.group (og.triv int.group UNIV)) H)"]]

ML \<open>
  val _ =
    \<^assert> (Thm.prop_of @{thm carrier_of} aconv
      prop "monoid.carrier (m.of (G :: 'a group) H) = H");
  val _ =
    \<^assert> (Thm.prop_of @{thm monoid_res} aconv
      prop ("concept (grp.res (ordered_group.group (og.triv int.group UNIV)) H) \<Longrightarrow> " ^
        "group.monoid (grp.res (ordered_group.group (og.triv int.group UNIV)) H) = " ^
        "group.monoid int.group"));
\<close>

lemma "x \<in> monoid.carrier (m.of G H) \<Longrightarrow> x \<in> H"
  by (metis [[concept_selector "monoid.carrier (m.of G H)"]])

text \<open>The trigger names an equation by a text that reads back to its term: where the system's
  text would be read at another type, with free variables for schematic ones, or not at all, as
  for a hidden constant\<close>

definition hidden_group :: "int group" where "hidden_group = int.group"
ML \<open>val hidden_group = \<^const_name>\<open>hidden_group\<close>\<close>
hide_const hidden_group

ML \<open>
  val ctxt = \<^context>;
  val hidden = Const (hidden_group, \<^typ>\<open>int group\<close>);
  (*a proposition with K for the hidden constant*)
  fun read s =
    Syntax.read_prop ctxt s |> Term.subst_free [(Free ("K", \<^typ>\<open>int group\<close>), hidden)];
  (*the propositions of the equations that the trigger offers for a goal, with their names*)
  fun offered ctxt goal =
    Sledgehammer_MePo.mepo_suggested_facts_with_origin ctxt
      (Sledgehammer_Commands.default_params \<^theory> []) 20 NONE [] goal []
    |> map_filter (fn (((name, _), th), origin) =>
      if origin = Sledgehammer_MePo.From_Trigger then SOME (name, Thm.prop_of th) else NONE);
  (*one of them is the equation expected, and its name reads back to it*)
  fun expect ctxt goal eq =
    let val prop = Logic.varify_global (read eq) in
      (case find_first (fn (_, p) => p aconv prop) (offered ctxt goal) of
        SOME (name, _) =>
          \<^assert> (map Thm.prop_of (Sledgehammer_Util.thms_of_name ctxt name) = [prop])
      | NONE => error ("Not offered: " ^ Syntax.string_of_term ctxt prop))
    end;
  (*G at int, which a text without types would read at any type*)
  val sub_at_int =
    read "\<forall>(G :: int group) H x y. monoid.mult (group.monoid (group.sub G H)) x y = x";
  val eq_at_int =
    "monoid.mult (group.monoid (group.sub (G :: int group) H)) = monoid.mult (group.monoid G)";
  val _ = expect ctxt sub_at_int eq_at_int;
  (*schematic variables printed without their question marks, which a text without them would
    read as free variables*)
  val _ = expect (Config.put show_question_marks false ctxt) sub_at_int eq_at_int;
  (*G not fixed, so ?G in the term; the context binds ?G, so the text writes it apart*)
  val _ =
    expect (Proof_Context.bind_term (("G", 0), \<^term>\<open>int.group\<close>) ctxt)
      (read "\<forall>H x y. monoid.mult (group.monoid (group.sub (G :: int group) H)) x y = x")
      eq_at_int;
  (*a field read in two steps: the equation offered is the one to its value*)
  val _ =
    expect ctxt (read "\<forall>(G :: int group) H x. x \<in> monoid.carrier (m.of G H) \<longrightarrow> x \<in> H")
      "monoid.carrier (m.of (G :: int group) H) = H";
  (*a hidden constant, which no text but the elaborated one reads*)
  val _ =
    expect ctxt
      (read "\<forall>H x y. monoid.mult (group.monoid (group.sub (K :: int group) H)) x y = x")
      "monoid.mult (group.monoid (group.sub (K :: int group) H)) = monoid.mult (group.monoid K)";
\<close>

subsection \<open>The complaints\<close>

ML \<open>
  val thy = \<^theory>;
  val monoid = ([I.intT], \<^type_name>\<open>monoid\<close>);
  val missing =
    I.error_of (I.def_global ("int", "m2") monoid [("carrier", "UNIV")]) thy;
  val _ = writeln missing;
  val _ =
    \<^assert> (missing =
      "These components of \"int.m2\" are not specified:\n  mult :: \"int \<Rightarrow> int \<Rightarrow> int\"\n  one :: \"int\"");
  val one_missing =
    I.error_of (I.def_global ("int", "m2") monoid [("carrier", "UNIV"), ("mult", "(+)")]) thy;
  val _ = \<^assert> (one_missing = "This component of \"int.m2\" is not specified:\n  one :: \"int\"");
  val differ =
    I.error_of
      (I.def_global ("int", "m2") monoid
        [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0"), ("one", "1")]) thy;
  val _ = writeln differ;
  val _ =
    \<^assert> (differ =
      "The same component \"one\" of \"int.m2\" is given different values\n  one = 0\n  one = 1\n" ^
      "The specifications must be identical in term");
  (*the same value written twice is no error*)
  val _ =
    I.def_global ("int", "m2") monoid
      [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0"), ("one", "0")] thy;
  val no_field =
    I.error_of (I.def_global ("int", "m2") monoid [("foo", "UNIV")]) thy;
  val _ = writeln no_field;
  val _ =
    \<^assert> (no_field =
      "The concept \"monoid\" has no component named \"foo\"\nIts components are \"carrier\", \"mult\", \"one\"");
  val misfit =
    I.error_of (I.def_global ("int", "m2") monoid [("carrier", "True")]) thy;
  val _ = writeln misfit;
  val _ =
    \<^assert> (misfit =
      "The component \"carrier\" of \"int.m2\" expects type \"int set\", but the assigned value \"True\" has type \"bool\"");
\<close>

subsection \<open>What the instance command asks before it defines\<close>

text \<open>the type that a clause's right-hand side is read against, for a concept whose type
  arguments are still open; and the types that others = t makes agree\<close>

ML \<open>
  val thy = \<^theory>;
  val A = TVar (("'a", 0), \<^sort>\<open>type\<close>);
  fun clause D path = Concept_Type.clause_type thy ([A], D) (I.path path);
  val _ = \<^assert> (clause \<^type_name>\<open>group\<close> "inv" = (A --> A));
  val _ = \<^assert> (clause \<^type_name>\<open>ordered_group\<close> "ord.le" = (A --> A --> \<^typ>\<open>bool\<close>));
  (*a node: the type of its concept*)
  val _ = \<^assert> (clause \<^type_name>\<open>ordered_group\<close> "ord" = Type (\<^type_name>\<open>order\<close>, [A]));
  (*a concept farther up the major chain, by its name or through its descendant's*)
  val _ = \<^assert> (clause \<^type_name>\<open>ordered_group\<close> "monoid" = Type (\<^type_name>\<open>monoid\<close>, [A]));
  val _ =
    \<^assert> (clause \<^type_name>\<open>ordered_group\<close> "group.monoid" = Type (\<^type_name>\<open>monoid\<close>, [A]));
  (*no type where the path names nothing, and for others*)
  val _ = \<^assert> (clause \<^type_name>\<open>group\<close> "foo" = dummyT);
  val _ = \<^assert> (clause \<^type_name>\<open>group\<close> "others" = dummyT);

  (*a group read of an ordered group over the integers: each leaf of the group, with its type
    there; so the type argument is int*)
  val pairs =
    Concept_Type.others_types thy ([A], \<^type_name>\<open>group\<close>) \<^typ>\<open>int ordered_group\<close>;
  val _ = \<^assert> (length pairs = 4);
  val tyenv = fold (Sign.typ_unify thy) pairs (Vartab.empty, 0) |> #1;
  val _ = \<^assert> (Envir.norm_type tyenv A = \<^typ>\<open>int\<close>);
  (*two concepts that share the paths of some fields only: an order and a monoid have carrier*)
  val _ =
    \<^assert> (Concept_Type.others_types thy ([A], \<^type_name>\<open>order\<close>) \<^typ>\<open>nat monoid\<close> =
      [(HOLogic.mk_setT A, \<^typ>\<open>nat set\<close>)]);
  val _ = \<^assert> (null (Concept_Type.others_types thy ([A], \<^type_name>\<open>group\<close>) \<^typ>\<open>nat\<close>));

  (*whether a view has node equations*)
  val _ = \<^assert> (not (Concept_Type.has_node_equation thy \<^const_name>\<open>ordered_group.ord\<close>));
  val _ = \<^assert> (not (Concept_Type.has_node_equation thy \<^const_name>\<open>group.monoid\<close>));
\<close>

end
