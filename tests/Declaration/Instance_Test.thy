theory Instance_Test
  imports Type_Layer_Test
begin

ML \<open>
structure I =
struct
  fun path s = map (rpair Position.none) (space_explode "." s);
  fun qb q n = Binding.qualify true q (Binding.name n);
  (*equalities as printed*)
  fun stated thy (equalities: Concept_Type.equality list) =
    map (Protocol_Message.clean_output o Syntax.string_of_term_global thy o #prop) equalities;
  (*raised where step one of define_instance gives equalities to prove, as printed*)
  exception Equalities of string list;
  (*define of step one, which is to give no equalities to prove*)
  fun no_equalities thy {equalities = [], define} = define [] thy
    | no_equalities thy {equalities, ...} = raise Equalities (stated thy equalities);
  (*an instance q.n without parameters, outside any family or a member of the family q; each
    clause with whether it is transparent*)
  fun def_marks family (q, n) p wh thy =
    Concept_Type.define_instance (Proof_Context.init_global thy)
      {family = if family then SOME q else NONE, name = qb q n, define = true, concept = p,
       params = [], where_ = map (apsnd (apfst path)) wh,
       premises = [], conditions = NONE} thy
    |> no_equalities thy;
  (*the same, every clause transparent*)
  fun def family qn p wh = def_marks family qn p (map (pair true) wh);
  val def_global = def false;
  val intT = \<^typ>\<open>int\<close>;
  val a = TFree ("'a", \<^sort>\<open>type\<close>);
  (*an instance q.n of a concept at 'a with the parameters G and H of the given types, under the
    premises; each clause with whether it is transparent*)
  fun def_params_marks family (q, n) concept (GT, HT) wh prems thy =
    let
      val ctxt = Proof_Context.init_global thy |> Variable.declare_typ a;
      val GT = Syntax.read_typ ctxt GT and HT = Syntax.read_typ ctxt HT;
      val ([g, h], ctxt) = Proof_Context.add_fixes
        [(Binding.name "G", SOME GT, NoSyn), (Binding.name "H", SOME HT, NoSyn)] ctxt;
    in
      Concept_Type.define_instance ctxt
        {family = if family then SOME q else NONE, name = qb q n, define = true,
         concept = ([a], concept), params = [Free (g, GT), Free (h, HT)],
         where_ = map (apsnd (apfst path)) wh, premises = map (Syntax.read_term ctxt) prems,
         conditions = NONE} thy
      |> no_equalities thy
    end;
  fun def_params family qn concept types wh =
    def_params_marks family qn concept types (map (pair true) wh);
  fun def_sub qn concept GT = def_params false qn concept (GT, "'a set");
  fun error_of f thy = (f thy; "no error") handle ERROR msg => Protocol_Message.clean_output msg;
  (*the equalities that f gives to prove, as printed: the goals that a declaration leaves*)
  fun equalities_of f thy = (ignore (f thy); []) handle Equalities eqs => eqs;
  (*the text is the expected one; else it is shown*)
  fun check actual expected =
    if actual = expected then () else error ("Unexpected text:\n" ^ actual);
  (*the equalities are the expected ones; else they are shown*)
  fun expect_equalities actual expected =
    if actual = expected then () else error (cat_lines ("Unexpected equalities:" :: actual));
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

subsection \<open>others\<close>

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

text \<open>others = t that gives a leaf beside a clause on the major chain, every leaf being stored as
  it is read of t: x = t is kept for the proof obligation of x alone, and t is no source.
  Nothing is kept where others gives no leaf, where a value differs, where t is a source, or
  where t is of another type instance, though the leaf that others gives has its type (int.tw3)\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>tw\<close>, args = [a, ("'b", \<^sort>\<open>type\<close>)],
    parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>monoid\<close>),
    items = [field "x" \<^typ>\<open>'a\<close>, field "y" \<^typ>\<open>'b\<close>]} #> snd\<close>

setup \<open>fn thy =>
  let
    val (_, thy) = I.def_global ("int", "g6") ([I.intT], \<^type_name>\<open>group\<close>)
      [("monoid", "int.monoid"), ("others", "int.group")] thy;
    val (_, thy) = I.def_global ("int", "g7") ([I.intT], \<^type_name>\<open>group\<close>)
      [("monoid", "int.monoid"), ("inv", "uminus"), ("others", "int.group")] thy;
    val (_, thy) = I.def_global ("int", "g8") ([I.intT], \<^type_name>\<open>group\<close>)
      [("monoid", "int.monoid"), ("others", "int.g4")] thy;
    val (_, thy) = I.def_global ("int", "tw0") ([I.intT, I.intT], \<^type_name>\<open>tw\<close>)
      [("monoid", "int.monoid"), ("x", "0"), ("y", "0")] thy;
    val (_, thy) = I.def_global ("int", "tw1") ([I.intT, \<^typ>\<open>nat\<close>], \<^type_name>\<open>tw\<close>)
      [("monoid", "int.monoid"), ("x", "0"), ("y", "0")] thy;
    val (_, thy) = I.def_global ("int", "tw2") ([I.intT, \<^typ>\<open>nat\<close>], \<^type_name>\<open>tw\<close>)
      [("monoid", "int.monoid"), ("y", "0"), ("others", "int.tw1")] thy;
    val (_, thy) = I.def_global ("int", "tw3") ([I.intT, \<^typ>\<open>nat\<close>], \<^type_name>\<open>tw\<close>)
      [("monoid", "int.monoid"), ("y", "0"), ("others", "int.tw0")] thy;
  in thy end\<close>

ML \<open>
  val ctxt = \<^context>;
  fun whole s =
    Concept_Type.whole_equation ctxt (Syntax.read_term ctxt s) |> Option.map Thm.prop_of;
  val _ = \<^assert> (whole "int.g6" = SOME \<^prop>\<open>int.g6 = int.group\<close>);
  val _ =
    \<^assert> (map #path (#sources (the (Concept_Type.get_instance \<^theory> \<^const_name>\<open>int.g6\<close>))) =
      [[\<^const_name>\<open>group.monoid\<close>]]);
  val _ = \<^assert> (Thm.is_reflexive (Simplifier.rewrite ctxt \<^cterm>\<open>int.g6\<close>));
  val _ = \<^assert> (whole "int.tw2" = SOME \<^prop>\<open>int.tw2 = int.tw1\<close>);
  val _ = \<^assert> (forall (is_none o whole) ["int.g7", "int.g8", "cg.int", "int.tw3"]);
\<close>

text \<open>others = t of a concept below that of the instance, under a premise: t under the views
  to the type of the instance is the source of the whole instance\<close>

setup \<open>
  I.def_params false ("m", "of") \<^type_name>\<open>monoid\<close> ("'a group", "'a set")
    [("others", "group.sub G H")] ["concept (group.sub G H)"] #> snd\<close>

lemma "monoid.carrier (m.of G H) = H" by simp

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val [{path = [], term, ...}] = #sources (the (Concept_Type.get_instance thy \<^const_name>\<open>m.of\<close>));
  val _ =
    \<^assert> (term aconv Syntax.read_term ctxt "group.monoid (group.sub (G :: 'a group) H)");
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
  (*two values of a field not found the same: no complaint, the equality is left to prove (the
    section on the equalities to prove below)*)
  val _ =
    I.expect_equalities
      (I.equalities_of
        (I.def_global ("int", "m2") monoid
          [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0"), ("one", "1")]) thy)
      ["0 = 1"];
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

  (*whether a view has projection equations*)
  val _ = \<^assert> (not (Concept_Type.has_projection_equation thy \<^const_name>\<open>ordered_group.ord\<close>));
  val _ = \<^assert> (not (Concept_Type.has_projection_equation thy \<^const_name>\<open>group.monoid\<close>));
\<close>


subsection \<open>Clauses that are not transparent\<close>

text \<open>Instances given as a whole by a structure of their own type, aliases: ia and ib by others =
  int.og on a concept with a view of a field, the clause of ia not transparent, that of ib
  transparent; ic and id by others = int.group, likewise.  ig gives its part ord as int.order,
  and the leaf that the header of ordered_group maps there, by clauses that are not transparent;
  so does ij, whose part is ii.monoid, an instance no clause of which is transparent.  ih has one
  transparent clause\<close>

setup \<open>fn thy =>
  let
    val monoid = ([I.intT], \<^type_name>\<open>monoid\<close>);
    val group = ([I.intT], \<^type_name>\<open>group\<close>);
    val og = ([I.intT], \<^type_name>\<open>ordered_group\<close>);
    val (_, thy) = I.def_marks false ("ia", "og") og [(false, ("others", "int.og"))] thy;
    val (_, thy) = I.def_marks false ("ib", "og") og [(true, ("others", "int.og"))] thy;
    val (_, thy) = I.def_marks false ("ic", "group") group [(false, ("others", "int.group"))] thy;
    val (_, thy) = I.def_marks false ("id", "group") group [(true, ("others", "int.group"))] thy;
    val (_, thy) =
      I.def_marks false ("ig", "og") og
        (map (pair false)
          [("mult", "(+)"), ("one", "0"), ("inv", "uminus"), ("ord", "int.order"),
           ("norm", "\<lambda>x. nat \<bar>x\<bar>")]) thy;
    val (_, thy) =
      I.def_marks false ("ih", "monoid") monoid
        [(false, ("carrier", "UNIV")), (true, ("mult", "(+)")), (false, ("one", "0"))] thy;
    val (_, thy) =
      I.def_marks false ("ii", "monoid") monoid
        (map (pair false) [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0")]) thy;
    val (_, thy) =
      I.def_marks false ("ij", "group") group
        (map (pair false) [("monoid", "ii.monoid"), ("inv", "uminus")]) thy;
  in thy end\<close>

ML \<open>
structure U =
struct
  (*what the selector Simpset makes of a term in a context: by the flags, or with a request*)
  fun rewritten ctxt s =
    Thm.term_of (Thm.rhs_of
      (Concept_Type.selector_conv ctxt (Thm.cterm_of ctxt (Syntax.read_term ctxt s))));
  fun becomes_in ctxt s s' =
    let val t = rewritten ctxt s in
      if t aconv Syntax.read_term ctxt s' then ()
      else error ("The selector Simpset at " ^ quote s ^ ": " ^ Syntax.string_of_term ctxt t)
    end;
  fun stays_in ctxt s = becomes_in ctxt s s;
  fun request xs = Concept_Type.request_values (Concept_Type.Instances xs);
  (*one step at the head: the right side and where it comes from*)
  fun at_head ctxt s =
    Concept_Type.rewrite_at_head ctxt (Syntax.read_term ctxt s)
    |> Option.map (apfst (#2 o Logic.dest_equals o Logic.strip_imp_concl o Thm.prop_of));
  fun expect_at_head ctxt s expected =
    let val actual = at_head ctxt s in
      if actual = Option.map (apfst (Syntax.read_term ctxt)) expected then ()
      else error ("rewrite_at_head at " ^ quote s ^ ": " ^ \<^make_string> actual)
    end;
  (*the fields of named_fields, by their paths, each with whether it unfolds*)
  fun named_fields thy c =
    map (fn {path, unfolds, ...} => (space_implode "." path, unfolds))
      (Concept_Type.named_fields thy c);
  (*the proposition of field_equation for the field with this path*)
  fun field_equation thy c path =
    let val {field, ...} =
      the (find_first (fn {path = p, ...} => space_implode "." p = path)
        (Concept_Type.named_fields thy c))
    in Thm.prop_of (Concept_Type.field_equation thy c field) end;
end
\<close>

text \<open>An alias whose clause is not transparent stays whole: neither its views nor its fields
  move; where it is, every view goes to its source and every field is read there.  A request for
  the alias reads it as if its clause were transparent\<close>

ML \<open>
  val ctxt = \<^context>;
  val becomes = U.becomes_in ctxt and stays = U.stays_in ctxt;
  val _ = stays "ordered_group.group ia.og";
  val _ = stays "ordered_group.ord ia.og";
  val _ = stays "group.inv (ordered_group.group ia.og)";
  val _ = stays "order.le (ordered_group.ord ia.og)";
  val _ = stays "ordered_group.norm ia.og";
  val _ = becomes "ordered_group.group ib.og" "ordered_group.group int.og";
  val _ = becomes "ordered_group.ord ib.og" "int.order";
  val _ = becomes "group.inv (ordered_group.group ib.og)" "uminus :: int \<Rightarrow> int";
  val _ = becomes "order.le (ordered_group.ord ib.og)" "(\<le>) :: int \<Rightarrow> int \<Rightarrow> bool";
  val _ = stays "group.monoid ic.group";
  val _ = stays "group.inv ic.group";
  val _ = becomes "group.monoid id.group" "group.monoid int.group";
  val _ = becomes "group.inv id.group" "uminus :: int \<Rightarrow> int";
  val ia = U.request [\<^const_name>\<open>ia.og\<close>] ctxt;
  val _ = U.becomes_in ia "group.inv (ordered_group.group ia.og)" "uminus :: int \<Rightarrow> int";
  val _ = U.becomes_in ia "order.le (ordered_group.ord ia.og)" "(\<le>) :: int \<Rightarrow> int \<Rightarrow> bool";
  val _ = U.becomes_in (U.request [\<^const_name>\<open>ia.og\<close>] ctxt) "ordered_group.group ia.og"
    "ordered_group.group int.og";
  (*the equation of a view with the source, and that of the instance itself*)
  fun source s = Concept_Type.source_equation ctxt (Syntax.read_term ctxt s);
  val _ = \<^assert> (is_none (source "ordered_group.group ia.og"));
  val _ = \<^assert> (is_none (source "ordered_group.ord ia.og"));
  val _ = \<^assert> (is_some (source "ordered_group.group ib.og"));
  val _ =
    \<^assert> (Thm.prop_of (the (source "ia.og")) aconv \<^prop>\<open>ia.og = int.og\<close>);
  (*a request acts on the runs of the entries that it is handed to; the user's simp reads by the
    flags*)
  val _ =
    \<^assert> (Thm.is_reflexive
      (Simplifier.rewrite ia \<^cterm>\<open>group.inv (ordered_group.group ia.og)\<close>));
\<close>

text \<open>A part that a clause gives goes to its source in any case, and a leaf whose value is the
  same leaf read on that source unfolds: the header of ordered_group maps the carrier of ord to
  that of the group, so both are the carrier of int.order.  A leaf that a clause that is not
  transparent writes stays\<close>

ML \<open>
  val ctxt = \<^context>;
  val becomes = U.becomes_in ctxt and stays = U.stays_in ctxt;
  val _ = becomes "ordered_group.ord ig.og" "int.order";
  val _ = becomes "order.le (ordered_group.ord ig.og)" "(\<le>) :: int \<Rightarrow> int \<Rightarrow> bool";
  val _ = becomes "order.carrier (ordered_group.ord ig.og)" "UNIV :: int set";
  val _ = becomes "monoid.carrier (group.monoid (ordered_group.group ig.og))" "UNIV :: int set";
  val _ = stays "group.inv (ordered_group.group ig.og)";
  val _ = stays "ordered_group.norm ig.og";
  (*through a part to a structure no leaf of which unfolds*)
  val _ = becomes "group.monoid ij.group" "ii.monoid";
  val _ = becomes "monoid.carrier (group.monoid ij.group)" "monoid.carrier ii.monoid";
  val _ =
    U.expect_at_head ctxt "monoid.carrier (group.monoid ij.group)"
      (SOME ("monoid.carrier ii.monoid",
        Concept_Type.Comes_From_Clause (\<^const_name>\<open>ij.group\<close>, Position.none)));
  (*a leaf whose clause is transparent beside two whose clauses are not*)
  val _ = becomes "monoid.mult ih.monoid" "(+) :: int \<Rightarrow> int \<Rightarrow> int";
  val _ = stays "monoid.one ih.monoid";
  val _ = stays "monoid.carrier ih.monoid";
\<close>

text \<open>What the user's simp rewrites on an instance by its declaration (zone E's question): a leaf
  that unfolds, or a source that it uses; and the flags as the instance has them\<close>

ML \<open>
  val thy = \<^theory>;
  val rewritten = Concept_Type.rewritten_by_simp thy;
  val _ =
    \<^assert> (map rewritten
      [\<^const_name>\<open>ia.og\<close>, \<^const_name>\<open>ib.og\<close>, \<^const_name>\<open>ic.group\<close>,
       \<^const_name>\<open>id.group\<close>, \<^const_name>\<open>ig.og\<close>, \<^const_name>\<open>ih.monoid\<close>,
       \<^const_name>\<open>ii.monoid\<close>, \<^const_name>\<open>ij.group\<close>, \<^const_name>\<open>int.group\<close>] =
      [false, true, false, true, true, true, false, true, true]);
  val _ = \<^assert> (not (rewritten \<^const_name>\<open>plus\<close>));
  val _ =
    \<^assert> (#unfolds (the (Concept_Type.get_instance thy \<^const_name>\<open>ih.monoid\<close>)) =
      [false, true, false]);
\<close>

text \<open>The leaves that have a name, each with whether it unfolds, and their equations: every leaf of
  an alias, whose view sources are those of its clause; not the leaves below a part, here ig's
  order; the right side as the declaration stores it\<close>

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (U.named_fields thy \<^const_name>\<open>ia.og\<close> =
      [("carrier", false), ("mult", false), ("one", false), ("inv", false), ("ord.le", false),
       ("norm", false)]);
  val _ =
    \<^assert> (U.named_fields thy \<^const_name>\<open>ig.og\<close> =
      [("carrier", true), ("mult", false), ("one", false), ("inv", false), ("norm", false)]);
  val _ =
    \<^assert> (U.named_fields thy \<^const_name>\<open>ij.group\<close> = [("inv", false)]);
  fun prop s = Logic.varify_global (Syntax.read_prop \<^context> s);
  val _ =
    \<^assert> (U.field_equation thy \<^const_name>\<open>ia.og\<close> "inv" aconv
      prop "group.inv (ordered_group.group ia.og) = group.inv (ordered_group.group int.og)");
  val _ =
    \<^assert> (U.field_equation thy \<^const_name>\<open>ia.og\<close> "ord.le" aconv
      prop "order.le (ordered_group.ord ia.og) = order.le (ordered_group.ord int.og)");
  val _ =
    \<^assert> (U.field_equation thy \<^const_name>\<open>ig.og\<close> "carrier" aconv
      prop "monoid.carrier (group.monoid (ordered_group.group ig.og)) = order.carrier int.order");
  val _ =
    \<^assert> (U.field_equation thy \<^const_name>\<open>ih.monoid\<close> "one" aconv
      prop "monoid.one ih.monoid = (0 :: int)");
\<close>

text \<open>A refinement given as its major parent by a clause group = t, an alias: cgu.of by a clause
  that is not transparent, cgm.of by one that is.  No leaf of cgu.of unfolds and simp does not
  use its source, also where its premise concept G holds; the equation of the instance with its
  source is there all the same\<close>

setup \<open>fn thy =>
  let
    fun def mark q =
      I.def_params_marks false (q, "of") "Type_Layer_Test.comm_group" ("'a group", "'a set")
        [(mark, ("group", "G"))] [];
    val (_, thy) = def false "cgu" thy;
    val (_, thy) = def true "cgm" thy;
  in thy end\<close>

ML \<open>
  val ctxt = \<^context>;
  val thy = \<^theory>;
  val becomes = U.becomes_in ctxt and stays = U.stays_in ctxt;
  val _ = stays "group.inv (cgu.of (G :: 'a group) H)";
  val _ = stays "group.monoid (cgu.of (G :: 'a group) H)";
  val _ = becomes "group.inv (cgm.of (G :: 'a group) H)" "group.inv (G :: 'a group)";
  val _ = stays "group.monoid (cgm.of (G :: 'a group) H)";
  val prem = Thm.assume (Thm.cterm_of ctxt (Syntax.read_prop ctxt "concept (G :: 'a group)"));
  val ctxt_G = Simplifier.add_prems [prem] (Variable.declare_term (Thm.prop_of prem) ctxt);
  val _ = U.stays_in ctxt_G "group.monoid (cgu.of (G :: 'a group) H)";
  val _ =
    U.becomes_in ctxt_G "group.monoid (cgm.of (G :: 'a group) H)" "group.monoid (G :: 'a group)";
  val cgu = the (Concept_Type.get_instance thy \<^const_name>\<open>cgu.of\<close>);
  val _ = \<^assert> (#unfolds cgu = [false, false, false, false]);
  val _ = \<^assert> (map (fn {path, in_simp, ...} => (path, in_simp)) (#sources cgu) = [([], false)]);
  val _ =
    \<^assert> (map (Concept_Type.rewritten_by_simp thy)
      [\<^const_name>\<open>cgu.of\<close>, \<^const_name>\<open>cgm.of\<close>] = [false, true]);
  val _ =
    \<^assert> (U.named_fields thy \<^const_name>\<open>cgu.of\<close> =
      [("carrier", false), ("mult", false), ("one", false), ("inv", false)]);
  fun source s = Concept_Type.source_equation ctxt (Syntax.read_term ctxt s);
  val _ =
    \<^assert> (Thm.prop_of (the (source "cgu.of (G :: 'a group) H")) aconv
      Syntax.read_prop ctxt "concept G \<Longrightarrow> cgu.of (G :: 'a group) H = G");
\<close>

text \<open>others = t recognised as a part, beside clauses that give the rest, none of them
  transparent: ip.og is no alias.  Its group goes to int.group and every leaf below it unfolds,
  as does the order; norm, which a clause writes, stays, and alone has a name\<close>

setup \<open>
  I.def_marks false ("ip", "og") ([I.intT], \<^type_name>\<open>ordered_group\<close>)
    (map (pair false)
      [("others", "int.group"), ("ord", "int.order"), ("norm", "\<lambda>x. nat \<bar>x\<bar>")])
  #> snd\<close>

ML \<open>
  val ctxt = \<^context>;
  val thy = \<^theory>;
  val becomes = U.becomes_in ctxt and stays = U.stays_in ctxt;
  val _ = becomes "ordered_group.group ip.og" "int.group";
  val _ = becomes "group.inv (ordered_group.group ip.og)" "uminus :: int \<Rightarrow> int";
  val _ =
    U.expect_at_head ctxt "group.inv (ordered_group.group ip.og)"
      (SOME ("group.inv int.group",
        Concept_Type.Comes_From_Clause (\<^const_name>\<open>ip.og\<close>, Position.none)));
  val _ = becomes "order.le (ordered_group.ord ip.og)" "(\<le>) :: int \<Rightarrow> int \<Rightarrow> bool";
  val _ = stays "ordered_group.norm ip.og";
  val ip = the (Concept_Type.get_instance thy \<^const_name>\<open>ip.og\<close>);
  val _ = \<^assert> (#unfolds ip = [true, true, true, true, true, false]);
  val _ =
    \<^assert> (map (fn {path, in_simp, ...} => (path, in_simp)) (#sources ip) =
      [([\<^const_name>\<open>ordered_group.ord\<close>], true), ([\<^const_name>\<open>ordered_group.group\<close>], true)]);
  val _ = \<^assert> (U.named_fields thy \<^const_name>\<open>ip.og\<close> = [("norm", false)]);
  val _ = \<^assert> (Concept_Type.rewritten_by_simp thy \<^const_name>\<open>ip.og\<close>);
\<close>

text \<open>A request acts on the run that it is handed to only.  Within that run, a selector Simpset
  that runs again from a procedure of it, here on rk _, and the closing of a condition read by the
  flags\<close>

consts rk :: "int \<Rightarrow> int"

ML \<open>val nested_reads = Unsynchronized.ref ([]: term list)\<close>

simproc_setup passive nested_reads ("rk x") =
  \<open>K (fn ctxt => fn _ =>
    let
      val ct = \<^cterm>\<open>group.inv (ordered_group.group ia.og)\<close>;
      val closing = Concept_Type.closing_simpset ctxt (Concept_Type.contextual_simpset ctxt);
    in
      nested_reads :=
        map (Thm.term_of o Thm.rhs_of)
          [Concept_Type.selector_conv ctxt ct,
           the (Concept_Type.closing_rewrite ctxt closing ct)];
      NONE
    end)\<close>

ML \<open>
  val ctxt =
    Context.proof_map
      (Concept_Type.map_selector_simpset (Simplifier.add_proc \<^simproc>\<open>nested_reads\<close>))
      \<^context>;
  val _ =
    U.becomes_in (U.request [\<^const_name>\<open>ia.og\<close>] ctxt)
      "rk (group.inv (ordered_group.group ia.og) x)" "rk (- x)";
  val _ =
    \<^assert> (! nested_reads =
      replicate 2 \<^term>\<open>group.inv (ordered_group.group ia.og)\<close>);
\<close>

text \<open>The attribute concept_selector reads by the flags: a leaf that does not unfold has no
  equation, nor has a view of an alias whose clause is not transparent; the alias itself has its
  source\<close>

ML \<open>
  val ctxt = \<^context>;
  fun named s =
    (Sledgehammer_Util.thms_of_name ctxt ("[[concept_selector \"" ^ s ^ "\"]]"); "no error")
    handle ERROR msg => Protocol_Message.clean_output msg;
  val _ = I.check (named "group.inv ic.group") "No selector equation for \"group.inv ic.group\"";
  val _ =
    I.check (named "ordered_group.group ia.og")
      "No selector equation for \"ordered_group.group ia.og\"";
  val _ = I.check (named "ia.og") "no error";
  val _ = I.check (named "monoid.mult ih.monoid") "no error";
\<close>

text \<open>The trigger hands no equation of a leaf that does not unfold where it has no name.  Once
  the facts x.f are there, as zone C will make them, it hands such an equation by its name, and
  an equation of a leaf that unfolds by its name where the theorem is the same\<close>

ML \<open>
  val ctxt = \<^context>;
  val goal = Syntax.read_prop ctxt "\<forall>x. group.inv (ordered_group.group ia.og) x = x";
  val inv_ia =
    Logic.varify_global
      (Syntax.read_prop ctxt
        "group.inv (ordered_group.group ia.og) = group.inv (ordered_group.group int.og)");
  val _ = \<^assert> (not (exists (fn (_, p) => p aconv inv_ia) (offered ctxt goal)));
\<close>

setup \<open>fn thy =>
  let
    (*x.f for the leaf of the instance c with the path f, the qualifiers mandatory*)
    fun binding c path =
      let val (qualifiers, base) = split_last (tl (Long_Name.explode c) @ path)
      in fold_rev (Binding.qualify true) qualifiers (Binding.name base) end;
    fun facts c thy =
      fold (fn {field, path, ...} =>
          Global_Theory.add_thms_dynamic (binding c path,
            fn context => [Concept_Type.field_equation (Context.theory_of context) c field]))
        (Concept_Type.named_fields thy c) thy;
  in thy |> facts \<^const_name>\<open>ia.og\<close> |> facts \<^const_name>\<open>ih.monoid\<close> end\<close>

ML \<open>
  val ctxt = \<^context>;
  val _ = \<^assert> (map Thm.prop_of @{thms ia.og.inv} = [inv_ia]);
  fun offered_as name prop goal =
    exists (fn (name', prop') => name' = name andalso prop' aconv prop) (offered ctxt goal);
  val _ = \<^assert> (offered_as "ia.og.inv" inv_ia goal);
  val _ =
    \<^assert> (offered_as "ih.monoid.mult" \<^prop>\<open>monoid.mult ih.monoid = (+)\<close>
      (Syntax.read_prop ctxt "\<forall>x y. monoid.mult ih.monoid x y = y"));
\<close>

subsection \<open>The equations that sources store\<close>

text \<open>an instance whose hidden field becomes True on an argument; one whose source lies below
  a view with a qualifier and has a hidden field that does not become True there, the instance
  having the implication to it; one that keeps others = t as whole\<close>

setup \<open>
  I.def_params false ("og", "cond") \<^type_name>\<open>ordered_group\<close> ("'a group", "bool")
    [("group", "G"), ("ord.le", "\<lambda>x y. x = y"), ("norm", "\<lambda>x. 0")] ["H"]
  #> snd\<close>

setup \<open>
  I.def_params false ("oc", "u") \<^type_name>\<open>order\<close> ("'a set", "bool")
    [("carrier", "G"), ("le", "\<lambda>x y. x = y")] ["H", "H"]
  #> snd
  #> I.def_params false ("oc", "c") \<^type_name>\<open>ordered_group\<close> ("'a set", "bool")
    [("ord", "oc.u G H"), ("mult", "\<lambda>x y. x"), ("one", "undefined"), ("inv", "\<lambda>x. x"),
     ("norm", "\<lambda>x. 0")] ["H"]
  #> snd\<close>

setup \<open>fn thy =>
  let
    val ctxt = Proof_Context.init_global thy;
    val concept_eqs =
      map (#concept_eq o the o Concept_Type.get_instance thy)
        [\<^const_name>\<open>oc.c\<close>, \<^const_name>\<open>oc.u\<close>];
    val implication =
      Goal.prove ctxt ["G", "H"] []
        (Syntax.read_prop ctxt "concept (oc.c (G :: 'a set) H) \<Longrightarrow> concept (oc.u G H)")
        (fn {context, ...} => asm_full_simp_tac (Simplifier.add_simps concept_eqs context) 1);
  in Concept_Type.add_implication \<^const_name>\<open>oc.c\<close> implication thy end\<close>

setup \<open>
  I.def_params false ("grp", "wh") \<^type_name>\<open>group\<close> ("'a group", "bool")
    [("monoid", "group.monoid G"), ("others", "G")] ["H"]
  #> snd\<close>

text \<open>A source stores its equation as at_source_fixed gives it on the instance on its
  parameters, with the implication of the instance where add_implication gave one, and
  source_equation instantiates it.  In a context that assumes implications, at_source_fixed
  makes each source equation that has a premise, and one that no source uses changes none: the
  two contexts give the same equations.  Where a parameter is an instance whose hidden field is
  True, the premise of the source goes.  The stored equation has more premises, or other ones,
  where the hidden field of the instance becomes True, so that the implication gives the premise
  of a source below a view with a qualifier, and where the term below the views of major
  parents, a parameter, becomes a term under such views.  So has the equation of others = t that
  the record keeps\<close>

ML \<open>
  val ctxt = \<^context>;
  val fixed =
    Concept_Type.assume_implications
      [\<^prop>\<open>concept int.group \<Longrightarrow> concept int.group\<close>] ctxt;
  fun props f ctxt' t = Option.map (fn th => (Thm.prop_of th, Thm.hyps_of th)) (f ctxt' t);
  fun same f t = props f ctxt t = props f fixed t;
  fun expect_of f s prop =
    let val t = Syntax.read_term ctxt s and p = Syntax.read_prop ctxt prop in
      \<^assert> (props f ctxt t = SOME (p, []) andalso same f t andalso
        same f (Logic.varify_global t))
    end;
  val expect = expect_of Concept_Type.source_equation;
  val _ =
    expect "ordered_group.group (og.triv int.group H)"
      "ordered_group.group (og.triv int.group H) = int.group";
  val _ =
    expect "ordered_group.group (og.cond (G :: 'a group) H)"
      ("concept (og.cond (G :: 'a group) H) \<Longrightarrow> concept G \<Longrightarrow> " ^
        "ordered_group.group (og.cond G H) = G");
  val _ =
    expect "ordered_group.group (og.cond (G :: 'a group) True)"
      "concept (G :: 'a group) \<Longrightarrow> ordered_group.group (og.cond G True) = G";
  val _ =
    expect "ordered_group.group (og.cond int.group True)"
      "ordered_group.group (og.cond int.group True) = int.group";
  val _ =
    expect "ordered_group.group (og.triv (ordered_group.group (X :: 'a ordered_group)) H)"
      ("concept (X :: 'a ordered_group) \<Longrightarrow> " ^
        "ordered_group.group (og.triv (ordered_group.group X) H) = ordered_group.group X");
  val _ =
    expect "ordered_group.ord (oc.c (G :: 'a set) H)"
      "concept (oc.u (G :: 'a set) H) \<Longrightarrow> ordered_group.ord (oc.c G H) = oc.u G H";
  val _ =
    expect "ordered_group.ord (oc.c (G :: 'a set) True)"
      "ordered_group.ord (oc.c (G :: 'a set) True) = oc.u G True";
  val expect_whole = expect_of Concept_Type.whole_equation;
  val _ =
    expect_whole "grp.wh (G :: 'a group) H"
      "concept (grp.wh (G :: 'a group) H) \<Longrightarrow> concept G \<Longrightarrow> grp.wh G H = G";
  val _ =
    expect_whole "grp.wh (G :: 'a group) True"
      "concept (G :: 'a group) \<Longrightarrow> grp.wh G True = G";
  val _ = expect_whole "grp.wh int.group True" "grp.wh int.group True = int.group";
\<close>

text \<open>every stored source that source_equation gives, by the left side of its equation, and
  the equation of others = t that the record keeps: on schematic parameters, and with each
  parameter of a concept type an instance without parameters whose hidden field is True, the
  first that fits\<close>

ML \<open>
  val thy = \<^theory>;
  val instances = Concept_Type.instances thy;
  val lhs = #1 o HOLogic.dest_eq o HOLogic.dest_Trueprop o Thm.concl_of;
  val ground =
    instances
    |> filter (fn {params, constraint, ...}: Concept_Type.instance =>
      null params andalso constraint = \<^Const>\<open>True\<close>)
    |> map #const;
  fun at_ground t =
    let
      fun pick (v as (_, T)) (tyenv, pairs) =
        let
          fun fits k =
            SOME (Sign.typ_match thy (T, fastype_of k) tyenv, k) handle Type.TYPE_MATCH => NONE;
        in
          (case get_first fits ground of
            SOME (tyenv', k) => (tyenv', (v, k) :: pairs)
          | NONE => (tyenv, pairs))
        end;
      val (tyenv, pairs) = fold pick (Term.add_vars t []) (Vartab.empty, []);
      val inst = map (fn ((xi, T), k) => (Var (xi, Envir.subst_type tyenv T), k)) pairs;
    in
      if null pairs then NONE
      else SOME (Term.subst_atomic inst (Envir.subst_term_types tyenv t))
    end;
  val sources = maps #sources instances;
  val stored =
    filter (fn {path, in_simp, ...}: Concept_Type.source => null path orelse in_simp) sources;
  val _ =
    \<^assert> (stored |> forall (fn {equation, ...}: Concept_Type.source =>
      props Concept_Type.source_equation fixed (lhs equation) =
        SOME (Thm.prop_of equation, []) andalso
      same Concept_Type.source_equation (lhs equation)));
  val grounded =
    stored |> map_filter (fn {equation, ...}: Concept_Type.source =>
      Option.map (pair equation) (at_ground (lhs equation)));
  val _ = \<^assert> (forall (same Concept_Type.source_equation o #2) grounded);
  (*the premise of the source goes*)
  val _ =
    \<^assert> (grounded |> exists (fn (equation, t) =>
      Thm.nprems_of (the (Concept_Type.source_equation ctxt t)) < Thm.nprems_of equation));
  val wholes =
    instances |> map (fn {const, params, ...}: Concept_Type.instance =>
      Logic.varify_global (list_comb (const, params)));
  val _ =
    \<^assert> (exists (is_some o Concept_Type.whole_equation ctxt) wholes andalso
      forall (same Concept_Type.whole_equation) (wholes @ map_filter at_ground wholes));
\<close>

subsection \<open>Values not found the same: the equalities to prove\<close>

text \<open>A value given to a field that is not found the same as the one stored is no error:
  define_instance gives the equality stored = given (CONCEPT_DESIGN_C_INSTANCE.md 5), each side
  as compared where the selector Simpset changes it by more than beta-eta, else as it stands, both
  as they stand where the steps do not suffice; the fields in their order, for one field the
  clauses in theirs, aconv duplicates once, each with the values it stands for: the field, and
  the clause of each value by its number in where_, others counted, with the route to the field
  through it.  define makes the instance with theorems of them, proved where the conditions are
  assumed; each counts as a value agreed under the conditions\<close>

ML \<open>
structure EQ =
struct
  (*step one of an instance q.n of a concept on the parameters fixes under the premises, outside
    any family or a member of the family q, each clause transparent; where conditional, compared
    again in a context that assumes the one premise, as concept_instance assumes a condition.
    With the context that the equalities are proved in*)
  fun start conditional family define (q, n) concept fixes wh prems thy =
    let
      val ctxt0 = Proof_Context.init_global thy |> Variable.declare_typ I.a;
      val (_, ctxt) =
        Proof_Context.add_fixes
          (map (fn (x, T) => (Binding.name x, SOME (Syntax.read_typ ctxt0 T), NoSyn)) fixes) ctxt0;
      val premises = map (Syntax.read_term ctxt) prems;
      val (_, assumed) =
        Proof_Context.add_assms Assumption.assume_export
          [((Binding.empty, []), map (rpair [] o HOLogic.mk_Trueprop) premises)] ctxt;
      val {equalities, define} =
        Concept_Type.define_instance ctxt
          {family = if family then SOME q else NONE, name = I.qb q n, define = define,
           concept = concept, params = map (Syntax.read_term ctxt o #1) fixes,
           where_ = map (pair true o apfst I.path) wh, premises = premises,
           conditions =
            if conditional then
              SOME {assumed = SOME assumed, given = fn eq => fn cx => [@{thm iffD1} OF [eq, cx]]}
            else NONE} thy;
    in (equalities, define, if conditional then assumed else ctxt) end;
  (*the equalities read in the context of step one*)
  fun expect (equalities: Concept_Type.equality list, _, ctxt) props =
    \<^assert> (eq_list (op aconv) (map #prop equalities, map (Syntax.read_prop ctxt) props));
  (*the values that each equality stands for*)
  fun expect_about (equalities: Concept_Type.equality list, _, _) abouts =
    \<^assert> (map #about equalities = abouts);
  (*a value compared at the field of this path: the clause of the stored one, none where it is
    taken over, and that of the given one, each by its number with the route through it*)
  fun value_at path stored given =
    let fun clause_route (i, route) = {clause = i, route = space_explode "." route} in
      {path = space_explode "." path, stored = Option.map clause_route stored,
       given = clause_route given}
    end;
  (*define with each equality proved by tac in that context*)
  fun finish tac (equalities: Concept_Type.equality list, define, ctxt) =
    define (map (fn {prop, ...} => Goal.prove ctxt [] [] prop (tac o #context)) equalities);
  fun auto ctxt = Clasimp.auto_tac (Simplifier.add_simps @{thms fun_eq_iff add.commute} ctxt);
  val monoid = ([I.intT], \<^type_name>\<open>monoid\<close>);
end
\<close>

text \<open>several values of a field: the stored one as rewritten where the selector Simpset reads it
  (eqw.m), the given one as it stands where only eta changes it (eqw.e); the fields before the
  clauses; the same equality once; none for a value written twice\<close>

setup \<open>fn thy =>
  let
    fun monoid n wh = EQ.start false false true ("eqw", n) EQ.monoid [] wh [] thy;
    val step =
      monoid "m"
        [("carrier", "UNIV"), ("mult", "monoid.mult int.monoid"), ("one", "0"),
         ("mult", "\<lambda>x y. y + x"), ("carrier", "{x. True}"), ("carrier", "{x. True}")];
    val _ = EQ.expect step ["UNIV = {x :: int. True}", "(+) = (\<lambda>x y :: int. y + x)"];
    val _ =
      EQ.expect_about step
        [[EQ.value_at "carrier" (SOME (0, "carrier")) (4, "carrier"),
          EQ.value_at "carrier" (SOME (0, "carrier")) (5, "carrier")],
         [EQ.value_at "mult" (SOME (1, "mult")) (3, "mult")]];
    val _ =
      EQ.expect (monoid "n" [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0"), ("one", "0")]) [];
  in #2 (EQ.finish EQ.auto step thy) end\<close>

setup \<open>fn thy =>
  let
    val step =
      EQ.start false false true ("eqw", "e") EQ.monoid []
        [("carrier", "UNIV"), ("mult", "\<lambda>x y. y + x"), ("one", "0"),
         ("mult", "\<lambda>x y. x + y")] [] thy;
    val _ = EQ.expect step ["(\<lambda>x y :: int. y + x) = (\<lambda>x y. x + y)"];
  in #2 (EQ.finish EQ.auto step thy) end\<close>

lemma "monoid.carrier eqw.m = UNIV" by simp
lemma "monoid.mult eqw.m = (+)" by simp
lemma "monoid.mult eqw.e x y = y + x" by simp

text \<open>the number of a clause in where_ counts others = t\<close>

setup \<open>fn thy =>
  let
    val step =
      EQ.start false false true ("eqw", "o") EQ.monoid []
        [("others", "eqw.m"), ("carrier", "UNIV"), ("carrier", "{x. True}")] [] thy;
    val _ = EQ.expect step ["UNIV = {x :: int. True}"];
    val _ = EQ.expect_about step [[EQ.value_at "carrier" (SOME (1, "carrier")) (2, "carrier")]];
  in thy end\<close>

text \<open>two values that the steps do not suffice to compare: as they stand\<close>

setup \<open>fn thy =>
  let
    val endless_set = "{x. \<forall>a f h. (\<forall>y. f y = h (f (Suc y))) \<longrightarrow> f a < (x :: int)}";
    val step =
      EQ.start false false true ("equ", "m") EQ.monoid []
        [("carrier", endless_set), ("mult", "(+)"), ("one", "0"),
         ("carrier", endless_set ^ " \<inter> UNIV")] [] thy;
    val _ = EQ.expect step [endless_set ^ " = " ^ endless_set ^ " \<inter> UNIV"];
  in
    #2 (EQ.finish (fn ctxt => resolve_tac ctxt @{thms Int_UNIV_right [symmetric]} 1) step thy)
  end\<close>

text \<open>a value of the member that the instance continues: without define, the member comes back
  and the theory is not changed; with define, the instance takes the value over\<close>

setup \<open>
  I.def true ("eqf", "monoid") EQ.monoid [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0")]
  #> snd\<close>

setup \<open>fn thy =>
  let
    val group = ([I.intT], \<^type_name>\<open>group\<close>);
    val step =
      EQ.start false true false ("eqf", "monoid2") EQ.monoid [] [("carrier", "{x. True}")] [] thy;
    val _ = EQ.expect step ["UNIV = {x :: int. True}"];
    val _ = EQ.expect_about step [[EQ.value_at "carrier" NONE (0, "carrier")]];
    val ({instance = {name, ...}, term}, thy') = EQ.finish EQ.auto step thy;
    val _ = \<^assert> (name = \<^const_name>\<open>eqf.monoid\<close> andalso term aconv \<^term>\<open>eqf.monoid\<close>);
    val _ = \<^assert> (length (Concept_Type.instances thy') = length (Concept_Type.instances thy));
    val step =
      EQ.start false true true ("eqf", "group") group []
        [("carrier", "{x. True}"), ("inv", "uminus")] [] thy;
    val _ = EQ.expect step ["UNIV = {x :: int. True}"];
  in #2 (EQ.finish EQ.auto step thy) end\<close>

lemma "group.monoid eqf.group = eqf.monoid" by simp
lemma "monoid.carrier (group.monoid eqf.group) = UNIV" by simp

text \<open>a value stored from the clause walking the major chain: its route runs through the clause\<close>

setup \<open>fn thy =>
  let
    val step =
      EQ.start false false true ("eqw", "g") ([I.intT], \<^type_name>\<open>group\<close>) []
        [("monoid", "eqf.monoid"), ("carrier", "{x. True}"), ("inv", "uminus")] [] thy;
    val _ = EQ.expect step ["UNIV = {x :: int. True}"];
    val _ =
      EQ.expect_about step [[EQ.value_at "carrier" (SOME (0, "monoid.carrier")) (1, "carrier")]];
  in thy end\<close>

text \<open>A source that rests on an equality proved has the premise concept x, none where the
  hidden field of x is True (eqo.a), also where nothing is assumed and the proof uses nothing
  (eqo.b).  Under the conditions (eqo.c), the hypothesis of the theorem becomes concept x.
  Without such an equality, the equation at ord has concept H alone (og.r in the section on
  sources)\<close>

setup \<open>fn thy =>
  let
    val og = ([I.a], \<^type_name>\<open>ordered_group\<close>);
    val fixes = [("G", "'a group"), ("H", "'a order")];
    val clauses =
      [("carrier", "order.carrier H \<union> order.carrier H"),
       ("mult", "monoid.mult (group.monoid G)"), ("one", "monoid.one (group.monoid G)"),
       ("inv", "group.inv G"), ("ord", "H"), ("norm", "\<lambda>x. 0")];
    fun unconditional n prems thy =
      let val step = EQ.start false false true ("eqo", n) og fixes clauses prems thy in
        EQ.expect step ["order.carrier H \<union> order.carrier H = order.carrier H"];
        #2 (EQ.finish (fn ctxt => asm_full_simp_tac ctxt 1) step thy)
      end;
    fun by_premise ctxt =
      Method.insert_tac ctxt (Assumption.all_prems_of ctxt) 1 THEN asm_full_simp_tac ctxt 1;
    fun conditional thy =
      let
        val step =
          EQ.start true false true ("eqo", "c") og fixes
            [("group", "G"), ("ord", "H"), ("norm", "\<lambda>x. 0")]
            ["order.carrier H = monoid.carrier (group.monoid G)"] thy;
      in
        EQ.expect step ["monoid.carrier (group.monoid G) = order.carrier H"];
        #2 (EQ.finish by_premise step thy)
      end;
  in
    thy
    |> unconditional "a" []
    |> unconditional "b" ["finite (order.carrier H)"]
    |> conditional
  end\<close>

ML \<open>
  val ctxt = \<^context>;
  (*the equation stored for the source at ord, and the one that source_equation gives*)
  fun at_ord n =
    let
      val thy = Proof_Context.theory_of ctxt;
      val {sources, ...} = the (Concept_Type.get_instance thy (Sign.full_name thy (I.qb "eqo" n)));
      val stored =
        the_single (filter (fn {path, ...} => path = [\<^const_name>\<open>ordered_group.ord\<close>]) sources);
      val nx = Syntax.read_term ctxt ("ordered_group.ord (eqo." ^ n ^ " (G :: 'a group) H)");
    in
      (Thm.prop_of (#equation stored), Thm.prop_of (the (Concept_Type.source_equation ctxt nx)))
    end;
  fun expect n prop =
    let val (stored, at) = at_ord n in
      \<^assert> (stored aconv Logic.varify_global (Syntax.read_prop ctxt prop) andalso
        at aconv Syntax.read_prop ctxt prop)
    end;
  val _ = expect "a" "concept (H :: 'a order) \<Longrightarrow> ordered_group.ord (eqo.a (G :: 'a group) H) = H";
  val _ =
    expect "b"
      ("concept (eqo.b (G :: 'a group) H) \<Longrightarrow> concept (H :: 'a order) \<Longrightarrow> " ^
        "ordered_group.ord (eqo.b G H) = H");
  val _ =
    expect "c"
      ("concept (eqo.c (G :: 'a group) H) \<Longrightarrow> concept (H :: 'a order) \<Longrightarrow> " ^
        "ordered_group.ord (eqo.c G H) = H");
\<close>

end
