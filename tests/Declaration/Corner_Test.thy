theory Corner_Test
  imports Selector_Handler_Test
begin

text \<open>What the selector simproc reads in the corners: an anonymous leaf that several views
  hold; single equations of the simproc, not what rewriting to the end gives.  What this theory
  reads through C.step and C.value runs under a time limit of 60 s, so that a reading without
  end is an error.\<close>

ML \<open>
structure C =
struct
  (*the two sides read together, so that their types agree*)
  fun sides ctxt (s, expected) =
    HOLogic.dest_eq (Syntax.read_term ctxt ("(" ^ s ^ ") = (" ^ expected ^ ")"));
  fun check what ctxt (s, expected) actual =
    let val (_, u) = sides ctxt (s, expected) in
      if A.shows_internal actual then error ("an internal constant in " ^ what ^ " " ^ quote s)
      else if Envir.eta_contract actual aconv Envir.eta_contract u then ()
      else
        error (what ^ " " ^ quote s ^ " is " ^ quote (Syntax.string_of_term ctxt actual) ^
          ", expected " ^ quote expected)
    end;
  (*a reading that does not end becomes an error*)
  fun limited f = Timeout.apply (seconds 60.0) f;
  (*rewritten to the end*)
  fun value ctxt (c as (s, _)) =
    check "the value of" ctxt c (limited (A.rewritten ctxt) (#1 (sides ctxt c)));
  (*the one equation of the simproc for the term; the term itself where it gives none*)
  fun step ctxt (c as (s, _)) =
    let val t = #1 (sides ctxt c) in
      check "the equation of" ctxt c
        (case limited (Concept_Type.selector_equation ctxt) t of
          SOME th => #2 (HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of th)))
        | NONE => t)
    end;
end
\<close>


section \<open>an anonymous leaf that several views hold\<close>

text \<open>og3: ord stores the leaf le; ord2 takes it from ord, so both hold it; ord3 is given the
  read through ord2, which is not the read through the first view holding the leaf: it is a
  read of the leaf all the same, so ord3 holds it too, and reads it in one step\<close>
setup \<open>
  let
    val A = \<^typ>\<open>'a\<close>;
    (*the type layer alone reads no inherited name: written as the term that zone D's table
      gives*)
    fun order q wh =
      Concept_Type.View {qualifier = Binding.name q, parent = ([A], \<^type_name>\<open>order\<close>),
        where_ =
          map (apfst I.path)
            (("carrier", "monoid.carrier (group.monoid (og3.group \<S>))") :: wh)};
  in
    Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>og3\<close>, args = [a],
      parent = SOME ([A], \<^type_name>\<open>group\<close>),
      items =
       [order "ord" [], order "ord2" [("le", "order.le ord")],
        order "ord3" [("le", "order.le ord2")]]} #> snd
  end\<close>
ML \<open>
  val ctxt = \<^context>;
  val _ = List.app (C.step ctxt)
   [("order.le (og3.ord X)", "order.le (og3.ord X)"),
    ("order.le (og3.ord2 X)", "order.le (og3.ord X)"),
    ("order.le (og3.ord3 X)", "order.le (og3.ord X)"),
    ("order.carrier (og3.ord3 X)", "monoid.carrier (group.monoid (og3.group X))")];
  val _ = List.app (C.value ctxt)
   [("order.le (og3.ord3 X)", "order.le (og3.ord X)")];
\<close>

lemma
  "concept x \<Longrightarrow> concept y \<Longrightarrow>
    monoid.carrier (group.monoid (og3.group x)) = monoid.carrier (group.monoid (og3.group y)) \<Longrightarrow>
    monoid.mult (group.monoid (og3.group x)) = monoid.mult (group.monoid (og3.group y)) \<Longrightarrow>
    monoid.one (group.monoid (og3.group x)) = monoid.one (group.monoid (og3.group y)) \<Longrightarrow>
    group.inv (og3.group x) = group.inv (og3.group y) \<Longrightarrow> og3.ord x = og3.ord y \<Longrightarrow> x = y"
  by (tactic \<open>
    resolve_tac \<^context> [the (Concept_Type.equality \<^theory> \<^type_name>\<open>og3\<close>)] 1 THEN
    ALLGOALS (assume_tac \<^context>)\<close>)


section \<open>single equations\<close>

text \<open>a leaf read of a node is given as the read of the node, and a value that a user wrote as
  it is written: the simproc does not read on through a selector with a name\<close>
setup \<open>I.def_global ("pin", "monoid") ([I.intT], \<^type_name>\<open>monoid\<close>)
  [("carrier", "monoid.carrier (group.monoid int.group)"), ("mult", "(+)"), ("one", "0")] #> snd\<close>
ML \<open>
  val ctxt = \<^context>;
  val _ = List.app (C.step ctxt)
   [("order.le (ordered_group.ord int.og)", "order.le int.order"),
    ("monoid.carrier pin.monoid", "monoid.carrier (group.monoid int.group)"),
    ("monoid.mult (group.monoid (group.sub (group.sub G H) K))",
     "monoid.mult (group.monoid (group.sub G H))")];
  val _ = List.app (C.value ctxt)
   [("order.le (ordered_group.ord int.og)", "(\<le>)"),
    ("monoid.carrier pin.monoid", "UNIV"),
    ("monoid.mult (group.monoid (group.sub (group.sub G H) K))", "monoid.mult (group.monoid G)")];
\<close>


section \<open>a leaf read through a view that holds it twice, and a named leaf read through a view\<close>

text \<open>dd2: v holds the leaf x at both of its fields; u is given the read through the second.
  og6: the carrier is a named leaf, which o1 holds too; o2 is given the read through o1.  Each
  is a read of the leaf: the view holds it, reads it in one step, and an instance may give
  the view as a whole.\<close>
setup \<open>
  let val A = \<^typ>\<open>'a\<close> in
    Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>dd2\<close>, args = [a], parent = NONE,
      items =
       [field "x" A,
        Concept_Type.View {qualifier = \<^binding>\<open>v\<close>, parent = ([A], \<^type_name>\<open>pair\<close>),
          where_ = [(I.path "a", "x"), (I.path "b", "x")]},
        Concept_Type.View {qualifier = \<^binding>\<open>u\<close>, parent = ([A], \<^type_name>\<open>pair\<close>),
          where_ = [(I.path "a", "pair.b v")]}]} #> snd #>
    Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>og6\<close>, args = [a],
      parent = SOME ([A], \<^type_name>\<open>group\<close>),
      items =
       [Concept_Type.View {qualifier = \<^binding>\<open>o1\<close>, parent = ([A], \<^type_name>\<open>order\<close>),
          where_ = [(I.path "carrier", "monoid.carrier (group.monoid (og6.group \<S>))")]},
        Concept_Type.View {qualifier = \<^binding>\<open>o2\<close>, parent = ([A], \<^type_name>\<open>order\<close>),
          where_ = [(I.path "carrier", "order.carrier o1")]}]} #> snd
  end\<close>
setup \<open>
  I.def_sub ("dd2", "of") \<^type_name>\<open>dd2\<close> "'a pair" [("u", "G")] [] #> snd #>
  I.def_sub ("og6", "of") \<^type_name>\<open>og6\<close> "'a order"
    [("o2", "G"), ("o1.le", "order.le G"), ("mult", "\<lambda>x y. x"), ("one", "undefined"),
     ("inv", "\<lambda>x. x")] [] #> snd\<close>
ML \<open>
  val ctxt = \<^context>;
  val _ = List.app (C.step ctxt)
   [("pair.a (dd2.u X)", "dd2.x X"),
    ("order.carrier (og6.o2 X)", "monoid.carrier (group.monoid (og6.group X))")];
\<close>

end
