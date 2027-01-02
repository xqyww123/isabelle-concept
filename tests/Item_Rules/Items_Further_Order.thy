(*Items with further premises in both orders of declarations (27 of CONCEPT_DESIGN_B_REASONING.md):
  an item d whose further premise closes the condition of one of two rewrites that meet on one
  term.  The equations before the fact, and the fact before the equations, each order on constants
  of its own; with refinements without fields of lkf and lkg, whose item d is marked by the item
  rule of d (the second kind).  And a forward-use rule on an item with a further premise, declared
  before its concept, and after the concept and a fact of it, each order on constants of its own.
  What each check checks goes to items_further_order.out next to this theory*)
theory Items_Further_Order
  imports Items_Further
begin

ML \<open>val {check, note, finish} = IT.checker \<^theory> "items_further_order.out"\<close>

axiomatization RF :: "'a monoid \<Rightarrow> 'a monoid" and PF :: "'a monoid \<Rightarrow> 'a group"
  and QF :: "'a monoid \<Rightarrow> bool"


section \<open>Test 10: the equations before the fact\<close>

text \<open>Item c of lkf is comm_group (PF (RF (lkf.f S 0))), with an item rule of its own; item b,
  comm_monoid (group.monoid (PF (RF (lkf.f S 0)))), is marked through c by the rule cm of
  comm_group; item d is QF (lkf.f S 1) \<Longrightarrow> comm_monoid (group.monoid (PF (RF (lkf.f S 0)))), with
  an item rule of its own.  lkfr, a refinement of lkf without fields: its item d is marked by
  lkf's item rule of d.  lkt is lkf with one more item c', the conclusion of c under the further
  premise of d.  On kf y two rewrites meet on one term: rf_k, with the condition
  QF (lkf.f (kf y) 1), takes RF away; pf_k takes PF (RF \<dots>) to QG y.  The equations come in as an
  instance declares its rewrites.  Handed over: the moved goal, the goal as the user writes it and
  the controls are proved; kv has no equation.  P \<Longrightarrow> lkf (kf z) handed over: the activation stores
  d as the rule of its mark on kf z, without P, unsafe; the moved goal under P is proved.\<close>

concept 'a lkf = f :: "nat \<Rightarrow> 'a monoid"
  + assumes c: "comm_group (PF (RF (f 0)))"
    and d: "QF (f 1) \<Longrightarrow> Items_Base.comm_monoid (group.monoid (PF (RF (f 0))))"
concept 'a lkfr = "'a lkf" + assumes lfr: "True"
concept 'a lkt = f :: "nat \<Rightarrow> 'a monoid"
  + assumes c: "comm_group (PF (RF (f 0)))"
    and c': "QF (f 1) \<Longrightarrow> comm_group (PF (RF (f 0)))"
    and d: "QF (f 1) \<Longrightarrow> Items_Base.comm_monoid (group.monoid (PF (RF (f 0))))"

axiomatization kf :: "'b \<Rightarrow> 'a lkf" and kv :: "'b \<Rightarrow> 'a lkf" and QG :: "'b \<Rightarrow> 'a group"
  and kt :: "'b \<Rightarrow> 'a lkt" and QT :: "'b \<Rightarrow> 'a group"
  where rf_k: "QF (lkf.f (kf y) 1) \<Longrightarrow> RF (lkf.f (kf y) 0) = lkf.f (kf y) 0"
    and pf_k: "PF (RF (lkf.f (kf y) 0)) = QG y"
    and rt_k: "QF (lkt.f (kt y) 1) \<Longrightarrow> RF (lkt.f (kt y) 0) = lkt.f (kt y) 0"
    and pt_k: "PF (RF (lkt.f (kt y) 0)) = QT y"

setup \<open>Context.theory_map
  (Concept_Reasoner.add_instance_equations
    {declaration = Concept_Reasoner.Instance "test: rf_k and pf_k", conditioned = false,
     rewrites = @{thms rf_k pf_k}, pos = Position.none})\<close>

setup \<open>Context.theory_map
  (Concept_Reasoner.add_instance_equations
    {declaration = Concept_Reasoner.Instance "test: rt_k and pt_k", conditioned = false,
     rewrites = @{thms rt_k pt_k}, pos = Position.none})\<close>

ML \<open>
  val thy = \<^theory>;
  fun kinds name c expected =
    check ("10: " ^ name ^ ": " ^ commas expected ^ " (" ^ commas (IF.kinds thy c) ^ ")")
      (IF.kinds thy c = sort_strings expected);
  val _ = kinds "the items of lkf" "lkf" ["own", "marked", "Q own"];
  val _ =
    kinds "the items of lkfr, its item d of the second kind" "lkfr"
      ["marked", "marked", "Q marked"];
  val _ =
    check "10: lkfr registers no item rule" (null (IF.R.item_rules_of thy (IT.full thy "lkfr")));
  val _ = kinds "the items of lkt" "lkt" ["own", "Q own", "marked", "Q own"];
  val ctxt0 = \<^context> |> IM.fixed [("z", "'b")];
  fun lkf_goals name k ctxt =
    let
      val q = "QF (lkf.f (" ^ k ^ " :: 'a lkf) 1) \<Longrightarrow> ";
      fun proved label s = check ("10: " ^ name ^ ": " ^ label ^ " proved") (IT.proves ctxt s);
    in
      proved "the moved term"
        (q ^ "Items_Base.comm_monoid (group.monoid (PF (lkf.f (" ^ k ^ " :: 'a lkf) 0)))");
      proved "as the user writes it"
        (q ^ "Items_Base.comm_monoid (group.monoid (PF (RF (lkf.f (" ^ k ^ " :: 'a lkf) 0))))");
      proved "comm_group (QG z)" "comm_group (QG z :: 'a group)";
      proved "comm_monoid (group.monoid (QG z))"
        "Items_Base.comm_monoid (group.monoid (QG z :: 'a group))"
    end;
  val _ = lkf_goals "lkf (kf z)" "kf z" (#2 (IF.handed ["lkf (kf z :: 'a lkf)"] ctxt0));
  val _ = lkf_goals "lkfr (kf z)" "kf z" (#2 (IF.handed ["lkfr (kf z :: 'a lkf)"] ctxt0));
  val ctxt_v = #2 (IF.handed ["lkf (kv z :: 'a lkf)"] ctxt0);
  val _ =
    check "10: control lkf (kv z): item d as written proved"
      (IT.proves ctxt_v
        ("QF (lkf.f (kv z :: 'a lkf) 1) \<Longrightarrow> " ^
          "Items_Base.comm_monoid (group.monoid (PF (RF (lkf.f (kv z :: 'a lkf) 0))))"));
  val _ =
    check "10: control lkf (kv z): item b as written proved"
      (IT.proves ctxt_v
        "Items_Base.comm_monoid (group.monoid (PF (RF (lkf.f (kv z :: 'a lkf) 0))))");
  val ctxt_t = #2 (IF.handed ["lkt (kt z :: 'a lkt)"] ctxt0);
  val qt = "QF (lkt.f (kt z :: 'a lkt) 1) \<Longrightarrow> ";
  val _ =
    [("the moved term", qt ^ "Items_Base.comm_monoid (group.monoid (PF (lkt.f (kt z :: 'a lkt) 0)))"),
     ("as the user writes it",
      qt ^ "Items_Base.comm_monoid (group.monoid (PF (RF (lkt.f (kt z :: 'a lkt) 0))))"),
     ("item c' moved", qt ^ "comm_group (PF (lkt.f (kt z :: 'a lkt) 0))"),
     ("comm_group (QT z)", "comm_group (QT z :: 'a group)")]
    |> List.app (fn (label, s) =>
      check ("10: lkt (kt z): " ^ label ^ " proved") (IT.proves ctxt_t s));

  (*P \<Longrightarrow> lkf (kf z) handed over: d stored as the rule of its mark on kf z*)
  val ctxt_p = #2 (IF.handed ["(P :: bool) \<Longrightarrow> lkf (kf z :: 'a lkf)"] ctxt0);
  val moved = "Items_Base.comm_monoid (group.monoid (PF (lkf.f (kf z :: 'a lkf) 0)))";
  val q = "QF (lkf.f (kf z :: 'a lkf) 1) \<Longrightarrow> ";
  val _ =
    IM.stored check ctxt_p "10: under P" moved
      ("lkf (kf z :: 'a lkf) \<Longrightarrow> " ^ q ^ moved) ("P \<Longrightarrow> " ^ q ^ moved);
  val _ =
    check "10: under P, the moved goal under P proved"
      (IT.proves ctxt_p ("P \<Longrightarrow> " ^ q ^ moved));
\<close>


section \<open>Test 11: the fact before the equations\<close>

text \<open>lkg is lkf on other constants; lkgr, its refinement without fields.  The facts lkg (kg wg)
  and lkgr (kg wg2), and lkt (ku wu), are declared, and only then the two rewrites on kg y and on
  ku y, which complete the table.  When the facts are declared nothing rewrites: the fast step
  passes every item over.  The moved goal is proved through d's item rule completed against the
  equations (lkgr (kg wg2) gives lkg (kg wg2)); the goal as the user writes it and the control are
  proved too.\<close>

axiomatization RG :: "'a monoid \<Rightarrow> 'a monoid" and PG :: "'a monoid \<Rightarrow> 'a group"

concept 'a lkg = g :: "nat \<Rightarrow> 'a monoid"
  + assumes c: "comm_group (PG (RG (g 0)))"
    and d: "QF (g 1) \<Longrightarrow> Items_Base.comm_monoid (group.monoid (PG (RG (g 0))))"
concept 'a lkgr = "'a lkg" + assumes lgr: "True"

axiomatization kg :: "nat \<Rightarrow> 'a lkg" and QK :: "nat \<Rightarrow> 'a group" and wg :: nat and wg2 :: nat
  and ku :: "nat \<Rightarrow> 'a lkt" and QU :: "nat \<Rightarrow> 'a group" and wu :: nat
  where kg_w: "lkg (kg wg)" and kg_w2: "lkgr (kg wg2)" and ku_w: "lkt (ku wu)"

declare kg_w [concept_intro] and kg_w2 [concept_intro] and ku_w [concept_intro]

(*the constants are polymorphic: each occurrence in an equation with a premise has its type*)
axiomatization where
  rg_k: "QF (lkg.g (kg y :: 'a lkg) 1) \<Longrightarrow> RG (lkg.g (kg y :: 'a lkg) 0) = lkg.g (kg y) 0"
  and pg_k: "PG (RG (lkg.g (kg y) 0)) = QK y"
  and ru_k: "QF (lkt.f (ku y :: 'a lkt) 1) \<Longrightarrow> RF (lkt.f (ku y :: 'a lkt) 0) = lkt.f (ku y) 0"
  and pu_k: "PF (RF (lkt.f (ku y) 0)) = QU y"

setup \<open>Context.theory_map
  (Concept_Reasoner.add_instance_equations
    {declaration = Concept_Reasoner.Instance "test: rg_k and pg_k", conditioned = false,
     rewrites = @{thms rg_k pg_k}, pos = Position.none})\<close>

setup \<open>Context.theory_map
  (Concept_Reasoner.add_instance_equations
    {declaration = Concept_Reasoner.Instance "test: ru_k and pu_k", conditioned = false,
     rewrites = @{thms ru_k pu_k}, pos = Position.none})\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  fun kinds name c expected =
    check ("11: " ^ name ^ ": " ^ commas expected ^ " (" ^ commas (IF.kinds thy c) ^ ")")
      (IF.kinds thy c = sort_strings expected);
  val _ = kinds "the items of lkg" "lkg" ["own", "marked", "Q own"];
  val _ =
    kinds "the items of lkgr, its item d of the second kind" "lkgr"
      ["marked", "marked", "Q marked"];
  val _ =
    check "11: lkgr registers no item rule" (null (IF.R.item_rules_of thy (IT.full thy "lkgr")));
  val _ =
    check "11: the completion stores d's item rule on kg ?x, moved"
      (IT.has_rule ctxt "Items_Base.comm_monoid (group.monoid (PG (lkg.g (kg wg :: 'a lkg) 0)))"
        "lkg (kg ?x :: 'a lkg) \<Longrightarrow> QF (lkg.g (kg ?x :: 'a lkg) 1) \<Longrightarrow> Items_Base.comm_monoid (group.monoid (PG (lkg.g (kg ?x :: 'a lkg) 0)))");
  fun lkg_goals name w =
    let
      val k = "kg " ^ w ^ " :: 'a lkg";
      val q = "QF (lkg.g (" ^ k ^ ") 1) \<Longrightarrow> ";
      fun proved label s = check ("11: " ^ name ^ ": " ^ label ^ " proved") (IT.proves ctxt s);
    in
      proved "the moved term"
        (q ^ "Items_Base.comm_monoid (group.monoid (PG (lkg.g (" ^ k ^ ") 0)))");
      proved "as the user writes it"
        (q ^ "Items_Base.comm_monoid (group.monoid (PG (RG (lkg.g (" ^ k ^ ") 0))))");
      proved ("comm_monoid (group.monoid (QK " ^ w ^ "))")
        ("Items_Base.comm_monoid (group.monoid (QK " ^ w ^ " :: 'a group))")
    end;
  val _ = lkg_goals "lkg (kg wg)" "wg";
  val _ = lkg_goals "lkgr (kg wg2)" "wg2";
  val qu = "QF (lkt.f (ku wu :: 'a lkt) 1) \<Longrightarrow> ";
  val _ =
    [("the moved term", qu ^ "Items_Base.comm_monoid (group.monoid (PF (lkt.f (ku wu :: 'a lkt) 0)))"),
     ("as the user writes it",
      qu ^ "Items_Base.comm_monoid (group.monoid (PF (RF (lkt.f (ku wu :: 'a lkt) 0))))"),
     ("item c' moved", qu ^ "comm_group (PF (lkt.f (ku wu :: 'a lkt) 0))"),
     ("comm_group (QU wu)", "comm_group (QU wu :: 'a group)")]
    |> List.app (fn (label, s) =>
      check ("11: lkt (ku wu): " ^ label ^ " proved") (IT.proves ctxt s));
\<close>


section \<open>Test 11: a forward-use rule on an item with a further premise\<close>

text \<open>gqa and gqb have the item gq ?S \<Longrightarrow> gq.c ?S \<Longrightarrow> comm_group (gp (gq.a ?S) (gq.b ?S)), with
  an item rule of its own, on which the forward-use rule comm_group (gp ?G ?H) \<Longrightarrow> comm_group ?G
  gives gq ?S \<Longrightarrow> gq.c ?S \<Longrightarrow> comm_group (gq.a ?S) (26, 32.1).  fa is declared before gqa, and
  gqa T0 is handed over: its activation passes the item over and hands the theorem of the item,
  with its further premise, to fa, whose product under gqa.c T0 is stored.  fb is declared after
  gqb and the fact gqb T1: the completion acts.  In both orders gq T \<Longrightarrow> gq.c T \<Longrightarrow> comm_group (gq.a T) is proved,
  gq T \<Longrightarrow> comm_group (gq.a T) is not; so on the fact.\<close>

axiomatization gpa :: "'a group \<Rightarrow> 'a group \<Rightarrow> 'a group"
  where fa: "comm_group (gpa G H) \<Longrightarrow> comm_group G"

declare fa [concept_extraction]

concept 'a gqa = a :: "'a group" + b :: "'a group" + c :: bool
  + assumes ab: "c \<Longrightarrow> comm_group (gpa a b)"

ML \<open>
  val thy = \<^theory>;
  val _ =
    check "11: fa first: gqa's item with the further premise has its own item rule"
      (IF.kind_of thy "gqa"
        "gqa ?S \<Longrightarrow> gqa.c ?S \<Longrightarrow> comm_group (gpa (gqa.a ?S) (gqa.b ?S))" = "Q own");
  val ctxt = \<^context> |> IM.fixed [("T", "'a gqa")];
  val _ =
    check "11: fa first: gqa T \<Longrightarrow> gqa.c T \<Longrightarrow> comm_group (gqa.a T) proved"
      (IT.proves ctxt "gqa T \<Longrightarrow> gqa.c T \<Longrightarrow> comm_group (gqa.a T)");
  val _ =
    check "11: fa first: gqa T \<Longrightarrow> comm_group (gqa.a T) not proved"
      (not (IT.proves ctxt "gqa T \<Longrightarrow> comm_group (gqa.a T)"));
  val (_, ctxt0) = IF.handed ["gqa (T0 :: 'a gqa)"] \<^context>;
  val _ =
    check "11: fa first, gqa T0 handed over: the product under gqa.c T0 is stored"
      (IT.has_rule ctxt0 "comm_group (gqa.a T0)" "gqa.c T0 \<Longrightarrow> comm_group (gqa.a T0)");
  val _ =
    check "11: fa first, gqa T0 handed over: gqa.c T0 \<Longrightarrow> comm_group (gqa.a T0) proved"
      (IT.proves ctxt0 "gqa.c T0 \<Longrightarrow> comm_group (gqa.a T0)");
  val _ =
    check "11: fa first, gqa T0 handed over: comm_group (gqa.a T0) not proved"
      (not (IT.proves ctxt0 "comm_group (gqa.a T0)"));
\<close>

axiomatization gpb :: "'a group \<Rightarrow> 'a group \<Rightarrow> 'a group"

concept 'a gqb = a :: "'a group" + b :: "'a group" + c :: bool
  + assumes ab: "c \<Longrightarrow> comm_group (gpb a b)"

axiomatization T1 :: "nat gqb" where t1: "gqb T1"

declare t1 [concept_intro]

axiomatization where fb: "comm_group (gpb G H) \<Longrightarrow> comm_group G"

declare fb [concept_extraction]

ML \<open>
  val ctxt = \<^context> |> IM.fixed [("T", "'a gqb")];
  val _ =
    check "11: fb last: gqb T \<Longrightarrow> gqb.c T \<Longrightarrow> comm_group (gqb.a T) proved"
      (IT.proves ctxt "gqb T \<Longrightarrow> gqb.c T \<Longrightarrow> comm_group (gqb.a T)");
  val _ =
    check "11: fb last: gqb T \<Longrightarrow> comm_group (gqb.a T) not proved"
      (not (IT.proves ctxt "gqb T \<Longrightarrow> comm_group (gqb.a T)"));
  val _ =
    check "11: fb last, the theory has gqb T1: gqb.c T1 \<Longrightarrow> comm_group (gqb.a T1) not proved"
      (not (IT.proves ctxt "gqb.c T1 \<Longrightarrow> comm_group (gqb.a T1)"));
  val (_, ctxt1) = IF.handed ["gqb T1"] \<^context>;
  val _ =
    check "11: fb last, gqb T1 handed over: gqb.c T1 \<Longrightarrow> comm_group (gqb.a T1) proved"
      (IT.proves ctxt1 "gqb.c T1 \<Longrightarrow> comm_group (gqb.a T1)");
  val _ =
    check "11: fb last, gqb T1 handed over: comm_group (gqb.a T1) not proved"
      (not (IT.proves ctxt1 "comm_group (gqb.a T1)"));
\<close>

ML \<open>finish ()\<close>

end
