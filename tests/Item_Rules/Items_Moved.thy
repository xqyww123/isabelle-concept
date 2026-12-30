(*Moved items on facts with premises (26 of CONCEPT_DESIGN_B_REASONING.md;
  CONCEPT_ITEM_RULES_PLAN.md 14, item 10).  On a fact with premises, an item that a rule marks,
  an item rule or a rule registered on views, is made from that rule on the term its premise
  speaks about, not with the fact; where the selector Simpset moves it, what is stored is that
  rule there, moved: graded (mkm c) ==> comm_group (Fm c ?i), not H ==> comm_group (Fm c ?i).
  So a moved item counts as an unmoved one does, the leap of the rule and that of the fact each
  once, and a fact given twice stores one item.  A fact without premises stores the item as
  before.  An instance with a condition is a fact with premises, and so is the theorem of an
  instance in the block of a concept.  What each check checks goes to items_moved.out next to this
  theory*)
theory Items_Moved
  imports Items_Base
begin

concept 'a gradedr = "'a graded" + assumes gr: "True"
concept 'a nest = p: "'a twin"

axiomatization mkm mkm2 mkm3 mkm5 :: "nat \<Rightarrow> 'a graded"
  and Fm Fm2 Fm3 Fm5 :: "nat \<Rightarrow> nat \<Rightarrow> 'a group"
  and mtw :: "nat \<Rightarrow> 'a twin" and Fa :: "nat \<Rightarrow> 'a group"
  and mn :: "nat \<Rightarrow> 'a nest" and Fn :: "nat \<Rightarrow> 'a group"
  and mkr :: "nat \<Rightarrow> 'a graded" and Fr :: "nat \<Rightarrow> nat \<Rightarrow> 'a group" and Pr :: "nat \<Rightarrow> bool"
  and mq :: "nat \<Rightarrow> 'a nest" and Gq :: "nat \<Rightarrow> 'a twin" and Fq :: "nat \<Rightarrow> 'a group"
  and mkc :: "nat \<Rightarrow> 'a group" and Pn :: "nat \<Rightarrow> bool"
  and Fb :: "'a twin \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a group" and Pb :: "nat \<Rightarrow> bool"
  where gm: "graded.comp (mkm x) i = Fm x i" and gm2: "graded.comp (mkm2 x) i = Fm2 x i"
    and gm3: "graded.comp (mkm3 x) i = Fm3 x i" and gm5: "graded.comp (mkm5 x) i = Fm5 x i"
    and tm: "twin.a (mtw x) = Fa x" and nm: "twin.a (nest.p (mn x)) = Fn x"
    and gr1: "graded.comp (mkr x) i = Fr x i" and r1: "Pr x \<Longrightarrow> graded (mkr x)"
    and qp: "nest.p (mq x) = Gq x" and qa: "twin.a (Gq x) = Fq x"
    and mkc_cg: "Pn n \<Longrightarrow> comm_group (mkc n)"

text \<open>The equations go into the selector Simpset alone, as no declaration: the completion would
  complete the item rules of graded and twin against them, and what it stores (twin (mtw ?x) ==>
  comm_group (Fa ?x), safe as the item rule of a part is) would answer the goals in place of the
  moved items under test.\<close>

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset
    (Simplifier.add_simps @{thms gm gm2 gm3 gm5 tm nm gr1 qp qa}))\<close>

text \<open>A rule of the theory with a moved item: its item is stored as the item rule of graded on
  mkr ?x, moved.\<close>

declare r1 [concept_intro]

text \<open>An instance with a condition, on whose structure term the item of graded is moved to
  mkc n: its activation stores the item rule on pg ?n, moved, not under concept (pg ?n).\<close>

concept_instance pg: graded
  where comp = "\<lambda>i. mkc n" (transparent)
  if c: "Pn n"
  for n :: nat
  sorry

text \<open>An instance with a condition in the block of twin, on whose structure term the item of
  graded is moved to Fb: the theorem that its activation takes apart,
  concept (twin.gb ?S ?N) \<Longrightarrow> graded (twin.gb ?S ?N), stores the item rule on twin.gb ?S ?N,
  moved, not under concept (twin.gb ?S ?N).  The host twin ?S is a premise of the instance's
  rule, not of that theorem.\<close>

concept_instance (in twin) gb: graded
  where comp = "\<lambda>i. Fb \<S> N i" (transparent)
  if c: "Pb N"
  for N :: nat
  sorry

ML \<open>
structure IM =
struct

structure R = Concept_Reasoner;

fun fixed vars ctxt =
  #2 (Proof_Context.add_fixes
    (map (fn (x, T) => (Binding.name x, SOME (Syntax.read_typ ctxt T), NoSyn)) vars) ctxt);

(*what concept_fact leaves of the goal s with no solution beyond the effective distance d*)
fun at_distance ctxt d s =
  (case
    Seq.pull
      (Concept_Fact.concept_fact_tac
        {instantiate = false, conditions = true, max_distance = SOME d, warn_goal_limit = false}
        ctxt 1 (Goal.init (Thm.cterm_of ctxt (IT.prop ctxt s))))
   of
    SOME (st, _) =>
      (case Thm.prems_of st of
        [] => "proved"
      | left => "left: " ^ commas (map (IT.show ctxt) left))
  | NONE => "not proved");

(*the least effective distance up to 6 at which concept_fact proves s, with what it leaves*)
fun least ctxt s =
  (case find_first (fn d => at_distance ctxt d s <> "not proved") (0 upto 6) of
    SOME d => string_of_int d ^ ", " ^ at_distance ctxt d s
  | NONE => "not proved");

(*the entries under the key of the goal whose rules are expected, its schematic variables and
  types not counted, with their marks*)
fun entries ctxt goal expected =
  let val e = IT.shape (IT.prop ctxt expected)
  in filter (fn {rule, ...} => IT.shape (Thm.prop_of rule) aconv e) (IT.entries_for ctxt goal) end;

(*the one entry stored for the goal is expected, unsafe; the entry with the fact's premise,
  composed, is not there*)
fun stored check ctxt name goal expected composed =
  (check (name ^ ": stored once as " ^ expected)
    (case entries ctxt goal expected of
      [{safety = R.Unsafe, ...}] => true
    | _ => false);
   check (name ^ ": not stored as " ^ composed) (null (entries ctxt goal composed)));

fun distance check ctxt name goal expected =
  let val observed = least ctxt goal
  in check (name ^ ": " ^ goal ^ " at " ^ expected ^ " (observed " ^ observed ^ ")")
    (observed = expected) end;

end
\<close>

ML \<open>
  val {check, note, finish} = IT.checker \<^theory> "items_moved.out";
  val ctxt =
    \<^context>
    |> IM.fixed
      [("T", "'a graded"), ("H", "bool"), ("H1", "bool"), ("H2", "bool"), ("c", "nat"),
       ("i", "nat"), ("m", "nat"), ("T2", "'a twin"), ("n", "nat")]
    |> IT.assumed
      ["H \<Longrightarrow> graded T", "H \<Longrightarrow> graded (mkm c)",
       "H \<Longrightarrow> gradedr (mkm2 c)", "graded (mkm3 c)", "H1 \<Longrightarrow> graded (mkm5 c)",
       "H2 \<Longrightarrow> graded (mkm5 c)", "H \<Longrightarrow> twin (mtw c)",
       "H \<Longrightarrow> nest (mn c)", "H \<Longrightarrow> nest (mq c)", "H \<Longrightarrow> graded (pg m)",
       "twin T2"];

  (*an unmoved field: the item rule reaches it, nothing stored; the control of the distances*)
  val _ = IM.distance check ctxt "unmoved field" "comm_group (graded.comp T i)" "2, left: H";

  val _ =
    IM.stored check ctxt "moved field" "comm_group (Fm c i)"
      "graded (mkm c) \<Longrightarrow> comm_group (Fm c ?i)" "H \<Longrightarrow> comm_group (Fm c ?i)";
  val _ = IM.distance check ctxt "moved field" "comm_group (Fm c i)" "2, left: H";
  val _ =
    IM.distance check ctxt "moved field, written unmoved" "comm_group (graded.comp (mkm c) i)"
      "2, left: H";

  (*the premise of the item rule, graded, not the concept of the fact: one layer more*)
  val _ =
    IM.stored check ctxt "moved field, descendant's fact" "comm_group (Fm2 c i)"
      "graded (mkm2 c) \<Longrightarrow> comm_group (Fm2 c ?i)" "H \<Longrightarrow> comm_group (Fm2 c ?i)";
  val _ =
    IM.distance check ctxt "moved field, descendant's fact" "comm_group (Fm2 c i)" "3, left: H";

  (*a fact without premises: the item stored as before, without premises*)
  val _ =
    check "moved field, fact without premises: stored as comm_group (Fm3 c ?i)"
      (not (null (IM.entries ctxt "comm_group (Fm3 c i)" "comm_group (Fm3 c ?i)")));
  val _ = IM.distance check ctxt "moved field, fact without premises" "comm_group (Fm3 c i)" "0, proved";

  (*the same fact under two premises: one item stored, the two conditions joined*)
  val _ =
    IM.stored check ctxt "moved field, fact given twice" "comm_group (Fm5 c i)"
      "graded (mkm5 c) \<Longrightarrow> comm_group (Fm5 c ?i)" "H1 \<Longrightarrow> comm_group (Fm5 c ?i)";
  val _ =
    IM.distance check ctxt "moved field, fact given twice" "comm_group (Fm5 c i)"
      "2, left: H1 \<or> H2";

  (*a moved part: the moved term does not presuppose twin (mtw c), the term written does*)
  val _ =
    IM.stored check ctxt "moved part" "comm_group (Fa c)"
      "twin (mtw c) \<Longrightarrow> comm_group (Fa c)" "H \<Longrightarrow> comm_group (Fa c)";
  val _ = IM.distance check ctxt "moved part" "comm_group (Fa c)" "2, left: H";
  val _ = IM.distance check ctxt "moved part, written unmoved" "comm_group (twin.a (mtw c))" "1, left: H";

  (*a nested mark, whose premise is the item twin (nest.p (mn c)): the item rule of twin on the
    term recorded for that item*)
  val _ =
    IM.stored check ctxt "moved nested item" "comm_group (Fn c)"
      "twin (nest.p (mn c)) \<Longrightarrow> comm_group (Fn c)" "H \<Longrightarrow> comm_group (Fn c)";
  val _ = IM.distance check ctxt "moved nested item" "comm_group (Fn c)" "2, left: H";

  (*a nested mark whose premise item twin (nest.p (mq c)) is moved itself, to twin (Gq c): the
    item rule of twin on the term recorded for that item; the premise item, marked by the rule
    of nest on its view p, is that rule on mq c, moved*)
  val _ =
    IM.stored check ctxt "nested item on a moved premise item" "comm_group (Fq c)"
      "twin (Gq c) \<Longrightarrow> comm_group (Fq c)" "H \<Longrightarrow> comm_group (Fq c)";
  val _ =
    IM.stored check ctxt "the moved premise item" "twin (Gq c)"
      "nest (mq c) \<Longrightarrow> twin (Gq c)" "H \<Longrightarrow> twin (Gq c)";
  val _ =
    IM.distance check ctxt "nested item on a moved premise item" "comm_group (Fq c)" "3, left: H";

  (*an instance with a condition: the theory stores the item rule on pg ?n, moved; in the proof
    the fact H ==> graded (pg m) adds nothing that wins over it*)
  val _ =
    IM.stored check ctxt "instance with a condition" "comm_group (mkc m)"
      "graded (pg ?n) \<Longrightarrow> comm_group (mkc ?n)" "concept (pg ?n) \<Longrightarrow> comm_group (mkc ?n)";
  val _ =
    check "instance with a condition: not stored as H \<Longrightarrow> comm_group (mkc m)"
      (null (IM.entries ctxt "comm_group (mkc m)" "H \<Longrightarrow> comm_group (mkc m)"));
  val _ = IM.distance check ctxt "instance with a condition" "comm_group (mkc m)" "1, left: Pn m";

  (*an instance with a condition in a block: its theorem stores the item rule on twin.gb ?S ?N,
    moved, not under concept (twin.gb ?S ?N); at 1, as pg: the stored entry's leap 1, then the
    instance's rule, safe by the system, whose premise twin T2 the context gives, leaves Pb n*)
  val _ =
    IM.stored check ctxt "instance in a block" "comm_group (Fb T2 n i)"
      "graded (twin.gb ?S ?N) \<Longrightarrow> comm_group (Fb ?S ?N ?i)"
      "concept (twin.gb ?S ?N) \<Longrightarrow> comm_group (Fb ?S ?N ?i)";
  val _ = IM.distance check ctxt "instance in a block" "comm_group (Fb T2 n i)" "1, left: Pb n";

  (*a rule of the theory*)
  val _ =
    IM.stored check ctxt "rule of the theory" "comm_group (Fr c i)"
      "graded (mkr ?x) \<Longrightarrow> comm_group (Fr ?x ?i)" "Pr ?x \<Longrightarrow> comm_group (Fr ?x ?i)";
  val _ = IM.distance check ctxt "rule of the theory" "comm_group (Fr c i)" "2, left: Pr c";

  val _ = finish ();
\<close>

end
