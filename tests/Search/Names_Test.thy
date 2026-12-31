(*How the package names the variables that it fixes: no name is a variant among the names that
  the context has taken, so two contexts that differ in these names, and in how far their
  counters stand, order the fixed terms alike (4.14 of the plan of the cache)*)
theory Names_Test
  imports Concept.Concept
begin

ML \<open>
val natT = \<^typ>\<open>nat\<close>;
val T = TVar (("'x", 0), \<^sort>\<open>type\<close>);

(*a context made from ctxt in which a type and a term variable have been fixed before*)
fun advanced ctxt =
  #context (Concept_Type.fix_schematics ctxt [Var (("u", 0), TVar (("'u", 0), \<^sort>\<open>type\<close>))]);

fun fixed ctxt ts t = #fix (Concept_Type.fix_schematics ctxt ts) t;
\<close>

text \<open>A term variable: \<open>?b\<close> against the free variable \<open>ba\<close> and against constants.\<close>

ML \<open>
val _ =
  let
    val b = Var (("b", 0), natT) and ba = Free ("ba", natT);
    val b1 = fixed \<^context> [b, ba] b;
    val b2 = fixed (advanced (Variable.declare_term (Free ("b", natT)) \<^context>)) [b, ba] b;
    fun same u = Term_Ord.term_ord (b1, u) = Term_Ord.term_ord (b2, u);
  in
    \<^assert> (b1 <> b2);
    \<^assert> (same ba);
    \<^assert> (same \<^term>\<open>0 :: nat\<close>);
    \<^assert> (same \<^term>\<open>Suc\<close>)
  end;
\<close>

text \<open>A type variable: \<open>xs :: ?'x list\<close> against \<open>ys :: 'b list\<close>.\<close>

ML \<open>
val _ =
  let
    val xs = Var (("xs", 0), HOLogic.listT T) and ys = Free ("ys", \<^typ>\<open>'b list\<close>);
    val declared =
      \<^context> |> Variable.declare_typ \<^typ>\<open>'a\<close> |> Variable.declare_typ \<^typ>\<open>'c\<close>;
    val U1 = fastype_of (fixed \<^context> [xs, ys] xs);
    val U2 = fastype_of (fixed (advanced declared) [xs, ys] xs);
    fun same U = Term_Ord.typ_ord (U1, U) = Term_Ord.typ_ord (U2, U);
  in
    \<^assert> (U1 <> U2);
    \<^assert> (same (fastype_of ys));
    \<^assert> (same \<^typ>\<open>nat list\<close>)
  end;
\<close>

text \<open>Two type variables of one term are numbered in the order of the term.\<close>

ML \<open>
val _ =
  let
    val U = TVar (("'y", 0), \<^sort>\<open>type\<close>);
    val p = Var (("p", 0), HOLogic.mk_prodT (T, U));
    fun parts ctxt = HOLogic.dest_prodT (fastype_of (fixed ctxt [p] p));
    val (A1, B1) = parts \<^context> and (A2, B2) = parts (advanced \<^context>);
  in
    \<^assert> (A1 <> A2);
    \<^assert> (Term_Ord.typ_ord (A1, B1) = LESS andalso Term_Ord.typ_ord (A2, B2) = LESS)
  end;
\<close>

text \<open>The focus on premises: the premise \<open>P ?v\<close> with \<open>?v :: ?'x\<close>, in two contexts that
  differ in the names taken; the state comes back as it was.\<close>

ML \<open>
val _ =
  let
    val goal = Logic.mk_implies (Free ("P", T --> propT) $ Var (("v", 0), T), Free ("Q", propT));
    fun focused ctxt =
      let
        val st = Goal.init (Thm.cterm_of ctxt goal);
        val seen = Unsynchronized.ref [];
        val [st'] =
          Seq.list_of
            (Concept_Type.FOCUS_PREMS (fn {prems, ...} =>
              (seen := map Thm.prop_of prems; all_tac)) ctxt 1 st);
        val _ = \<^assert> (Thm.prop_of st' aconv Thm.prop_of st);
      in ! seen end;
    val declared = Variable.declare_term (Free ("v", \<^typ>\<open>'a\<close>)) \<^context>;
    val prems1 = focused \<^context> and prems2 = focused declared;
  in
    \<^assert> (length prems1 = 1);
    \<^assert> (not (exists (Term.exists_subterm is_Var) prems1));
    \<^assert> (not (exists (Term.exists_type (Term.exists_subtype is_TVar)) prems1));
    \<^assert> (eq_list (op aconv) (prems1, prems2))
  end;
\<close>

text \<open>The focus on premises: a variable that the tactic leaves is apart from the variable of
  the premise, which has its name.\<close>

ML \<open>
val _ =
  let
    val x = Var (("x", 0), natT);
    val goal =
      Logic.mk_implies
        (HOLogic.mk_Trueprop (Free ("S", natT --> HOLogic.boolT) $ x),
          HOLogic.mk_Trueprop (HOLogic.exists_const natT $ Free ("R", natT --> HOLogic.boolT)));
    val [st'] =
      Seq.list_of
        (Concept_Type.FOCUS_PREMS (fn {context, ...} => resolve_tac context @{thms exI} 1)
          \<^context> 1 (Goal.init (Thm.cterm_of \<^context> goal)));
    val vars = Term.add_vars (Thm.prem_of st' 1) [];
  in
    \<^assert> (member (op =) vars (dest_Var x));
    \<^assert> (length vars = 2)
  end;
\<close>

text \<open>The attribute on a proposition with a parameter and a schematic type variable: the
  theorem has the binder as it is written and the type variable schematic, also where the
  context has taken the name of the binder.\<close>

concept 'a nm = carrier :: "'a set"

ML \<open>
val _ =
  let
    fun proved ctxt =
      Thm.prop_of
        (Concept_Fact.prove_proposition ctxt
          ("\<And>H :: ?'c nm. nm H \<Longrightarrow> nm H", Position.none));
    fun check prop =
     (\<^assert> (map #1 (Term.strip_all_vars prop) = ["H"]);
      \<^assert> (null (Term.add_tfrees prop []));
      \<^assert> (map (#1 o #1) (Term.add_tvars prop []) = ["'c"]));
  in
    check (proved \<^context>);
    check (proved (Variable.declare_term (Free ("H", natT)) \<^context>))
  end;
\<close>

section \<open>The names and theorems of the fact trigger\<close>

concept 'a nm_more = "'a nm" + extra :: 'a
concept 'a nm_pair = side: "'a nm" + extra :: 'a
concept 'a nm_other = "'a nm" + assumes full: "carrier = UNIV"

axiomatization nm_base :: "nat nm" and nm_unknown :: "nat nm"
  and nm_wrap :: "nat \<Rightarrow> nat nm" and nm_child :: "'a nm \<Rightarrow> 'a nm"
  and nm_alt :: "nat nm" and nm_test :: "nat \<Rightarrow> bool"
  and nm_big :: "nat nm_more" and nm_pair0 :: "nat nm_pair"
  and nm_map :: "(nat \<Rightarrow> nat) \<Rightarrow> nat nm" and nm_plain :: "(nat \<Rightarrow> nat) \<Rightarrow> nat nm"
where nm_given: "nm nm_base" and nm_mapped: "nm (nm_map f)"
  and nm_wrapped: "nm_test n \<Longrightarrow> nm (nm_wrap n)"
  and nm_down: "nm G \<Longrightarrow> nm (nm_child G)"
  and nm_a: "nm_test 1 \<Longrightarrow> nm nm_alt"
  and nm_b: "nm_test 2 \<Longrightarrow> nm nm_alt"
  and nm_up: "nm_more nm_big" and nm_side: "nm_pair nm_pair0"

declare nm_given [concept_intro] nm_wrapped [concept_intro] nm_down [concept_intro]
  nm_a [concept_intro] nm_b [concept_intro] nm_up [concept_intro] nm_side [concept_intro]
  nm_mapped [concept_intro]

axiomatization nm_choice :: "nat nm" and nm_left :: "nat nm \<Rightarrow> nat nm"
  and nm_q :: "nat \<Rightarrow> bool" and nm_hhf :: "nat nm"
where nm_i: "nm_test i \<Longrightarrow> nm nm_choice" and nm_j: "nm_q j \<Longrightarrow> nm nm_choice"
  and nm_cond: "nm G \<Longrightarrow> nm_test i \<Longrightarrow> nm (nm_left G)"
  and nm_rule: "nm_q 1 \<Longrightarrow> nm_test i \<Longrightarrow> nm nm_hhf"
declare nm_i [concept_intro] nm_j [concept_intro] nm_cond [concept_intro] nm_rule [concept_intro]

text \<open>The name of the fact about nm_target states no condition.  With the first one as a premise,
  the search would close nm_test 1, so that the two solutions below nm_target tie no more, and
  leave nm_q 1 in place of the disjunction.\<close>
axiomatization nm_l :: "nat nm" and nm_r0 :: "nat nm" and nm_tie :: "nat nm"
  and nm_target :: "nat nm"
where nm_l_rule: "nm_q 1 \<Longrightarrow> nm nm_l"
  and nm_r_rule: "nm_q 2 \<Longrightarrow> nm nm_r0"
  and nm_via_l: "nm_test 1 \<Longrightarrow> nm nm_l \<Longrightarrow> nm nm_tie"
  and nm_via_r: "nm_q 3 \<Longrightarrow> nm nm_r0 \<Longrightarrow> nm nm_tie"
  and nm_outer: "(\<forall>k. nm_test k) \<Longrightarrow> nm nm_tie \<Longrightarrow> nm nm_target"
declare nm_l_rule [concept_intro] nm_r_rule [concept_intro] nm_via_l [concept_intro]
  nm_via_r [concept_intro] nm_outer [concept_intro]

text \<open>nm nm_ring needs its condition or nm nm_side1 with nm nm_side2, and that last one needs
  nm nm_ring again: the second solution is left out after nm nm_side1 has been solved from
  nm nm_given1.  A premise that states nm nm_given1 is then none that the proof uses.\<close>
axiomatization nm_ring :: "nat nm" and nm_side1 :: "nat nm" and nm_side2 :: "nat nm"
  and nm_given1 :: "nat nm"
where nm_ring_test: "nm_test 5 \<Longrightarrow> nm nm_ring"
  and nm_ring_sides: "nm nm_side1 \<Longrightarrow> nm nm_side2 \<Longrightarrow> nm nm_ring"
  and nm_side1_given: "nm nm_given1 \<Longrightarrow> nm nm_side1"
  and nm_side2_ring: "nm nm_ring \<Longrightarrow> nm nm_side2"
declare nm_ring_test [concept_intro!] nm_ring_sides [concept_intro!]
  nm_side1_given [concept_intro!] nm_side2_ring [concept_intro!]

ML \<open>
structure Trigger_Test =
struct
  val ctxt = \<^context>;
  val thy = \<^theory>;
  (*a block that declares constants after this one reads in its own context*)
  fun reading c = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic c);
  fun states_in c expected =
    exists (fn prop => Pattern.equiv (Proof_Context.theory_of c) (prop, reading c expected));
  val read = reading ctxt;
  val states = states_in ctxt;
  fun check_name c name th =
    let val named = the_single (Sledgehammer_Util.thms_of_name c name) in
      if Pattern.equiv (Proof_Context.theory_of c) (Thm.prop_of th, Thm.prop_of named) then ()
      else error (cat_lines [name, Thm.string_of_thm c th, Thm.string_of_thm c named]);
      \<^assert> (null (Thm.hyps_of th) andalso null (Thm.hyps_of named))
    end;
  fun check c ({prop, thm, name, ...}: Sledgehammer_MePo.candidate) =
    let
      val _ = \<^assert> (not (Lazy.is_finished thm));
      val text = name ();
      val _ = \<^assert> (not (Lazy.is_finished thm));
      val th = Lazy.force thm;
    in \<^assert> (prop aconv Thm.prop_of th); check_name c text th; prop end;
  (*the trigger's offers, checked*)
  fun offered_from c {facts, new_accepted, accepted} news rels hs goal =
    Concept_Fact.trigger {ctxt = c, hyp_ts = hs, concl_t = goal, new_consts = news,
      rel_consts = Symtab.map (K (K [])) (Symtab.make_set rels), accepted = accepted,
      new_accepted = new_accepted, facts = facts}
    |> map (check c);
  (*a fact that MePo accepted*)
  fun accepted_fact c stature s =
    ((K "f", (stature, ATP_Problem_Generate.General)),
      Skip_Proof.make_thm (Proof_Context.theory_of c) (reading c s));
  (*the offers in the call after the round that accepted new_accepted*)
  fun later c news rels new_accepted earlier =
    offered_from c
      {facts = [], new_accepted = new_accepted, accepted = rev new_accepted @ earlier}
      news rels [];
  (*in the first call where news = rels, else after the round that accepted nm_given*)
  fun offered c news rels hs goal =
    let
      val accepted =
        if news = rels then []
        else [((K "nm_given", (ATP_Problem_Generate.Global, ATP_Problem_Generate.General)),
          @{thm nm_given})];
    in
      offered_from c {facts = [], new_accepted = accepted, accepted = accepted} news rels hs goal
    end;
  fun initial hs goal =
    let val names = fold Term.add_const_names (goal :: hs) [] @ fold Term.add_free_names (goal :: hs) []
    in offered ctxt names names hs goal end;
  fun selected s =
    let
      val st = Goal.init (Thm.cterm_of ctxt (read s));
      val (_, hs, goal) = ATP_Util.strip_subgoal st 1 ctxt;
      fun from_trigger (((name, _), th), Sledgehammer_MePo.From_Trigger) =
            (check_name ctxt name th; Thm.prop_of th)
        | from_trigger _ = error "unexpected fact in an empty pool";
    in
      Sledgehammer_MePo.mepo_suggested_facts_with_origin ctxt
        (Sledgehammer_Commands.default_params thy []) 32 NONE hs goal [] |> map from_trigger
    end;
end;

local
  open Trigger_Test;
  val loose = read "\<And>x. nm_test x \<Longrightarrow> nm nm_base \<and> nm_test x";
  val view = \<^const_name>\<open>nm_pair.side\<close> and head = \<^const_name>\<open>nm_pair0\<close>;
  fun under_view news rels = offered ctxt news rels [] (read "nm_pair nm_pair0");
  val side = states "nm (nm_pair.side nm_pair0)";
  fun tie ps =
    let fun gives disj = states ("(\<forall>k. nm_test k) \<Longrightarrow> " ^ disj ^ " \<Longrightarrow> nm nm_target") ps
    in gives "nm_test 1 \<and> nm_q 1 \<or> nm_q 3 \<and> nm_q 2" orelse
      gives "nm_q 3 \<and> nm_q 2 \<or> nm_test 1 \<and> nm_q 1" end;
in
  val _ = \<^assert> (tie (selected "nm nm_target"));
  val _ = \<^assert> (tie (initial [] (read "nm nm_target")));
  val _ = \<^assert> (states "nm_test 1 \<Longrightarrow> nm (nm_child (nm_wrap 1))"
    (initial [read "nm nm_unknown"] (read "nm (nm_child (nm_wrap 1))")));
  val _ = \<^assert> (null (selected "nm nm_unknown"));
  val _ = \<^assert> (states "nm nm_base" (selected "nm nm_base"));
  val _ = \<^assert> (states "nm (nm_map Suc)" (initial [] (read "nm (nm_map (\<lambda>x. Suc x))")));
  val _ = \<^assert> (member (op aconv) (initial [read "\<forall>k. nm_test k"] (read "nm nm_target"))
    (read "((\<forall>k. nm_test k) \<Longrightarrow> nm_q 1) \<Longrightarrow> (\<forall>k. nm_test k) \<Longrightarrow> nm nm_target"));
  val _ = \<^assert> (not (states "nm (nm_plain Suc) \<Longrightarrow> nm (nm_plain Suc)"
    (initial [read "nm (nm_plain (\<lambda>x. Suc x))"] (read "nm (nm_plain Suc)"))));
  val _ = \<^assert> (states "nm_test ?x \<Longrightarrow> nm (nm_wrap ?x)"
    (selected "\<And>x. nm_test x \<Longrightarrow> nm (nm_wrap x)"));
  val _ = \<^assert> (states "nm_test ?n \<Longrightarrow> nm (nm_wrap ?n)"
    (selected "nm_test ?n \<Longrightarrow> nm (nm_wrap ?n)"));
  val _ = \<^assert> (states "nm nm_base"
    (initial (Logic.strip_assums_hyp loose) (Logic.strip_assums_concl loose)));
  val _ = \<^assert> (states "nm_test 5 \<Longrightarrow> nm nm_ring"
    (initial [read "nm nm_given1"] (read "nm nm_ring")));
  val _ = \<^assert> (states "nm_test 1 \<or> nm_test 2 \<Longrightarrow> nm nm_alt"
    (initial [] (read "nm nm_alt")));
  val _ = \<^assert> (states "nm (?G :: ?'a nm) \<Longrightarrow> nm (nm_child ?G)"
    (initial [read "nm_test 9", read "nm (?G :: ?'a nm)"] (read "nm (nm_child (?G :: ?'a nm))")));
  val _ = \<^assert> (states "nm (nm_more.nm nm_big)" (initial [] (read "nm_more nm_big")));
  (*the major projection was tried with its term: its view, relevant later, does not try it again*)
  val _ =
    let
      val goal = read "nm_more nm_big";
      val major_view = #1 (dest_Const (Term.head_of (Syntax.read_term ctxt "nm_more.nm nm_big")));
      val names = fold Term.add_const_names [goal] [];
    in \<^assert> (null (offered ctxt [major_view] (major_view :: names) [] goal)) end;
  val _ = \<^assert> (not (side (under_view [head] [head])));
  val _ = \<^assert> (side (under_view [view] [head, view]));
end;
\<close>

text \<open>When the rules leave variables, replay must recover them, not fix them as inputs.\<close>
ML_val \<open>
local
  open Trigger_Test;
  val off = Config.put Concept_Search.instantiate_rule_variables false \<^context>;
  fun run c hs goal =
    let val names = fold Term.add_const_names (goal :: hs) []
    in offered c names names hs goal end;
  val ps = run \<^context> [] \<^prop>\<open>nm nm_choice\<close>;
  val hs = [\<^prop>\<open>nm_test 0\<close>, \<^prop>\<open>nm nm_unknown\<close>];
in
  val _ = \<^assert> (states "nm_q ?j \<or> nm_test ?i \<Longrightarrow> nm nm_choice" ps orelse
    states "nm_test ?i \<or> nm_q ?j \<Longrightarrow> nm nm_choice" ps);
  val _ = \<^assert> (states ("(nm nm_unknown \<Longrightarrow> nm_test ?i) \<Longrightarrow> " ^
    "nm nm_unknown \<Longrightarrow> nm (nm_left nm_unknown)")
    (run off hs \<^prop>\<open>nm (nm_left nm_unknown)\<close>));
  val _ = \<^assert> (not (null (run off
    [\<^prop>\<open>nm_q 0 \<Longrightarrow> (\<And>x. nm_q x)\<close>, \<^prop>\<open>nm_q 1\<close>] \<^prop>\<open>nm nm_hhf\<close>)));
end
\<close>

concept 'a nm_src = elems :: "'a set"
concept 'a nm_ref = "'a nm_src" + copy: "'a nm" where carrier = elems
axiomatization nm_r :: "nat nm_src" where nm_refined: "nm_ref nm_r"
declare nm_refined [concept_intro]

ML_val \<open>
local
  open Trigger_Test;
  val view = \<^const_name>\<open>nm_ref.copy\<close> and head = \<^const_name>\<open>nm_r\<close>;
  fun projected news rels = offered \<^context> news rels [] \<^prop>\<open>nm_ref nm_r\<close>
    |> member (op aconv);
in
  val _ = \<^assert> (not (projected [head] [head] \<^prop>\<open>nm (nm_ref.copy nm_r)\<close>));
  val _ = \<^assert> (projected [view] [head, view] \<^prop>\<open>nm (nm_ref.copy nm_r)\<close>);
end
\<close>

concept_instance nm_all: "'a nm" where carrier = "UNIV" by -

text \<open>Take the actual type arguments from MePo, without an occurrence of the instance
  among the terms scanned by the trigger.\<close>
ML_val \<open>
local
  open Trigger_Test;
  val props = Unsynchronized.ref [] : term list Unsynchronized.ref;
  fun collect ({new_consts, rel_consts, accepted, new_accepted, ...}:
      Sledgehammer_MePo.trigger_input) =
    let
      val offered = Concept_Fact.trigger {ctxt = \<^context>, new_consts = new_consts,
        rel_consts = rel_consts, accepted = accepted, new_accepted = new_accepted, facts = [],
        hyp_ts = [], concl_t = \<^prop>\<open>True\<close>};
    in Unsynchronized.change props (append (map (check \<^context>) offered)); [] end;
  val c = Context.proof_map (Sledgehammer_MePo.add_trigger "concept_fact" collect) \<^context>;
  val _ = Sledgehammer_MePo.mepo_suggested_facts_with_origin c
    (Sledgehammer_Commands.default_params \<^theory> []) 12 NONE []
    \<^prop>\<open>nm (nm_all :: nat nm) \<and> nm (nm_all :: bool nm)\<close> [];
in
  val _ = \<^assert> (member (op aconv) (!props) \<^prop>\<open>nm (nm_all :: nat nm)\<close>);
  val _ = \<^assert> (member (op aconv) (!props) \<^prop>\<open>nm (nm_all :: bool nm)\<close>);
end
\<close>

text \<open>A chained fact without schematic variables is a premise of the goal, and the name states it
  where the search uses it.  A closed compound structure term of an accepted fact is tried in the
  call after the round that accepted the fact, once, unless an earlier call walked it; a term with
  a schematic variable is not taken from a fact.\<close>

axiomatization nm_prop :: "nat nm \<Rightarrow> bool" and nm_fed :: "nat nm"

ML_val \<open>
local
  open Trigger_Test;
  (*read where nm_prop and nm_fed are declared*)
  val read = reading \<^context> and states = states_in \<^context>;
  val fact = accepted_fact \<^context>;
  val chained = fact ATP_Problem_Generate.Chained "nm nm_fed";
  (*a premise, it would give nm nm_fed*)
  val schematic = fact ATP_Problem_Generate.Chained "nm nm_fed \<and> nm_prop (?G :: nat nm)";
  val from_chained = fact ATP_Problem_Generate.Chained "nm_prop (nm_child nm_base)";
  val local_fact = fact ATP_Problem_Generate.Local "nm_prop (nm_child nm_base)";
  val again = fact ATP_Problem_Generate.Local "nm_test 1 \<and> nm_prop (nm_child nm_base)";
  val projected = fact ATP_Problem_Generate.Local "nm_prop (nm_more.nm nm_big)";
  val big = fact ATP_Problem_Generate.Local "nm_more nm_big";
  (*nm_mapped would prove its term*)
  val lemma = fact ATP_Problem_Generate.Global "nm_prop (nm_map ?f)";
  val names = [\<^const_name>\<open>nm_prop\<close>, \<^const_name>\<open>nm_child\<close>, \<^const_name>\<open>nm_fed\<close>,
    \<^const_name>\<open>nm_base\<close>, \<^const_name>\<open>nm_test\<close>];
  fun first facts goal =
    offered_from \<^context> {facts = facts, new_accepted = [], accepted = []} names names []
      (read goal);
  (*a later call without new constants*)
  fun next_call new_accepted earlier goal =
    later \<^context> [] names new_accepted earlier (read goal);
  val child = "nm (nm_child nm_fed)";
in
  val _ = \<^assert> (states ("nm nm_fed \<Longrightarrow> " ^ child) (first [chained] "nm_prop (nm_child nm_fed)"));
  val _ = \<^assert> (not (exists (fn p => Logic.strip_imp_concl p aconv read child)
    (first [] "nm_prop (nm_child nm_fed)")));
  val _ = \<^assert> (eq_set (op aconv)
    (first [schematic] "nm_prop (nm_child nm_fed)", first [] "nm_prop (nm_child nm_fed)"));
  val _ = \<^assert> (states "nm (nm_child nm_base)" (first [from_chained] "nm_test 0"));
  val _ = \<^assert> (not (states "nm (nm_child nm_base)" (first [] "nm_test 0")));
  val _ = \<^assert> (states "nm (nm_child nm_base)" (next_call [local_fact] [] "nm_test 0"));
  val _ = \<^assert> (null (next_call [local_fact] [] "nm_prop (nm_child nm_base)"));
  val _ = \<^assert> (null (next_call [again] [local_fact] "nm_test 0"));
  val _ = \<^assert> (null (next_call [projected] [] "nm_more nm_big"));
  (*a fact gives no atomic subterm, and a name without MePo's types no term: no route walked
    nm_big here*)
  val _ = \<^assert> (states "nm (nm_more.nm nm_big)" (next_call [projected] [big] "nm_test 0"));
  val _ = \<^assert> (null (next_call [lemma] [] "nm_test 0"));
end
\<close>

axiomatization where nm_entails: "nm G \<Longrightarrow> nm_other G"
declare nm_entails [concept_intro]

ML_val \<open>
local
  open Trigger_Test;
  val head = \<^const_name>\<open>nm_base\<close> and pred = \<^const_name>\<open>nm_other\<close>;
  fun test news rels = offered \<^context> news rels [] (read "nm nm_base");
  val ancestor = states "nm_other nm_base";
in
  val _ = \<^assert> (not (ancestor (test [head] [head])));
  val _ = \<^assert> (ancestor (test [pred] [head, pred]));
  val _ = \<^assert> (null (test [\<^const_name>\<open>nm_test\<close>] [head, pred, \<^const_name>\<open>nm_test\<close>]));
  (*The head already gave the concept and its major parent.*)
  val _ = \<^assert> (null (test [\<^const_name>\<open>nm\<close>] [head, \<^const_name>\<open>nm\<close>]));
  val _ = \<^assert> (null (test [\<^const_name>\<open>concept\<close>] [head, \<^const_name>\<open>concept\<close>]));
  (*a predicate relevant later tries the terms of an earlier fact, not their atomic subterms;
    without MePo's types nm_base gives no named term here*)
  val _ =
    let
      val fact = accepted_fact \<^context> ATP_Problem_Generate.Local;
      val names = [pred, \<^const_name>\<open>nm_prop\<close>, \<^const_name>\<open>nm_child\<close>, head,
        \<^const_name>\<open>nm_test\<close>];
      val ps = later \<^context> [pred] names [fact "nm_test 1"] [fact "nm_prop (nm_child nm_base)"]
        (read "nm_test 0");
    in \<^assert> (states "nm_other (nm_child nm_base)" ps andalso not (ancestor ps)) end;
end
\<close>

text \<open>A term that an earlier call walked, as a named term or along a declared view, is no new
  term of an accepted fact.\<close>

ML_val \<open>
local
  open Trigger_Test;
  val view = \<^const_name>\<open>nm_ref.copy\<close> and head = \<^const_name>\<open>nm_r\<close>;
  val accepted = [accepted_fact \<^context> ATP_Problem_Generate.Global "nm (nm_ref.copy nm_r)"];
in
  val _ = \<^assert> (null (later \<^context> [] [head, view] accepted [] \<^prop>\<open>nm_ref nm_r\<close>));
end
\<close>

concept_instance nm_mi: "nat nm_more" where carrier = "UNIV" extra = "0" by -

text \<open>A relevant constant is named where it is a structure term at MePo's types, an instance
  or not; a constant with a parameter is not.\<close>

axiomatization nm_poly :: "'a nm" where nm_poly_given: "nm nm_poly"
  and nm_undef: "nm (undefined :: nat nm)"
declare nm_poly_given [concept_intro] nm_undef [concept_intro]

ML_val \<open>
local
  open Trigger_Test;
  val read = reading \<^context> and states = states_in \<^context>;
  (*the relevant constants of a goal, with MePo's types*)
  fun relevant goal =
    let
      val rels = Unsynchronized.ref Symtab.empty;
      fun collect ({rel_consts, ...}: Sledgehammer_MePo.trigger_input) = (rels := rel_consts; []);
      val _ = Sledgehammer_MePo.mepo_suggested_facts_with_origin
        (Context.proof_map (Sledgehammer_MePo.add_trigger "concept_fact" collect) \<^context>)
        (Sledgehammer_Commands.default_params \<^theory> []) 12 NONE [] (read goal) [];
    in ! rels end;
  fun call rels news accepted new_accepted =
    Concept_Fact.trigger {ctxt = \<^context>, hyp_ts = [], concl_t = read "nm_test 0",
      new_consts = news, rel_consts = rels, accepted = accepted, new_accepted = new_accepted,
      facts = []}
    |> map (check \<^context>);
  fun first rels = call rels (Symtab.keys rels) [] [];
  val mi = relevant "nm_test (nm_more.extra nm_mi)";
  val mi_fact = [accepted_fact \<^context> ATP_Problem_Generate.Global "nm (nm_more.nm nm_mi)"];
  val big = relevant "nm_test (nm_more.extra nm_big)";
  val projected = [accepted_fact \<^context> ATP_Problem_Generate.Global "nm (nm_more.nm nm_big)"];
  val base = relevant "nm_prop nm_base \<and> nm_other nm_base";
  val earlier = [accepted_fact \<^context> ATP_Problem_Generate.Local "nm_test 1"];
  val poly = first (relevant "nm (nm_poly :: nat nm) \<and> nm (nm_poly :: bool nm)");
  val undef = first (relevant "nm_prop undefined \<and> nm_test (nm_more.extra nm_big)");
in
  val _ = \<^assert> (states "nm (nm_more.nm nm_mi)" (first mi));
  val _ = \<^assert> (null (call mi [] mi_fact mi_fact));
  val _ = \<^assert> (states "nm_more nm_big" (first big) andalso
    states "nm (nm_more.nm nm_big)" (first big));
  (*a term walked as a named term is no new term of an accepted fact*)
  val _ = \<^assert> (null (call big [] projected projected));
  (*a predicate relevant later tries the named term for that predicate only*)
  val _ = \<^assert> (let val ps = call base [\<^const_name>\<open>nm_other\<close>] earlier []
    in states "nm_other nm_base" ps andalso not (states "nm nm_base" ps) end);
  val _ = \<^assert> (member (op aconv) poly \<^prop>\<open>nm (nm_poly :: nat nm)\<close> andalso
    member (op aconv) poly \<^prop>\<open>nm (nm_poly :: bool nm)\<close>);
  val _ = \<^assert> (states "nm (nm_more.nm nm_big)" undef andalso
    member (op aconv) undef \<^prop>\<open>nm (undefined :: nat nm)\<close>);
  val _ = \<^assert> (null (first (relevant "nm_prop (nm_wrap 1)")));
  val _ = \<^assert> (states "nm (nm_poly :: ?'a nm)" (first (relevant "nm (nm_poly :: ?'a nm)")));
end
\<close>

text \<open>A concept fact that a fact of the proof or of this theory in MePo's pool states already is
  passed over, and the other offers stay as they are: also where the fact is written otherwise
  up to beta-eta and the names of variables, or has no condition where the offer has one.  An
  instance of a more general fact is offered, and what a fact of another theory states.\<close>

ML_val \<open>
local
  open Trigger_Test;
  val read = reading \<^context>;
  val here = accepted_fact \<^context> ATP_Problem_Generate.Global;
  val other_theory = Theory.begin_theory ("Other_Theory", Position.none) [\<^theory>];
  fun elsewhere s =
    let val ((name, stature), th) = here s
    in ((name, stature), Skip_Proof.make_thm other_theory (Thm.prop_of th)) end;
  (*the offers that facts in the pool take away, the others being the same in the same order*)
  fun passed_over facts hs goal =
    let
      val names = fold Term.add_const_names (read goal :: map read hs) [];
      fun offers facts =
        offered_from \<^context> {facts = facts, new_accepted = [], accepted = []} names names
          (map read hs) (read goal);
      val without = offers [] and with_facts = offers facts;
      val (kept, gone) = List.partition (member (op aconv) with_facts) without;
    in \<^assert> (eq_list (op aconv) (kept, with_facts)); gone end;
  fun test facts hs goal expected =
    \<^assert> (eq_list (Pattern.equiv \<^theory>) (passed_over facts hs goal, map read expected));
  val wrap = "nm (nm_wrap 1)" and conditional = "nm_test 1 \<Longrightarrow> nm (nm_wrap 1)";
in
  val _ = test [here "nm nm_base"] [] "nm nm_base \<and> nm nm_alt" ["nm nm_base"];
  val _ = test [here "nm (nm_map (\<lambda>x. Suc x))"] [] "nm (nm_map Suc)" ["nm (nm_map Suc)"];
  val _ = test [here conditional] [] wrap [conditional];
  val _ = test [here wrap] [] wrap [conditional];
  val _ = test [here "nm_test ?k \<Longrightarrow> nm (nm_wrap ?k)"] ["nm_test ?n"] "nm (nm_wrap ?n)"
    ["nm_test ?n \<Longrightarrow> nm (nm_wrap ?n)"];
  val _ = test [here "nm_test 2 \<Longrightarrow> nm (nm_wrap 1)"] [] wrap [];
  val _ = test [here "nm (nm_map ?f)"] [] "nm (nm_map Suc)" [];
  val _ = test [here "nm (nm_wrap ?k)"] [] wrap [];
  val _ = test [elsewhere "nm nm_base"] [] "nm nm_base" [];
end
\<close>

text \<open>MePo selects a concept fact of the proof once, as the fact of its pool.\<close>

notepad
begin
  assume t: "nm_test 1"
  use_concept N: "nm (nm_wrap 1)" by (rule nm_wrapped [OF t])
  ML_val \<open>
    val goal = \<^prop>\<open>nm_prop (nm_wrap 1)\<close>;
    val origins =
      Sledgehammer_Fact.nearly_all_facts_of_context \<^context> false
        Sledgehammer_Fact.no_fact_override [] [] goal
      |> Sledgehammer_Fact.drop_duplicate_facts
      |> Sledgehammer_MePo.mepo_suggested_facts_with_origin \<^context>
        (Sledgehammer_Commands.default_params \<^theory> []) 64 NONE [] goal
      |> filter (fn ((_, th), _) => Thm.prop_of th aconv \<^prop>\<open>nm (nm_wrap 1)\<close>)
      |> map #2;
    val _ = \<^assert> (origins = [Sledgehammer_MePo.From_Pool]);
  \<close>
end

end
