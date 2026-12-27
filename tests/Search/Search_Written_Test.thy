(*the search on goals whose form differs from the way they are written, the distance on terms
  that presuppose concept facts, and the entailment to the predicate of all concepts: the cases
  that section 10 of the search plan asks for*)
theory Search_Written_Test
  imports Search_Test
begin

section \<open>A goal as it is written and its form\<close>

text \<open>A member of pam on a member of pam.  As it is written the goal stands under the key of
  the view, and the rule of the view and pam_grp, twice, prove it.  Its form is on pam.mon,
  twice: the entry that pam_grp has left under that key is written on pam.mon (grp.mon ?G) ?H
  and does not match it.  So the goal is proved as it is written, and its form alone is not
  (the example of 2.3 of the design, with pam for osub).\<close>

lemma
  fixes G :: "'a grp" and K1 K2 :: "'a set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun forms s = S.forms ctxt (fn ctxt' => S.search ctxt' NONE s);
    val written = "mon (grp.mon (pam.grp (pam.grp G K1) K2))";
    val form = "mon (pam.mon (pam.mon (grp.mon G) K1) K2)";
    val _ = S.expect
     [("a goal that only the way it is written proves",
        "found: " ^ written ^ " by grp.mon [(grp (pam.grp (pam.grp G K1) K2) by pam_grp " ^
          "[(grp (pam.grp G K1) by pam_grp)])]; conditions []",
        S.search ctxt (SOME 0) written),
      (*the trace prints the two as the user sees them, the views of major parents hidden*)
      ("its form", "mon (pam.grp (pam.grp G K1) K2) ~> mon (pam.mon (pam.mon G K1) K2)",
        forms written),
      ("the form alone is not proved", "no plan", S.search ctxt NONE form)];
  \<close>
  show ?thesis ..
qed

text \<open>A rule that leads from that form back to the goal as it was written.  Where it is
  registered its premise is brought into its form, which is its conclusion: such a rule is
  never tried, and the form alone is still not proved.\<close>

axiomatization where
  to_written: "mon (grp.mon (pam.grp (pam.grp G K1) K2)) \<Longrightarrow> mon (pam.mon (pam.mon (grp.mon G) K1) K2)"

declare to_written [concept_intro]

lemma
  fixes G :: "'a grp" and K1 K2 :: "'a set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val form = "mon (pam.mon (pam.mon (grp.mon G) K1) K2)";
    val _ = S.expect
     [("a rule from a form back to another way of writing it has no effect", "no plan",
        S.search ctxt NONE form),
      ("the trace names no goal: the rule is not tried", "",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE form))];
  \<close>
  show ?thesis ..
qed

text \<open>The same on gam, whose equation between the two members has conditions: nothing gives
  them where the rule is registered, and its premise stays as it is written.  In a proof that
  has the two conditions in hand, the premise has the form of the goal that is being proved: it
  is tried through its form only (4.5 of the search plan), that is, it waits for that goal;
  its own rules, here the rule of the view, are not tried.  This is the limit that the plan
  states: a rule from a form back to another way of writing it has no effect.\<close>

axiomatization where
  to_gam: "mon (grp.mon (gam.grp G H)) \<Longrightarrow> mon (gam.mon (grp.mon G) H)"

declare to_gam [concept_intro]

lemma
  fixes G :: "'a grp" and H :: "'a set"
  assumes g [concept_intro]: "grp G" and c [concept_intro]: "concept (gam.grp G H)"
    and c' [concept_intro]: "concept (gam.mon (grp.mon G) H)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [(*the goal; the premise of to_gam, the two conditions of the equation that are asked for
        where its form is made, and the goal of its form, which is the goal under way: five
        goals up to the first solution (the premise mon (grp.mon G) of gam_mon, which g gives
        along the view of the major parent, is discharged at the match).  That one leaves a
        condition, so the search goes on for solutions that tie: the goal of the form is tried
        in turn, and there the premise of to_gam is told once more, with the two conditions
        again; its form is the goal of the form, which is under way.  Eight goals.  Tried in
        full, the premise would tell grp (gam.grp G H) besides*)
      ("the premise of the rule is tried through its form only",
        "8 goals, found: mon (gam.mon (grp.mon G) H) by gam_mon " ^
          "[cond H \<subseteq> mon.carrier (grp.mon G)]; " ^
          "conditions [H \<subseteq> mon.carrier (grp.mon G)]",
        S.counted ctxt "mon (gam.mon (grp.mon G) H)"),
      (*the trace does not tell of a goal tried through its form only (the owner, 2026-12-05)*)
      ("the trace is silent about it", "",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE "mon (gam.mon (grp.mon G) H)"))];
  \<close>
  show ?thesis ..
qed

text \<open>The goal of a form must be solved without conditions where the goal that leads to it
  must: else a solution of it that leaves a condition would come up through the step.\<close>

lemma
  fixes G :: "'a grp" and H :: "'a set"
  assumes g [concept_intro]: "grp G" and c [concept_intro]: "concept (gam.grp G H)"
    and c' [concept_intro]: "concept (gam.mon (grp.mon G) H)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun unconditional s =
      (case Concept_Search.search_unconditional Concept_Search.no_closing ctxt (S.goal ctxt s) of
        SOME d => S.derivation ctxt (#derivation d)
      | NONE => "none");
    val _ = S.expect
     [(*gam_mon leaves a condition on the goal of the form*)
      ("with a condition",
        "found: mon (grp.mon (gam.grp G H)) by form [(mon (gam.mon (grp.mon G) H) by gam_mon " ^
          "[cond H \<subseteq> mon.carrier (grp.mon G)])]; " ^
          "conditions [H \<subseteq> mon.carrier (grp.mon G)]",
        S.search ctxt NONE "mon (grp.mon (gam.grp G H))"),
      ("without conditions: the goal of the form may leave none either", "none",
        unconditional "mon (grp.mon (gam.grp G H))")];
  \<close>
  show ?thesis ..
qed


text \<open>The same inside a search that may leave conditions.  The rule by_rel leaves the variable
  H, which gets its value from the fact rel in hand; a premise with such a value must be solved
  without conditions.  Here it is mon of the view of a member of gam: only its form proves it,
  and gam_mon leaves a condition there.  So the value is of no use.\<close>

axiomatization target :: "'a grp \<Rightarrow> 'a grp" and rel :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
  where by_rel: "mon (grp.mon H) \<Longrightarrow> rel H (target G) \<Longrightarrow> cgrp (target G)"

declare by_rel [concept_intro]

lemma
  fixes G :: "'a grp" and K :: "'a set"
  assumes g [concept_intro]: "grp G" and c [concept_intro]: "concept (gam.grp G K)"
    and c' [concept_intro]: "concept (gam.mon (grp.mon G) K)"
    and rel: "rel (gam.grp G K) (target G)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("a premise at a value is not solved by a goal of its form that leaves a condition",
        "no plan",
        S.result ctxt
          (Concept_Search.search {max_distance = NONE, closing = Concept_Search.lookup_only} ctxt
            (S.goal ctxt "cgrp (target G)")))];
  \<close>
  show ?thesis ..
qed

text \<open>The counter-case: the value is a member of pam, and the premise is proved as it is written,
  without conditions.\<close>

lemma
  fixes G :: "'a grp" and K :: "'a set"
  assumes g [concept_intro]: "grp G" and rel: "rel (pam.grp G K) (target G)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("a premise at a value that is proved without conditions",
        "found: cgrp (target G) by by_rel [(mon (grp.mon (pam.grp G K)) by grp.mon " ^
          "[(grp (pam.grp G K) by pam_grp)]), " ^
          "cond rel (pam.grp G K) (target G) = True]; conditions []",
        S.result ctxt
          (Concept_Search.search {max_distance = NONE, closing = Concept_Search.lookup_only} ctxt
            (S.goal ctxt "cgrp (target G)")))];
  \<close>
  show ?thesis ..
qed


section \<open>A rule whose premise is its goal written larger\<close>

text \<open>two has two structures of kc; the instance pk.two A B has A as its l and B as its r, so
  two.l (pk.two a x) is a to the selector Simpset, whatever x is.  The rule grow has as its
  premise its own conclusion with b written larger: each use writes the goal anew, and the
  form stays kc a.  A goal whose form is that of a goal under way on its branch is tried
  through its form only (4.5 of the search plan): the premise of grow gets no step of grow.
  The top goal has a solution that leaves a condition, so the search goes on to collect the
  solutions that tie; it ends after 9 goals.  (Tried in full after a wait, the premise grew to
  the bound of the depth: 2549 goals.)\<close>

concept 'a kc = kv :: 'a
concept 'a two = l: "'a kc" + r: "'a kc"

setup \<open>fn thy =>
  let
    val a = TFree ("'a", \<^sort>\<open>type\<close>);
    val ctxt = Proof_Context.init_global thy |> Variable.declare_typ a;
    val T = Syntax.read_typ ctxt "'a kc";
    val ([A, B], ctxt) =
      Proof_Context.add_fixes
        [(Binding.name "A", SOME T, NoSyn), (Binding.name "B", SOME T, NoSyn)] ctxt;
  in
    Concept_Type.define_instance ctxt
      {family = NONE, name = Binding.qualify true "pk" (Binding.name "two"), define = true,
       concept = ([a], \<^type_name>\<open>two\<close>), params = [Free (A, T), Free (B, T)],
       where_ =
        [(true, ([("l", Position.none)], "A")), (true, ([("r", Position.none)], "B"))],
       premises = [], conditions = NONE} thy
    |> (fn {define, ...} => define [] thy) |> snd
  end\<close>

axiomatization top :: "'a kc \<Rightarrow> 'a kc \<Rightarrow> 'a kc" and wish :: "'a kc \<Rightarrow> bool"
  where grow: "kc (two.l (pk.two a (two.l (pk.two a b)))) \<Longrightarrow> kc (two.l (pk.two a b))"
    and top_kc: "kc (two.l (pk.two a b)) \<Longrightarrow> wish a \<Longrightarrow> kc (top a b)"

declare grow [concept_intro] and top_kc [concept_intro]

lemma
  fixes a b :: "'a kc"
  assumes k [concept_intro]: "kc a"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun forms s = S.forms ctxt (fn ctxt' => S.search ctxt' NONE s);
    val _ = S.expect
     [("a rule that writes its goal larger is tried once",
        "9 goals, found: kc (Search_Written_Test.top a b) by top_kc [(kc (two.l (pk.two a b)) " ^
          "by form [(kc a by k)]), cond wish a]; conditions [wish a]",
        S.counted ctxt "kc (top a b)"),
      (*the second way of writing the goal is tried through its form only, which the count of
        goals above pins; the trace does not tell of it (the owner, 2026-12-05).  The trace
        prints the view l on its structure in the notation of concepts*)
      ("the trace tells of the first way of writing the goal alone",
        "kc l\<^bsub>pk.two a b\<^esub> ~> kc a",
        forms "kc (top a b)"),
      ("the goal of the rule alone",
        "8 goals, found: kc (two.l (pk.two a b)) by form [(kc a by k)]; conditions []",
        S.counted ctxt "kc (two.l (pk.two a b))")];
  \<close>
  show ?thesis ..
qed


section \<open>The distance on a term that presupposes a concept fact\<close>

text \<open>5.2 of the search plan.  The concept distance of a rule on a goal counts the levels from
  the concept of the rule to that of the goal, or to a concept that the term of the goal
  presupposes and that gives the concept of the goal, whichever is fewer.

  cm and xm are two refinements of mon; l1, l2 and xx go on from cm, and xx also assumes xm.
  The instance nx.xm is declared as xm, so its term presupposes xm of it; xm does not give cm.
  On the goal cm nx.xm the rule A of l1 is one level away and the rule B of xx three: the
  levels from xx to the presupposed xm, one, do not count, since xm does not give the goal.\<close>

concept 'a cm = "'a mon" + assumes cm_comm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"
concept 'a xm = "'a mon"
  + assumes xm_cancel: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = x \<Longrightarrow> y = one"
concept 'a l1 = "'a cm" + assumes l1_a: "mult one one = one"
concept 'a l2 = "'a l1" + assumes l2_a: "one \<in> carrier \<Longrightarrow> mult one one \<in> carrier"
concept 'a xx = "'a l2" + assumes xx_xm: "xm \<S>"

text \<open>am and cc are two refinements of cm; y1, y2 and yy go on from am, and yy also assumes cc:
  the block is no tree.  The instance ny.am is declared as am.  On the goal cm ny.am the rule
  of yy is two levels away, by cc; counted to the presupposed am it would be three.\<close>

concept 'a am = "'a cm" + assumes am_idem: "x \<in> carrier \<Longrightarrow> mult x x = x"
concept 'a cc = "'a cm"
  + assumes cc_cancel: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = x \<Longrightarrow> y = one"
concept 'a y1 = "'a am" + assumes y1_a: "mult one one = one"
concept 'a y2 = "'a y1" + assumes y2_a: "one \<in> carrier \<Longrightarrow> mult one one \<in> carrier"
concept 'a yy = "'a y2" + assumes yy_cc: "cc \<S>"

setup \<open>fn thy =>
  let
    fun instance (q, n) concept thy' =
      Concept_Type.define_instance (Proof_Context.init_global thy)
        {family = NONE, name = Binding.qualify true q (Binding.name n), define = true,
         concept = ([\<^typ>\<open>nat\<close>], concept), params = [],
         where_ =
          map (fn (x, t) => (true, ([(x, Position.none)], t)))
           [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0")],
         premises = [], conditions = NONE} thy'
      |> (fn {define, ...} => define [] thy') |> snd;
  in
    (*the type of a refinement is an abbreviation: the concept is named by its full name*)
    thy |> instance ("nx", "xm") "Search_Written_Test.xm"
    |> instance ("ny", "am") "Search_Written_Test.am"
    |> instance ("nz", "am") "Search_Written_Test.am"
    |> instance ("nw", "am") "Search_Written_Test.am"
  end\<close>

axiomatization pP :: bool and pQ :: bool and pR :: bool and pS :: bool and pT :: bool
    and pU :: bool
  where am_cc: "am nw.am \<Longrightarrow> pT \<Longrightarrow> cc nw.am"
    and am_u: "pU \<Longrightarrow> am nw.am"
    and A: "pP \<Longrightarrow> l1 nx.xm"
    and B: "pQ \<Longrightarrow> xx nx.xm"
    and C: "pR \<Longrightarrow> yy ny.am"
    and D: "pS \<Longrightarrow> cc nz.am"

declare A [concept_intro] and B [concept_intro] and C [concept_intro] and D [concept_intro]
declare am_cc [concept_intro] and am_u [concept_intro]

ML \<open>
  val ctxt = \<^context>;
  val _ = S.expect
   [("a presupposed concept that does not give the goal is not counted to",
      "found: cm nx.xm by A [cond pP]; conditions [pP]", S.search ctxt NONE "cm nx.xm"),
    (*an unsafe rule leaps one more than its concept distance*)
    ("the rule one level away, within 1", "no plan", S.search ctxt (SOME 1) "cm nx.xm"),
    ("the rule one level away, within 2",
      "found: cm nx.xm by A [cond pP]; conditions [pP]", S.search ctxt (SOME 2) "cm nx.xm"),
    (*nz.am, another instance declared as am, presupposes am of itself and so cm, which gives
      the goal mon nz.am.  The rule D of cc, a concept beside am, is counted to cm: one level,
      where cc is two levels from mon*)
    ("a presupposed concept that gives the goal is counted to, within 1", "no plan",
      S.search ctxt (SOME 1) "mon nz.am"),
    ("a presupposed concept that gives the goal is counted to, within 2",
      "found: mon nz.am by D [cond pS]; conditions [pS]", S.search ctxt (SOME 2) "mon nz.am"),
    (*5.3 of the search plan.  nw.am, declared as am, presupposes am of itself.  The rule
      am_cc of the goal cc nw.am has the premise am nw.am, which the goal does not give (am is
      beside cc) and its term presupposes: the premise stays at the distance of the goal.  So
      the two unsafe rules leave their conditions at the distances 1 and 1; were the premise
      one leap further, at 1 and 2*)
    ("a premise that the term of the goal presupposes keeps the distance, within 1", "no plan",
      S.search ctxt (SOME 1) "cc nw.am"),
    ("a premise that the term of the goal presupposes keeps the distance, within 2",
      "found: cc nw.am by am_cc [(am nw.am by am_u [cond pU]), cond pT]; conditions [pU, pT]",
      S.search ctxt (SOME 2) "cc nw.am"),
    ("the shortest way in a block that is no tree, within 2", "no plan",
      S.search ctxt (SOME 2) "cm ny.am"),
    ("the shortest way in a block that is no tree, within 3",
      "found: cm ny.am by C [cond pR]; conditions [pR]", S.search ctxt (SOME 3) "cm ny.am")];
\<close>


section \<open>The entailment to the predicate of all concepts\<close>

text \<open>Section 2, item 4 of the search plan.  The step to the predicate concept is one level
  from the concept that owns the type; a refinement reaches it through that concept.  A step
  across the view of a major parent adds no distance, so a rule on mon of the view of a
  structure of grp is as near to the predicate as one on the predicate itself.\<close>

axiomatization f1 :: "nat \<Rightarrow> nat grp" and f2 :: "nat \<Rightarrow> nat grp" and f3 :: "nat \<Rightarrow> nat grp"
    and r :: "nat \<Rightarrow> bool" and s :: "nat \<Rightarrow> bool" and p :: "nat \<Rightarrow> bool" and q :: "nat \<Rightarrow> bool"
    and r' :: "nat \<Rightarrow> bool"
  where R1: "r x \<Longrightarrow> grp (f1 x)"
    and S1: "s x \<Longrightarrow> cgrp (f1 x)"
    and P1: "p x \<Longrightarrow> mon (grp.mon (f1 x))"
    and Q1: "q x \<Longrightarrow> concept (f1 x)"
    and R2: "r x \<Longrightarrow> grp (f2 x)"
    and S2: "s x \<Longrightarrow> cgrp (f2 x)"
    and R3: "r' x \<Longrightarrow> grp (f3 x)"
    and Q3: "q x \<Longrightarrow> concept (f3 x)"

declare R1 [concept_intro] and S1 [concept_intro] and P1 [concept_intro] and Q1 [concept_intro]
declare R2 [concept_intro] and S2 [concept_intro]
declare R3 [concept_intro!] and Q3 [concept_intro]

ML \<open>
  val ctxt = \<^context>;
  fun conditions s =
    (case
      Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt
        (S.goal ctxt s)
     of
      S.I.Found {value, ...} => commas (S.tidied_found' true ctxt value)
    | S.I.Failed _ => "none");
  val _ = S.expect
   [(*the rule on the predicate and the one on mon of the view tie; grp is one level further,
      cgrp two*)
    ("rules on the predicate, on a view, on the owner and on a refinement", "p a \<or> q a",
      conditions "concept (f1 a)"),
    (*the owner is nearer than its refinement*)
    ("rules on the owner and on a refinement", "r a", conditions "concept (f2 a)"),
    (*a rule on the owner that the user marks as safe leaps its one level, as an unsafe rule on
      the predicate itself leaps one*)
    ("a safe rule on the owner and an unsafe one on the predicate", "q a \<or> r' a",
      conditions "concept (f3 a)")];
\<close>


section \<open>A goal whose form another search of the call has proved\<close>

text \<open>4.3 of the search plan.  law G and lav G are la G to the selector Simpset.  The top rule
  has two premises.  The form of the first needs cgrp (la G): the search inside proves it, for
  the call.  The second is cgrp (law G), whose form is that fact: it is under way while its rule
  law_h is tried, and the form of the premise of law_h needs cgrp (lz G).  The search inside for
  that uses lz_lav and meets cgrp (lav G), a goal whose form, cgrp (la G), is the form of a goal
  under way around it.  That the call has proved that form does not count, for a search takes no
  goal from another one: the goal cannot be told there, the premise of law_h is not given its
  form, and cgrp (law G) is solved through its form, by la_g.\<close>

axiomatization la :: "'a grp \<Rightarrow> 'a grp" and law :: "'a grp \<Rightarrow> 'a grp" and lav :: "'a grp \<Rightarrow> 'a grp"
    and lz :: "'a grp \<Rightarrow> 'a grp" and ac :: "'a grp \<Rightarrow> 'a set" and hc :: "'a grp \<Rightarrow> 'a set"
    and box :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp" and tt :: "'a grp \<Rightarrow> 'a grp"
  where law_eq: "law G = la G"
    and lav_eq: "lav G = la G"
    and ac_eq: "cgrp (la G) \<Longrightarrow> ac G = mon.carrier (grp.mon G)"
    and hc_eq: "cgrp (lz G) \<Longrightarrow> hc G = mon.carrier (grp.mon G)"
    and lz_lav: "cgrp (lav G) \<Longrightarrow> cgrp (lz G)"
    and la_g: "grp G \<Longrightarrow> cgrp (la G)"
    and law_h: "grp (box G (hc G)) \<Longrightarrow> cgrp (law G)"
    and box_grp: "grp G \<Longrightarrow> grp (box G A)"
    and tt_two: "grp (box G (ac G)) \<Longrightarrow> cgrp (law G) \<Longrightarrow> cgrp (tt G)"

text \<open>The rules are registered before the selector Simpset has the equations of law and lav:
  their premises stay as they are written.\<close>

declare la_g [concept_intro] and law_h [concept_intro] and box_grp [concept_intro]
declare tt_two [concept_intro] and lz_lav [concept_intro]

text \<open>A procedure of the selector Simpset on concept facts of grp and cgrp, as that of the
  base concept in concept_fact.ML: a concept fact that a search proves without conditions is
  true.\<close>

ML \<open>
  fun written_condition_proc ctxt ct =
    Concept_Fact.unconditional_fact
      (Concept_Search.simplifier (SOME (Config.get ctxt Concept_Type.condition_solver_step_limit)))
      ctxt (HOLogic.mk_Trueprop (Thm.term_of ct))
    |> Option.map (fn th => th RS @{thm Eq_TrueI});
\<close>

simproc_setup passive written_condition ("grp G" | "cgrp G") = \<open>K written_condition_proc\<close>

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset
  (Simplifier.add_proc \<^simproc>\<open>written_condition\<close>
    #> fold Simplifier.add_simp @{thms law_eq lav_eq ac_eq hc_eq}))\<close>

lemma
  fixes G :: "'a grp"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [(*box_grp solves the first premise as it is written; the second is solved through its
        form*)
      ("the result",
        "found: cgrp (tt G) by tt_two [(grp (box G (ac G)) by box_grp" ^
          "), (cgrp (law G) by form [(cgrp (la G) by la_g)])]; conditions []",
        S.search ctxt NONE "cgrp (tt G)"),
      (*no entry stands under the key of lav; la_g applies to the form of the goal.  Its
        premise grp G is no goal under construction in the first case and is one in the
        second*)
      ("a rule applies to the form of a goal, unless a premise of it is under construction",
        "true false",
        Bool.toString (Concept_Search.has_applicable_rule ctxt [] (S.goal ctxt "cgrp (lav G)")) ^
          " " ^
          Bool.toString
            (Concept_Search.has_applicable_rule ctxt [S.goal ctxt "grp G"]
              (S.goal ctxt "cgrp (lav G)"))),
      ("a goal whose form the call has proved is not told where that form is under way around",
        "grp (box G (ac G)) ~> grp (box G carrier\<^bsub>G\<^esub>); " ^
          "cgrp (law G) ~> cgrp (la G)",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE "cgrp (tt G)"))];
  \<close>
  show ?thesis ..
qed




section \<open>A goal that is tried through its form only, below an entry that other branches share\<close>

text \<open>pw G is pa G to the selector Simpset; the rules are registered before that equation
  enters it, so the premise of x1 stays as it is written.  rT needs cgrp (pa G) and cgrp (qx G).
  On the branch of a1 for the first, the premise cgrp (qx G) is entered below cgrp (pa G), and
  its rule x1 leads to cgrp (pw G), whose form is the goal under way: that goal is tried
  through its form only, waits for cgrp (pa G), which a2 proves, and is then proved by it.  So
  cgrp (qx G) is proved, also for the second premise of rT.  (Below a2 two goals stand,
  grp (lg G) and grp (lh G): the premise grp G of lh_r is discharged at the match, and with one
  goal fewer cgrp (pa G) would be proved before cgrp (pw G) is met.)  (A search that dropped the branch
  at cgrp (pw G) left cgrp (qx G) under way for good, and found no plan for tp, though it found
  one for tq, where the premises stand in the other order.)\<close>

axiomatization pa :: "'a grp \<Rightarrow> 'a grp" and pw :: "'a grp \<Rightarrow> 'a grp" and lg :: "'a grp \<Rightarrow> 'a grp"
    and lh :: "'a grp \<Rightarrow> 'a grp" and qx :: "'a grp \<Rightarrow> 'a grp" and tp :: "'a grp \<Rightarrow> 'a grp" and tq :: "'a grp \<Rightarrow> 'a grp"
    and wq :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp" and tk :: "'a grp \<Rightarrow> 'a grp"
    and tj :: "'a grp \<Rightarrow> 'a grp"
  where pw_eq: "pw G = pa G"
    and rT: "cgrp (pa G) \<Longrightarrow> cgrp (qx G) \<Longrightarrow> cgrp (tp G)"
    and rT': "cgrp (qx G) \<Longrightarrow> cgrp (pa G) \<Longrightarrow> cgrp (tq G)"
    and a1: "cgrp (qx G) \<Longrightarrow> cgrp (pa G)"
    and a2: "grp (lg G) \<Longrightarrow> cgrp (pa G)"
    and lg_r: "grp (lh G) \<Longrightarrow> grp (lg G)"
    and lh_r: "grp G \<Longrightarrow> grp (lh G)"
    and x1: "cgrp (pw G) \<Longrightarrow> cgrp (qx G)"
    and by_k: "cgrp (wq (pw G) K) \<Longrightarrow> cgrp (tk G)"
    and by_g: "cgrp (wq (pw G) G) \<Longrightarrow> cgrp (tj G)"
    and wq_pa: "grp G \<Longrightarrow> cgrp (wq (pa G) K)"

declare rT [concept_intro!] and rT' [concept_intro!] and a1 [concept_intro!]
declare a2 [concept_intro!] and lg_r [concept_intro!] and lh_r [concept_intro!]
declare x1 [concept_intro!]
declare by_k [concept_intro] and by_g [concept_intro] and wq_pa [concept_intro]

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset
  (Simplifier.add_simp @{thm pw_eq}))\<close>

lemma
  fixes G :: "'a grp"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun forms s = S.forms ctxt (fn ctxt' => S.search ctxt' NONE s);
    (*what a search finds, proved*)
    fun proved s =
      (case
        Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt
          (S.goal ctxt s)
       of
        S.I.Found {value, ...} =>
          \<^try>\<open>
            S.derivation ctxt (#derivation value) ^ " |- " ^
              S.show ctxt (Thm.prop_of (Concept_Search.prove ctxt value))
            catch exn => "RAISED " ^ Runtime.exn_message exn\<close>
      | S.I.Failed _ => "none");
    val _ = S.expect
     [("an entry below a goal under way is solved for every branch",
        "found: cgrp (tp G) by rT [(cgrp (pa G) by a2 [(grp (lg G) by lg_r [(grp (lh G) by " ^
          "lh_r)])]), (cgrp (qx G) by x1 [(cgrp (pw G) by form [(cgrp (pa G) by a2 [(grp (lg G) " ^
          "by lg_r [(grp (lh G) by lh_r)]" ^
          ")])])])]; conditions []",
        S.search ctxt NONE "cgrp (tp G)"),
      (*the goal on pw G is tried through its form only, as the derivation shows ("by form"); the
        trace does not tell of it*)
      ("the trace is silent about the goal on pw G", "", forms "cgrp (tp G)"),
      ("the same with the premises in the other order",
        "found: cgrp (tq G) by rT' [(cgrp (qx G) by x1 [(cgrp (pw G) by form [(cgrp (pa G) by " ^
          "a2 [(grp (lg G) by lg_r [(grp (lh G) by lh_r)])])])]), (cgrp (pa G) by a2 " ^
          "[(grp (lg G) by lg_r [(grp (lh G) by lh_r)])])]; conditions []",
        S.search ctxt NONE "cgrp (tq G)"),
      (*by_k leaves the variable K in its premise, a goal with a schematic variable that only
        its form proves: the rule of the step from the form must state that very goal, with
        the variable as it is, or the theorem of the derivation cannot be made*)
      ("a goal with a schematic variable that its form proves, and its theorem",
        "cgrp (tk G) by by_k [(cgrp (wq (pw G) ?K) by form [(cgrp (wq (pa G) ?K) by wq_pa" ^
          ")])] |- cgrp (tk G)",
        proved "cgrp (tk G)"),
      ("the same without a schematic variable",
        "cgrp (tj G) by by_g [(cgrp (wq (pw G) G) by form [(cgrp (wq (pa G) G) by wq_pa" ^
          ")])] |- cgrp (tj G)",
        proved "cgrp (tj G)")];
  \<close>
  show ?thesis ..
qed


section \<open>What makes a goal one that is tried through its form only\<close>

text \<open>Three points of 4.5 of the search plan, each with constants of its own.  In each, the
  rules are registered before the equation enters the selector Simpset.

  The mark is part of the key term.  pw2 G is pa2 G.  cgrp (pw2 G) is met first below
  cgrp (pa2 G), by f_r: there it is tried through its form only and waits in vain, for nothing
  else proves cgrp (pa2 G).  It is met again three steps deep on the branch of z_m, where no
  goal of its form is under way: there it is another goal, tried in full, and w_lit proves it.

  A goal that comes back to itself is the kernel's own case.  pv G is pb G.  cgrp (pv G) is met
  again below itself, by q_v and v_loop: it has the same key term and waits for itself; the
  trace shows that it is tried in full, once.  Taken for another goal of its form, it would
  wait for cgrp (pb G), which nothing proves, and cgrp (qv G) between the two would stay
  unsolved.  The rule rv shows it by its result: its first premise is solved by v_lit, its
  second, cgrp (qv G), by v_loop from the same.  The rule rv2 has the premises in the other
  order.

  The number of a form tells the hypotheses in force apart.  pw4 G is pa4 G.  The premise of
  h_r stands under the hypothesis hh: its form is that of the goal under way, but under one
  hypothesis more, so it is another goal and is tried in full.\<close>

axiomatization pa2 :: "'a grp \<Rightarrow> 'a grp" and pw2 :: "'a grp \<Rightarrow> 'a grp" and ym1 :: "'a grp \<Rightarrow> 'a grp"
    and ym2 :: "'a grp \<Rightarrow> 'a grp" and tz :: "'a grp \<Rightarrow> 'a grp"
    and pb :: "'a grp \<Rightarrow> 'a grp" and pv :: "'a grp \<Rightarrow> 'a grp" and qv :: "'a grp \<Rightarrow> 'a grp"
    and lg2 :: "'a grp \<Rightarrow> 'a grp" and tv :: "'a grp \<Rightarrow> 'a grp" and tv2 :: "'a grp \<Rightarrow> 'a grp"
    and pa4 :: "'a grp \<Rightarrow> 'a grp" and pw4 :: "'a grp \<Rightarrow> 'a grp" and hh :: bool
  where pw2_eq: "pw2 G = pa2 G"
    and w_lit: "grp G \<Longrightarrow> cgrp (pw2 G)"
    and f_r: "cgrp (pw2 G) \<Longrightarrow> cgrp (pa2 G)"
    and z_f: "cgrp (pa2 G) \<Longrightarrow> cgrp (tz G)"
    and z_m: "cgrp (ym1 G) \<Longrightarrow> cgrp (tz G)"
    and m1: "cgrp (ym2 G) \<Longrightarrow> cgrp (ym1 G)"
    and m2: "cgrp (pw2 G) \<Longrightarrow> cgrp (ym2 G)"
    and pv_eq: "pv G = pb G"
    and q_v: "cgrp (qv G) \<Longrightarrow> cgrp (pv G)"
    and v_loop: "cgrp (pv G) \<Longrightarrow> cgrp (qv G)"
    and v_lit: "grp (lg2 G) \<Longrightarrow> cgrp (pv G)"
    and lg2_r: "grp G \<Longrightarrow> grp (lg2 G)"
    and rv: "cgrp (pv G) \<Longrightarrow> cgrp (qv G) \<Longrightarrow> cgrp (tv G)"
    and rv2: "cgrp (qv G) \<Longrightarrow> cgrp (pv G) \<Longrightarrow> cgrp (tv2 G)"
    and pw4_eq: "pw4 G = pa4 G"
    and h_r: "(hh \<Longrightarrow> cgrp (pw4 G)) \<Longrightarrow> cgrp (pa4 G)"
    and w_lit4: "grp G \<Longrightarrow> cgrp (pw4 G)"

declare w_lit [concept_intro!] and f_r [concept_intro!] and z_f [concept_intro!]
declare z_m [concept_intro!] and m1 [concept_intro!] and m2 [concept_intro!]
declare q_v [concept_intro!] and v_loop [concept_intro!] and v_lit [concept_intro!]
declare lg2_r [concept_intro!] and h_r [concept_intro!] and w_lit4 [concept_intro!]
declare rv [concept_intro!] and rv2 [concept_intro!]

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset
  (fold Simplifier.add_simp @{thms pw2_eq pv_eq pw4_eq}))\<close>

lemma
  fixes G :: "'a grp"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("a goal met below a goal of its form and again elsewhere is two goals",
        "7 goals, found: cgrp (tz G) by z_m [(cgrp (ym1 G) by m1 [(cgrp (ym2 G) by m2 " ^
          "[(cgrp (pw2 G) by w_lit)])])]; conditions []",
        S.counted ctxt "cgrp (tz G)"),
      (*once through its form only, which the trace does not tell of, once in full*)
      ("the trace tells of the goal tried in full",
        "cgrp (pw2 G) ~> cgrp (pa2 G)",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE "cgrp (tz G)")),
      ("a goal that comes back to itself: the goals that are told",
        "4 goals, found: cgrp (pv G) by v_lit [(grp (lg2 G) by lg2_r)]; " ^
          "conditions []",
        S.counted ctxt "cgrp (pv G)"),
      ("it is tried in full, once", "cgrp (pv G) ~> cgrp (pb G)",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE "cgrp (pv G)")),
      ("the goal between it and its return is solved",
        "found: cgrp (tv G) by rv [(cgrp (pv G) by v_lit [(grp (lg2 G) by lg2_r" ^
          ")]), (cgrp (qv G) by v_loop [(cgrp (pv G) by v_lit " ^
          "[(grp (lg2 G) by lg2_r)])])]; conditions []",
        S.search ctxt NONE "cgrp (tv G)"),
      ("in the other order of the premises too",
        "found: cgrp (tv2 G) by rv2 [(cgrp (qv G) by v_loop [(cgrp (pv G) by v_lit " ^
          "[(grp (lg2 G) by lg2_r)])]), (cgrp (pv G) by v_lit " ^
          "[(grp (lg2 G) by lg2_r)])]; conditions []",
        S.search ctxt NONE "cgrp (tv2 G)"),
      ("a goal of the same form under one hypothesis more is another goal",
        "2 goals, found: cgrp (pa4 G) by h_r [hh ==> (cgrp (pw4 G) by w_lit4" ^
          ")]; conditions []",
        S.counted ctxt "cgrp (pa4 G)"),
      ("it is tried in full", "cgrp (pw4 G) ~> cgrp (pa4 G)",
        S.forms ctxt (fn ctxt' => S.search ctxt' NONE "cgrp (pa4 G)"))];
  \<close>
  show ?thesis ..
qed


section \<open>The hypotheses in force at a premise are read of the premise as it is written\<close>

text \<open>The premise of ru stands under a parameter x and the hypothesis PP x.  As it is written
  the premise has x; its form, kc a, has not.  A wrapper whose parameters do not occur in the
  goal, and whose hypotheses all hold at one instance of them, adds no hypothesis.  PP c is put
  in force where the search starts (an assumption of the proof alone is not in force): then
  PP x would not be in force at the premise if the wrapper were read against the form.  It is
  read against the premise as written: PP x is in force and closes the condition of rq.\<close>

axiomatization uu :: "'a kc \<Rightarrow> 'a kc" and PP :: "'a kc \<Rightarrow> bool"
  where ru: "(\<And>x. PP x \<Longrightarrow> kc (two.l (pk.two a x))) \<Longrightarrow> kc (uu a)"
    and rq: "PP y \<Longrightarrow> kc (two.l (pk.two a y))"

declare ru [concept_intro] and rq [concept_intro]

lemma
  fixes a c :: "'a kc"
  assumes ca [concept_intro]: "concept a" and pc: "PP c"
  shows True
proof -
  ML_val \<open>
    val ctxt = Concept_Search.with_premises [@{thm pc}] \<^context>;
    val _ = S.expect
     [("a hypothesis on a parameter that only the goal as written has is in force",
        "found: kc (uu a) by ru [!!x_. PP x_ ==> (kc (two.l (pk.two a x_)) by rq " ^
          "[cond PP x_ = True])]; conditions []",
        S.result ctxt
          (Concept_Search.search {max_distance = NONE, closing = Concept_Search.lookup_only} ctxt
            (S.goal ctxt "kc (uu a)"))),
      ("the form of that premise has no parameter", "kc l\<^bsub>pk.two a x\<^esub> ~> kc a",
        S.forms ctxt (fn ctxt' =>
          S.result ctxt'
            (Concept_Search.search {max_distance = NONE, closing = Concept_Search.lookup_only}
              ctxt' (S.goal ctxt' "kc (uu a)"))))];
  \<close>
  show ?thesis ..
qed


section \<open>A goal that must be solved without conditions, below a goal of its form that need not\<close>

text \<open>pw6 G and pv6 G are pa6 G.  The rule r6 leaves the variable H, which gets the value G from
  the fact rel in hand; its premise at that value, cgrp (pv6 G), must be solved without
  conditions, and the goal under way, cgrp (pw6 G), need not be.  It is a goal of the same
  form all the same: it is tried through its form only, its own rule lit6 is not tried, and
  nothing proves cgrp (pa6 G).  No plan is the decided behaviour (4.5 of the search plan).
  The step of r6 without a value leaves the condition rel6 ?H G, which its trying tries at its
  Done: within distance 0 it is taken up all the same, and its premise is told.\<close>

axiomatization pa6 :: "'a grp \<Rightarrow> 'a grp" and pw6 :: "'a grp \<Rightarrow> 'a grp" and pv6 :: "'a grp \<Rightarrow> 'a grp"
    and rel6 :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
  where pw6_eq: "pw6 G = pa6 G" and pv6_eq: "pv6 G = pa6 G"
    and r6: "cgrp (pv6 H) \<Longrightarrow> rel6 H G \<Longrightarrow> cgrp (pw6 G)"
    and lit6: "grp G \<Longrightarrow> cgrp (pv6 G)"

declare r6 [concept_intro] and lit6 [concept_intro]

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset
  (fold Simplifier.add_simp @{thms pw6_eq pv6_eq}))\<close>

lemma
  fixes G :: "'a grp"
  assumes g [concept_intro]: "grp G" and rel: "rel6 G G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun within_0 ctxt' =
      S.result ctxt'
        (Concept_Search.search {max_distance = SOME 0, closing = Concept_Search.lookup_only}
          ctxt' (S.goal ctxt' "cgrp (pw6 G)"));
    val _ = S.expect
     [("the premise at a value is not proved by its own rule", "no plan", within_0 ctxt),
      (*the premise is tried through its form only; the trace tells of the goal, and of the
        premise of the step without a value, whose variable is shown without its index*)
      ("the trace tells of the goal and of the premise of the step without a value",
        "cgrp (pw6 G) ~> cgrp (pa6 G); cgrp (pv6 ?H) ~> cgrp (pa6 ?H)",
        let
          fun go (#"?" :: c :: cs) = #"?" :: c :: go (drop_prefix Char.isDigit cs)
            | go (c :: cs) = c :: go cs
            | go [] = [];
        in String.implode (go (String.explode (S.forms ctxt within_0))) end)];
  \<close>
  show ?thesis ..
qed


section \<open>A goal that is written with a redex\<close>

text \<open>A goal on E written with \<open>\<lambda>i. E i\<close>, or with a beta redex.  The search is that of its
  beta-eta normal form: the same goals, one record of the cache.  What it finds proves the goal
  as it was given.\<close>

axiomatization jn :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp" and jo :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
    and jr :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
    and jp :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> bool" and jq :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> bool"
    and js :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> nat \<Rightarrow> bool" and jt :: "nat \<Rightarrow> bool"
    and ju :: "'a grp \<Rightarrow> bool"
  where jn_p: "jp F \<Longrightarrow> grp (jn F)"
    and jn_q: "jq F \<Longrightarrow> grp (jn F)"
    and jo_p: "jp F \<Longrightarrow> grp (jo F)"
    and jr_st: "js F n \<Longrightarrow> jt n \<Longrightarrow> grp (jr F)"
    and js_0: "js F 0"
    and jt_0: "jt 0"
    and ju_grp: "grp G \<Longrightarrow> ju G"

declare jn_p [concept_intro] and jn_q [concept_intro] and jo_p [concept_intro]
declare jr_st [concept_intro]

lemma
  fixes E :: "nat \<Rightarrow> 'a grp"
  assumes "jp E \<or> jq E"
  shows "grp (jn (\<lambda>i. E i))"
  using assms by concept_fact

text \<open>The proof method leaves the two conditions of one solution, which share the variable that
  the rule leaves.\<close>

lemma
  fixes E :: "nat \<Rightarrow> 'a grp"
  shows "grp (jr (\<lambda>i. E i))"
  apply concept_fact
   apply (rule js_0)
  apply (rule jt_0)
  done

text \<open>The attribute gives the proposition back as it is written, also with a schematic variable,
  with a parameter, and with a premise that is not in HHF normal form.  So of_concept gives a
  rule at the structure term as it is written.\<close>

lemma
  fixes E :: "nat \<Rightarrow> 'a grp" and D :: "nat \<Rightarrow> nat \<Rightarrow> 'a grp"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    (*the theorem is the conditions left, then the proposition*)
    fun given_back s =
      let
        val prop = S.goal ctxt s;
        val th = Concept_Fact.prove_proposition ctxt (s, Position.none);
        val n = Thm.nprems_of th - Logic.count_prems prop;
      in #2 (Logic.strip_prems (n, [], Thm.prop_of th)) aconv prop end;
    val _ =
      List.app (fn s => \<^assert> (given_back s))
       ["grp (jn (\<lambda>i. E i))", "grp (jo (\<lambda>i. E i))", "grp (jr (\<lambda>i. E i))",
        "grp (jn (\<lambda>i. ?F i))", "grp (jr (\<lambda>i. ?F i))",
        "\<And>n. jt n \<Longrightarrow> grp (jn (\<lambda>i. D n i))", "\<And>n. jt n \<Longrightarrow> grp (jr (\<lambda>i. D n i))",
        "(jp E \<Longrightarrow> (\<And>F. jq F)) \<Longrightarrow> grp (jn (\<lambda>i. E i))",
        "(jp E \<Longrightarrow> (\<And>F. jq F)) \<Longrightarrow> grp (jo (\<lambda>i. E i))"];
    val _ =
      \<^assert> (Thm.prop_of @{thm ju_grp [of_concept "grp (jn (\<lambda>i. E i))"]} aconv
        S.goal ctxt "jp E \<or> jq E \<Longrightarrow> ju (jn (\<lambda>i. E i))");
    (*the goals told, and the conclusion of what is found, of a search*)
    val simp = Concept_Search.simplifier (SOME 400);
    fun searched c goal =
      (case Concept_Search.search_with_counts {max_distance = NONE, closing = simp} c goal of
        (Concept_Reasoner.Found {value, ...}, {goals, ...}) =>
          (goals, Thm.concl_of (Concept_Search.prove c value))
      | _ => error "not found");
    (*another writing of the goal short: as many goals, and what is found proves that writing*)
    fun same_search short goal =
      let val (n, _) = searched ctxt short and (n', concl) = searched ctxt goal
      in \<^assert> (n' = n andalso concl aconv goal) end;
    val short = S.goal ctxt "grp (jn E)";
    val long = S.goal ctxt "grp (jn (\<lambda>i. E i))";
    (*a beta redex at the head of the structure term*)
    val redex =
      (case short of
        prop $ (grp $ (jn $ e)) => prop $ (grp $ (Abs ("F", fastype_of e, jn $ Bound 0) $ e))
      | _ => error "the goal");
    val _ = List.app (same_search short) [long, redex];
    val _ = same_search (S.goal ctxt "grp (jn ?F)") (S.goal ctxt "grp (jn (\<lambda>i. ?F i))");
    (*the writings of one goal have one record of the cache*)
    val made = Unsynchronized.ref 0;
    val _ =
      Concept.with_concept_cache (fn c => fn () =>
        (List.app (ignore o searched c) [long, short, redex], c))
        (Concept_Search.count_made_for_tests made ctxt) ();
    val _ = \<^assert> (! made = 1);
  \<close>
  show ?thesis ..
qed

end
