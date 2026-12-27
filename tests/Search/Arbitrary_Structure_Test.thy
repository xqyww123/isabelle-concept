(*introduction rules about an arbitrary structure in the search
  (CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md 3.2, 3.3, 8.5): lemmas whose conclusion is a
  concept fact D ?S on a variable for the structure, kept in the record: entries of the intro
  table under a key of their own.  At a goal, the search reads the record after the entries at
  the goal's key, so only where no step of an entry closes the goal at once; has_applicable_rule
  counts the lemmas of the record registered as safe, at the concept distance 0 only.  The
  concepts and the lemmas fdc, cfI, crI and cgI are those of the measurement of concept B2
  (ai-artifacts/concept_B_prototype/port/b2cond/bench/lib/Lib_Base.thy); its checks b, c, e and f
  of the search side (port/b2cond/bench/ways/Ways_Check.thy) are here, with their expected values
  under the plan*)
theory Arbitrary_Structure_Test
  imports Closing_Test
begin

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a comm_monoid = "'a monoid"
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
concept 'a comm_group = "'a group" + assumes cm: "comm_monoid (group.monoid \<S>)"
concept 'a ring = "'a monoid" + add: "'a comm_group" where carrier = carrier
concept 'a cring = "'a ring" + assumes cm: "comm_monoid (ring.monoid \<S>)"
concept 'a domain = "'a cring" + assumes nontrivial: "carrier \<noteq> {}"
concept 'a field = "'a domain" + assumes one_in: "one \<in> carrier"
concept 'a ffield = "'a field" + assumes ff: "finite carrier"

text \<open>fdc, cfI, crI and ffI have a concept premise on the structure itself.  ffI is not in the
  measurement: its premise field ?R makes the trace tell where the record is read at a goal
  field R.  ring (tt X) has no step that closes it at once: dt leaves q X.\<close>

axiomatization tt :: "'a ring \<Rightarrow> 'a ring" and q :: "'a ring \<Rightarrow> bool"
  where fdc: "domain R \<Longrightarrow> finite (monoid.carrier (ring.monoid R)) \<Longrightarrow> field R"
    and cfI: "cring R \<Longrightarrow>
      (\<And>x. x \<in> monoid.carrier (ring.monoid R) \<Longrightarrow>
        \<exists>y \<in> monoid.carrier (ring.monoid R).
          monoid.mult (ring.monoid R) x y = monoid.one (ring.monoid R)) \<Longrightarrow>
      field R"
    and crI: "ring R \<Longrightarrow> comm_monoid (ring.monoid R) \<Longrightarrow> cring R"
    and ffI: "field R \<Longrightarrow> finite (monoid.carrier (ring.monoid R)) \<Longrightarrow> ffield R"
    and dt: "ring X \<Longrightarrow> q X \<Longrightarrow> domain (tt X)"

declare fdc [concept_intro] and cfI [concept_intro] and crI [concept_intro] and ffI [concept_intro]
declare dt [concept_intro]

text \<open>A goal whose writing differs from its form: field (wrap.r (mkw R)) has the form field R
  where concept R holds.  Only the written key has an entry that gives domain: wfoo_dom.\<close>

concept 'a wrap = r :: "'a ring" + assumes wr: "ring r"
setup \<open>fn thy =>
  let
    val R = Free ("R", Syntax.read_typ_global thy "'a ring");
    val ctxt = Variable.declare_term R (Proof_Context.init_global thy);
  in
    #2 (Concept_Type.define_instance ctxt
      {family = NONE, name = Binding.name "mkw", define = true,
       concept = ([Syntax.read_typ_global thy "'a"], Sign.intern_const thy "wrap"), params = [R],
       where_ = [(true, ([("r", Position.none)], "R"))], premises = [], conditions = NONE} thy
      |> (fn {define, ...} => define [] thy))
  end\<close>
axiomatization wfoo :: "'a wrap \<Rightarrow> bool" where wfoo_dom: "wfoo W \<Longrightarrow> domain (wrap.r W)"
declare wfoo_dom [concept_intro]

ML \<open>
structure AS =
struct
  (*a context with R, X, H and T fixed and the facts in hand, as the assumptions of a statement
    put them*)
  fun handed ctxt facts =
    let
      val ctxt' =
        #2 (Proof_Context.add_fixes
          (map (fn (x, T) => (Binding.name x, SOME (Syntax.read_typ ctxt T), NoSyn))
            [("R", "'a ring"), ("X", "'a ring")]) ctxt);
      val (ths, ctxt'') =
        fold_map (fn s => fn c =>
          let val ([th], c') = Assumption.add_assumes [Thm.cterm_of c (Syntax.read_prop c s)] c
          in (th, c') end) facts ctxt';
    in Concept_Reasoner.extract_concepts ths ctxt'' end;

  (*what the method concept_fact does with the goal: proved, with what it leaves, or not*)
  fun proves ctxt goal =
    (case
      Seq.pull (Concept_Fact.concept_fact_tac
        {instantiate = true, conditions = true, max_distance = NONE, warn_goal_limit = false} ctxt
        1 (Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt goal))))
     of
      SOME (st, _) =>
        (case Thm.prems_of st of
          [] => "proved"
        | left => "proved, left: " ^ commas (map (S.show ctxt) left))
    | NONE => "not proved");

  (*what simp does with the goal, with the solver concept_fact*)
  fun simp_proves ctxt goal =
    (case
      Seq.pull (asm_full_simp_tac (Config.put Concept_Fact.solver_in_simp true ctxt) 1
        (Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt goal))))
     of
      SOME (st, _) => if Thm.no_prems st then "proved" else "not proved"
    | NONE => "not proved");

  (*the rules that a search on s, under trace, says do not apply, in the order of the lines:
    each by its name among named, with what it does not apply to and why.  A rule is known by
    its text as the trace prints it*)
  fun dropped named ctxt s =
    let
      val head = "concept_fact: the rule ";
      fun name rule =
        (case
          find_first (fn (_, th) =>
            Protocol_Message.clean_output (Thm.string_of_thm ctxt th) = rule) named
        of
          SOME (n, _) => n
        | NONE => rule);
      fun shown line =
        if not (String.isPrefix head line) then NONE
        else
          (case first_field " does not apply to " (unprefix head line) of
            SOME (rule, why) =>
              SOME (name (case first_field " (line " rule of SOME (r, _) => r | NONE => rule) ^
                " at " ^ why)
          | NONE => SOME line);
    in
      S.traced (fn () =>
        ignore (Concept_Search.search S.options (Config.put Concept_Type.trace true ctxt)
          (S.goal ctxt s)))
      |> map_filter shown |> distinct (op =) |> commas
    end;

  (*the result of a search on s under a closing, with the counters of the call: goals told,
    closings that closed a condition and that left it open*)
  fun counted closing ctxt s =
    let
      val goals = Unsynchronized.ref 0;
      val held = Unsynchronized.ref 0;
      val opened = Unsynchronized.ref 0;
      val ctxt' =
        ctxt |> Concept_Search.count_goals_for_tests goals
        |> Concept_Search.count_closings_for_tests {held = held, opened = opened};
      val r = C.search closing ctxt' s;
    in
      r ^ " (goals " ^ string_of_int (! goals) ^ "; closings " ^ string_of_int (! held) ^
        " held, " ^ string_of_int (! opened) ^ " open)"
    end;

  (*a tactic: the subgoals of the state are the expected ones, in their order.  A method is run
    once on a dummy goal when its text is read*)
  fun left expected ctxt st =
    if Thm.prop_of st aconv Thm.prop_of (Goal.protect 0 Drule.dummy_thm) then all_tac st
    else
      let val actual = map (S.show ctxt) (Thm.prems_of st) in
        if actual = expected then all_tac st
        else error ("Unexpected subgoals:\n" ^ cat_lines actual)
      end;
end
\<close>


section \<open>Where the record is read (Ways_Check b, c, f)\<close>

text \<open>A step that closes the goal at once is its only step, and the record is read after the
  entries: where domain R or field R is in hand, nothing is said of the lemmas of the record
  at ring R, domain R, field R.  Mutant: the record read where a step closes the goal at once;
  then crI, fdc and ffI, whose premise is the goal, are said not to apply.  Where only ring R
  is in hand the record is read, and each lemma whose premise is the goal says so in the trace,
  as every rule does (in the measurement the record was filtered silently: Ways_Check f had no
  such line).\<close>

ML \<open>
  val ctxt = \<^context>;
  val named = [("fdc", @{thm fdc}), ("cfI", @{thm cfI}), ("crI", @{thm crI}), ("ffI", @{thm ffI})];
  val in_domain = AS.handed ctxt ["domain R"];
  val in_field = AS.handed ctxt ["field R"];
  val in_ring = AS.handed ctxt ["ring R"];
  val premise = ": one of its premises is the goal";
  val _ = S.expect
   [("b: domain R in hand, ring R", "", AS.dropped named in_domain "ring R"),
    ("b: domain R in hand, domain R", "", AS.dropped named in_domain "domain R"),
    ("c: field R in hand, field R", "", AS.dropped named in_field "field R"),
    ("c: field R in hand, field R, the method", "proved", AS.proves in_field "field R"),
    (*the lemmas of the record are read at domain R, then at the goals of their premises*)
    ("ring R in hand, domain R",
      "fdc at domain R" ^ premise ^ ", cfI at cring R" ^ premise ^ ", ffI at field R" ^ premise,
      AS.dropped named in_ring "domain R"),
    ("f: ring R in hand, field R",
      "ffI at field R" ^ premise ^ ", cfI at cring R" ^ premise ^ ", fdc at domain R" ^ premise,
      AS.dropped named in_ring "field R"),
    ("f: ring R in hand, cring R",
      "cfI at cring R" ^ premise ^ ", ffI at field R" ^ premise ^ ", fdc at domain R" ^ premise,
      AS.dropped named in_ring "cring R"),
    (*fdc is used: its premise domain R is discharged at the match*)
    ("f: domain R in hand, field R", "ffI at field R" ^ premise,
      AS.dropped named in_domain "field R")]
\<close>


section \<open>A goal whose writing differs from its form (Ways_Check e)\<close>

text \<open>fdc is tried at the goal as it is written, where wfoo_dom gives its premise; the form
  field R, written as the goal, has nothing that gives domain R.\<close>

ML \<open>
  val ctxt = \<^context>;
  val cw =
    AS.handed ctxt ["concept R", "wfoo (mkw R)", "finite (monoid.carrier (ring.monoid R))"];
  val _ = S.expect
   [("e: the form of field (wrap.r (mkw R))", "field R",
      S.show cw (Concept_Reasoner.form_prop (the (Concept_Reasoner.form_of_goal cw
        (Syntax.read_prop cw "field (wrap.r (mkw R))"))))),
    ("e: field (wrap.r (mkw R)), the method", "proved", AS.proves cw "field (wrap.r (mkw R))"),
    ("e: field (wrap.r (mkw R)), the derivation",
      "found: field (wrap.r (mkw R)) by fdc [(domain (wrap.r (mkw R)) by wfoo_dom " ^
        "[cond Arbitrary_Structure_Test.wfoo (mkw R)]), " ^
        "cond finite (monoid.carrier (ring.monoid (wrap.r (mkw R)))) = " ^
        "finite (monoid.carrier (ring.monoid R))]; " ^
        "conditions [Arbitrary_Structure_Test.wfoo (mkw R), " ^
        "finite (monoid.carrier (ring.monoid R))]",
      S.search cw NONE "field (wrap.r (mkw R))"),
    ("e: the form written as the goal, field R", "not proved", AS.proves cw "field R")]
\<close>


section \<open>When the conditions of a lemma of the record are closed\<close>

text \<open>No step closes ring (tt X) at once, so the record is read there: fdc, cfI and ffI are
  tried, their premises domain (tt X), cring (tt X), field (tt X) told as goals (mutant: the
  lemmas whose concept premise gives the goal left out, as an earlier draft of the plan had it:
  1 goal).  Their conditions are closed only where the search must know them, after their
  premises are solved: here never, as the solution of dt leaves less (mutant: the conditions
  closed at the match: more closings).  With q X in hand dt closes the goal before any goal of
  a lemma is told.\<close>

ML \<open>
  val ctxt = \<^context>;
  val in_ring = AS.handed ctxt ["ring X"];
  val _ = S.expect
   [("ring X in hand, ring (tt X)",
      "found: ring (tt X) by dt [cond q X]; conditions [q X] " ^
        "(goals 42; closings 0 held, 1 open)",
      AS.counted C.lookup in_ring "ring (tt X)"),
    ("ring X and q X in hand, ring (tt X)",
      "found: ring (tt X) by dt [cond q X = True]; conditions [] " ^
        "(goals 1; closings 1 held, 0 open)",
      AS.counted C.lookup (C.assuming in_ring ["q X"]) "ring (tt X)")]
\<close>


section \<open>A concept premise reached only through an item rule\<close>

text \<open>The item domain (hd.d H) of hd H in hand is no fact in hand: the premise domain (hd.d H)
  of fdc is a goal, told although the condition of fdc cannot be closed, and the item rule of hd
  closes it; cfI likewise, through cring (hd.d H).  Mutant: a premise not proposed where the
  condition cannot be closed: no solution.\<close>

concept 'a hd = d :: "'a ring" + assumes hd_d: "domain d"

ML \<open>
  val ctxt =
    AS.handed
      (#2 (Proof_Context.add_fixes
        [(Binding.name "H", SOME (Syntax.read_typ \<^context> "'a hd"), NoSyn)] \<^context>))
      ["hd H"];
  val inverse =
    "\<forall>x. x \<in> monoid.carrier (ring.monoid (hd.d H)) \<longrightarrow> " ^
    "(\<exists>y\<in>monoid.carrier (ring.monoid (hd.d H)). " ^
    "monoid.mult (ring.monoid (hd.d H)) x y = monoid.one (ring.monoid (hd.d H)))";
  val finite = "finite (monoid.carrier (ring.monoid (hd.d H)))";
  val _ = S.expect
   [("hd H in hand, field (hd.d H)",
      "found: field (hd.d H) by cfI [(cring (hd.d H) by hd.hd_d), " ^
        "cond \<And>x. x \<in> monoid.carrier (ring.monoid (hd.d H)) \<Longrightarrow> " ^
        "\<exists>y\<in>monoid.carrier (ring.monoid (hd.d H)). " ^
        "monoid.mult (ring.monoid (hd.d H)) x y = monoid.one (ring.monoid (hd.d H))] | " ^
        "fdc [(domain (hd.d H) by hd.hd_d), cond " ^ finite ^ "]; " ^
        "conditions [(" ^ inverse ^ ") \<or> " ^ finite ^ "] (goals 3; closings 0 held, 3 open)",
      AS.counted C.lookup ctxt "field (hd.d H)"),
    ("hd H in hand, field (hd.d H), the method",
      "proved, left: (" ^ inverse ^ ") \<or> " ^ finite, AS.proves ctxt "field (hd.d H)")]
\<close>


section \<open>Lemmas whose concept premises are all on views (3.3)\<close>

text \<open>ringI builds a ring from its parts, as an ordinary rule: a part that a fact in hand gives
  is discharged at the match, also along a parent edge (comm_monoid gives monoid); a part that
  only a rule gives is a goal (cgI, a lemma of the record).  cgdI has its concept premise under
  !! and ==>: the fact in hand with the same premise closes it, its premise being the
  hypothesis opened.  Where the parts are in hand and the laws are not, concept_fact leaves the
  laws and simp fails.  With nothing in hand, the parts of ring X lead back to ring X through
  the rules of the views, and the search ends.\<close>

concept 'a graded = idx :: "nat set" + comp :: "nat \<Rightarrow> 'a group"
concept 'a cgraded = "'a graded"

axiomatization ldist :: "'a ring \<Rightarrow> bool" and rdist :: "'a ring \<Rightarrow> bool"
    and gq :: "'a graded \<Rightarrow> bool"
  where ringI: "comm_group (ring.add R) \<Longrightarrow> monoid (ring.monoid R) \<Longrightarrow> ldist R \<Longrightarrow> rdist R \<Longrightarrow>
      ring R"
    and cgI: "group G \<Longrightarrow> comm_monoid (group.monoid G) \<Longrightarrow> comm_group G"
    and cgdI: "(\<And>i. i \<in> graded.idx S \<Longrightarrow> comm_group (graded.comp S i)) \<Longrightarrow> gq S \<Longrightarrow>
      cgraded S"

declare ringI [concept_intro] and cgI [concept_intro] and cgdI [concept_intro]

ML \<open>
  val ctxt = \<^context>;
  val parts = ["comm_group (ring.add X)", "monoid (ring.monoid X)"];
  val laws = ["ldist X", "rdist X"];
  val c_parts = AS.handed ctxt (parts @ laws);
  val c_parts_only = AS.handed ctxt parts;
  val c_edge = AS.handed ctxt (["comm_group (ring.add X)", "comm_monoid (ring.monoid X)"] @ laws);
  val c_rules =
    AS.handed ctxt
      (["group (ring.add X)", "comm_monoid (group.monoid (ring.add X))",
        "monoid (ring.monoid X)"] @ laws);
  val c_graded =
    AS.handed
      (#2 (Proof_Context.add_fixes
        [(Binding.name "T", SOME (Syntax.read_typ ctxt "'a graded"), NoSyn)] ctxt))
      ["\<And>i. i \<in> graded.idx T \<Longrightarrow> comm_group (graded.comp T i)", "gq T"];
  val by_ringI = "found: ring X by ringI [cond ldist X = True, cond rdist X = True]; conditions []";
  val _ = S.expect
   [("the parts and the laws in hand, ring X",
      by_ringI ^ " (goals 1; closings 2 held, 0 open)", AS.counted C.lookup c_parts "ring X"),
    ("the parts and the laws in hand, ring X, simp", "proved", AS.simp_proves c_parts "ring X"),
    ("the parts in hand, ring X, the method", "proved, left: ldist X, rdist X",
      AS.proves c_parts_only "ring X"),
    ("the parts in hand, ring X, simp", "not proved", AS.simp_proves c_parts_only "ring X"),
    ("a part along a parent edge, ring X",
      by_ringI ^ " (goals 1; closings 2 held, 0 open)", AS.counted C.lookup c_edge "ring X"),
    ("a part only through a rule, ring X",
      "found: ring X by ringI [(comm_group (ring.add X) by cgI), cond ldist X = True, " ^
        "cond rdist X = True]; conditions [] (goals 12; closings 2 held, 0 open)",
      AS.counted C.lookup c_rules "ring X"),
    ("a premise under !! and ==>, cgraded T",
      "found: cgraded T by cgdI [!!i_. i_ \<in> graded.idx T ==> (comm_group (graded.comp T i_) " ^
        "by {?i \<in> graded.idx T \<Longrightarrow> comm_group (graded.comp T ?i)} " ^
        "[cond i_ \<in> graded.idx T = True]), cond gq T = True]; conditions [] " ^
        "(goals 2; closings 2 held, 0 open)",
      AS.counted C.lookup c_graded "cgraded T"),
    ("nothing in hand, ring X", "no plan (goals 33; closings 0 held, 0 open)",
      AS.counted C.lookup ctxt "ring X")]
\<close>


section \<open>A lemma of the record registered as safe in concept_instance\<close>

text \<open>The first stage of concept_instance leaves an obligation on another structure to the
  second stage where a rule can be used on it, else closes it where concept_fact proves it
  without conditions, and else takes it apart; the second stage tries concept_fact at the
  effective distance 0 (CONCEPT_C_INSTANCE_PLAN.md 5.1, step 4;
  CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md 3.3, 6.4, 6.13).  The axioms of cx1, cx2 and cx3
  are said of sw and sv, other structures than the instance; facts give the parts of sw X.
  Unsafe, cringI is no applicable rule: cring (sw k8), whose parts and law are known, is proved
  by it all the same (mutant: only rules with a closed depth record tried: taken apart);
  cring (sv kU), whose parts nothing gives, is taken apart (mutant: every lemma of the record
  counted).  Registered again with !, it is one at the concept distance 0 only, where
  the second stage can leave its conditions (CONCEPT_DESIGN_C_INSTANCE.md 8.4), and no other
  check is made: cring (sw k1) is proved by cringI at the distance 0, which leaves its law;
  cring (sv k2), whose parts nothing gives, stays as it is (mutant: the record not read: both
  taken apart).  At a concept distance above 0, a lemma registered with ! does not count: cfI,
  a rule of field, does not count on ring (sr k5), which is taken apart down to the monoids of
  its two parts, which nothing gives (cfI is registered with ! before cringI and deleted after
  k5, so that k5 shows cfI alone; mutant: the distance not read: ring (sr k5) stays as it is).
  cringI does not count on ring (sw k3) either, yet ring (sw k3) stays as it is: the item rule
  of cx1, cx1 ?S ==> cring (sw ?S), is an entry at the key sw, and an entry at the key counts
  at any distance (the item rule of cx3 does not count, its premise cx3 k3 being under
  construction); so k3 cannot tell whether a lemma registered with ! is read at the distance.
  Neither check withdrawn from 3.2 (plan, section 4, item 2) is made on a lemma registered
  with !: fcI counts on cring (sv k7) though its premise field gives cring, and cring (sv k7)
  stays as it is (the old step 3 would not count fcI there, and nothing else counts; fcI is
  registered with ! before cringI and deleted after k7); cgI counts on comm_group (gw k4)
  though no usable rule gives group (gw k4) (6.4); cmI counts on comm_monoid (mw k6), where
  nothing gives idm (mutant: the old step 4, a lemma whose premise's concept cannot be reached
  on the structure not counted: taken apart.  k4 cannot tell: there the item rule of cx4 gives
  comm_group (gw k4), whose concept gives group, and the old step 4 counted what an entry
  gives, whether or not it can be used).\<close>

axiomatization sw :: "'a ring \<Rightarrow> 'a ring" and sv :: "'a ring \<Rightarrow> 'a ring" and V0 :: "'a ring"
    and sr :: "'a ring \<Rightarrow> 'a ring" and gw :: "'a ring \<Rightarrow> 'a group"
    and mw :: "'a ring \<Rightarrow> 'a monoid" and iq :: "'a monoid \<Rightarrow> bool"
  where cringI: "comm_group (ring.add R) \<Longrightarrow> comm_monoid (ring.monoid R) \<Longrightarrow> ldist R \<Longrightarrow> cring R"
    and sw_add: "comm_group (ring.add (sw X))" and sw_mon: "comm_monoid (ring.monoid (sw X))"
    and sw_law: "ldist (sw X)"
    and v0: "ring V0" and fcI: "field R \<Longrightarrow> q R \<Longrightarrow> cring R"

declare sw_add [concept_intro] and sw_mon [concept_intro] and v0 [concept_intro]
declare cringI [concept_intro]

concept 'a cx1 = "'a ring" + assumes c1: "cring (sw \<S>)"
concept 'a cx2 = "'a ring" + assumes c2: "cring (sv \<S>)"
concept 'a cx3 = "'a ring" + assumes c3: "ring (sw \<S>)"
concept 'a cx4 = "'a ring" + assumes c4: "comm_group (gw \<S>)"
concept 'a cx5 = "'a ring" + assumes c5: "ring (sr \<S>)"
concept 'a idm = "'a monoid"
concept 'a cx6 = "'a ring" + assumes c6: "comm_monoid (mw \<S>)"

axiomatization where cmI: "idm M \<Longrightarrow> iq M \<Longrightarrow> comm_monoid M"

concept_instance kU: cx2 = "V0 :: 'a ring" (transparent)
  apply (tactic \<open>AS.left
    ["concept (sv kU)", "Arbitrary_Structure_Test.monoid (group.monoid (ring.add (sv kU)))",
     "Arbitrary_Structure_Test.monoid (ring.monoid (sv kU))"] \<^context>\<close>)
  sorry

(*left unfinished, so that k1 to k7 find the table as it is; and the law not for simp there,
  as k1 leaves it*)
declare sw_law [simp]

concept_instance k8: cx1 = "V0 :: 'a ring" (transparent)
  apply (tactic \<open>AS.left [] \<^context>\<close>)
  oops

declare sw_law [simp del]

declare cfI [concept_intro!]

concept_instance k5: cx5 = "V0 :: 'a ring" (transparent)
  apply (tactic \<open>AS.left
    ["Arbitrary_Structure_Test.monoid (ring.monoid (sr k5))",
     "Arbitrary_Structure_Test.monoid (group.monoid (ring.add (sr k5)))"] \<^context>\<close>)
  sorry

declare cfI [concept_intro del]

declare fcI [concept_intro!]

concept_instance k7: cx2 = "V0 :: 'a ring" (transparent)
  apply (tactic \<open>AS.left ["cring (sv k7)"] \<^context>\<close>)
  sorry

declare fcI [concept_intro del]

declare cringI [concept_intro!]

concept_instance k1: cx1 = "V0 :: 'a ring" (transparent)
  apply (tactic \<open>AS.left ["ldist (sw k1)"] \<^context>\<close>)
  sorry

concept_instance k2: cx2 = "V0 :: 'a ring" (transparent)
  apply (tactic \<open>AS.left ["cring (sv k2)"] \<^context>\<close>)
  sorry

concept_instance k3: cx3 = "V0 :: 'a ring" (transparent)
  apply (tactic \<open>AS.left ["ring (sw k3)"] \<^context>\<close>)
  sorry

declare cgI [concept_intro!]

concept_instance k4: cx4 = "V0 :: 'a ring" (transparent)
  apply (tactic \<open>AS.left ["comm_group (gw k4)"] \<^context>\<close>)
  sorry

declare cmI [concept_intro!]

concept_instance k6: cx6 = "V0 :: 'a ring" (transparent)
  apply (tactic \<open>AS.left ["Arbitrary_Structure_Test.comm_monoid (mw k6)"] \<^context>\<close>)
  sorry

end
