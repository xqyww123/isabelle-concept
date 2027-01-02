(*the cache of the searches: the places where the package changes the context, the names of
  parameters, an outer counter that a solver swallows, the ways premises are dealt with, the
  order of rules (WITH_CONCEPT_CACHE_PLAN.md, 8.1, items 13, 17, 19, 20, 21)*)
theory Search_Cache_Places_Test
  imports Search_Cache_Aside_Test
begin

consts wsw :: "'a grp \<Rightarrow> bool"
  kk :: "nat \<Rightarrow> bool"
  wtrig :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  wr :: "'a grp \<Rightarrow> nat \<Rightarrow> bool"
  fx :: "nat \<Rightarrow> 'a set"
  gx :: "nat \<Rightarrow> 'a set"
  hx :: "nat \<Rightarrow> 'a set"
  p21 :: "nat \<Rightarrow> bool"
  q21 :: "nat \<Rightarrow> bool"
  dqc :: "nat \<Rightarrow> bool"
  w20 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  wput :: "'a grp \<Rightarrow> nat \<Rightarrow> bool"

axiomatization swg :: "'a grp \<Rightarrow> 'a grp"
    and dh :: "nat \<Rightarrow> 'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and c1 c2 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and gpair :: "nat set \<Rightarrow> (nat \<Rightarrow> 'a grp) \<Rightarrow> nat set \<Rightarrow> 'a grp"
    and dq :: "nat set \<Rightarrow> 'a grp"
    and dcore :: "'a grp \<Rightarrow> 'a set"
  where wsw_grp: "wsw G \<Longrightarrow> grp (swg G)"
    and wsw_t: "wsw G = True"
    and kk_eq: "kk (Suc n) = kk n"
    and c1_r: "(\<And>x. grp (dh x G H)) \<Longrightarrow> cgrp (c1 G H)"
    and c2_r: "(\<And>x. grp (dh x G H)) \<Longrightarrow> cgrp (c2 G H)"
    and dh_r: "wtrig G H \<Longrightarrow> grp (dh x G H)"
    and dh_s: "grp G \<Longrightarrow> grp (dh x G H)"
    and gp_r: "grp (gprod J K) \<Longrightarrow> (\<And>i. i \<in> I \<Longrightarrow> grp (gprod J K)) \<Longrightarrow> grp (gpair J K I)"
    and dq_r: "(\<And>x. x \<in> I \<Longrightarrow> dqc x) \<Longrightarrow> grp (dq I)"
    and dcore_eq: "cgrp (cen G) \<Longrightarrow> dcore G = mon.carrier (grp.mon G)"

declare wsw_grp [concept_intro] and c1_r [concept_intro] and c2_r [concept_intro]
  and dh_r [concept_intro] and dh_s [concept_intro] and gp_r [concept_intro] and dq_r [concept_intro]

text \<open>A procedure that rewrites kk 10 in ten steps, counted where it runs, inside try: where a
  counter around has reached its bound it swallows the EXCEEDED and gives nothing, else it
  proves wsw G.\<close>

simproc_setup passive w_swallow ("wsw G") = \<open>fn _ => fn ctxt => fn ct =>
  (case
    try (Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp @{thm kk_eq}))
      (Thm.cterm_of ctxt
        \<^term>\<open>kk (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc 0))))))))))\<close>)
   of
    SOME _ =>
      SOME (Drule.infer_instantiate' ctxt [SOME (Thm.dest_arg ct)]
        (@{thm wsw_t} RS @{thm eq_reflection}))
  | NONE => NONE)\<close>

simproc_setup passive w_trig ("wtrig G H") = \<open>fn _ => fn ctxt => fn ct =>
  (case Thm.term_of ct of
    _ $ G $ H =>
      searching (Concept_Search.simplifier NONE) ctxt
        (Const (\<^const_name>\<open>cgrp\<close>, dummyT) $ (Const (\<^const_name>\<open>c1\<close>, dummyT) $ G $ H))
  | _ => NONE)\<close>

ML \<open>val prems_seen = Unsynchronized.ref ([]: string list)\<close>

simproc_setup passive w_r ("wr G n") = \<open>fn _ => fn ctxt => fn ct =>
  (case Thm.term_of ct of
    _ $ G $ n =>
     (Unsynchronized.change prems_seen
        (cons (commas (map (S.show ctxt o Thm.prop_of) (Simplifier.prems_of ctxt))));
      searching (Concept_Search.simplifier NONE) ctxt
        (Const (\<^const_name>\<open>grp\<close>, dummyT) $
          (Const (\<^const_name>\<open>sub\<close>, dummyT) $ G $ (Const (\<^const_name>\<open>fx\<close>, dummyT) $ n))))
  | _ => NONE)\<close>

simproc_setup passive w_20 ("w20 G H") = \<open>fn _ => fn ctxt => fn ct =>
  (case Thm.term_of ct of
    _ $ G $ H =>
      searching (Concept_Search.simplifier NONE) ctxt
        (Const (\<^const_name>\<open>grp\<close>, dummyT) $ (Const (\<^const_name>\<open>sub\<close>, dummyT) $ G $ H))
  | _ => NONE)\<close>

text \<open>The search of w_r, after each list of put_in_run is put by add_prems, in turn.\<close>

ML \<open>val put_in_run = Unsynchronized.ref ([]: thm list list)\<close>

simproc_setup passive w_put ("wput G n") = \<open>fn _ => fn ctxt => fn ct =>
  (case Thm.term_of ct of
    _ $ G $ n =>
      searching (Concept_Search.simplifier NONE) (fold Simplifier.add_prems (! put_in_run) ctxt)
        (Const (\<^const_name>\<open>grp\<close>, dummyT) $
          (Const (\<^const_name>\<open>sub\<close>, dummyT) $ G $ (Const (\<^const_name>\<open>fx\<close>, dummyT) $ n)))
  | _ => NONE)\<close>

ML \<open>
  val method_args =
    {instantiate = true, conditions = false, max_distance = NONE, warn_goal_limit = false};
  fun tac s c =
    (case Seq.pull (Concept_Fact.concept_fact_tac method_args c 1 (goal_state c s)) of
      SOME _ => "proved"
    | NONE => "failed");
  fun expect name b = if b then () else error name;
\<close>

text \<open>13. The method concept_fact, prove_proposition and extract_concepts on a subgoal or fact
  with premises run without the table: twice in one table, every search is made twice; without
  premises the second time is given.  The handler of simp takes a premise apart without the
  table: the searches for cgrp (center G) of its two runs of the selector Simpset are both
  made.\<close>

lemma
  fixes G :: "'a grp" and H L :: "'a set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun twice name f =
      let val (n1, n2) = (made_by ctxt [f], made_by ctxt [f, f])
      in out ("13, " ^ name ^ ": " ^ string_of_int n1 ^ ", twice " ^ string_of_int n2); (n1, n2) end;
    val (n1, n2) = twice "the method, a premise" (tac "grp (sub G (core G)) \<Longrightarrow> grp (far G)");
    val _ = expect "13, the method with a premise" (n1 >= 2 andalso n2 = 2 * n1);
    val (m1, m2) = twice "the method, no premise" (tac "grp (far G)");
    val _ = expect "13, the method without a premise" (m1 >= 1 andalso m2 = m1);
    fun proposition s c = ignore (Concept_Fact.prove_proposition c (s, Position.none));
    val (n1, n2) =
      twice "prove_proposition, a premise" (proposition "grp (sub G (core G)) \<Longrightarrow> grp (far G)");
    val _ = expect "13, prove_proposition with a premise" (n1 >= 2 andalso n2 = 2 * n1);
    val (m1, m2) = twice "prove_proposition, no premise" (proposition "grp (far G)");
    val _ = expect "13, prove_proposition without a premise" (m1 >= 1 andalso m2 = m1);
    fun extracted s c =
      ignore (Concept_Reasoner.extract_concepts [Thm.assume (Thm.cterm_of c (S.goal c s))] c);
    (*the premise held, a relation: its parts enter the lookup table by further_forms, whose
      selector Simpset searches for cgrp (center G); the conclusion's form searches for it too*)
    val (n1, n2) =
      twice "extract_concepts, a premise" (extracted "core G \<subseteq> H \<Longrightarrow> grp (sub G (core G))");
    val _ = expect "13, extract_concepts with a premise" (n1 >= 2 andalso n2 = 2 * n1);
    (*the premise held needs no search of its own: the search is that of the conclusion's
      form, made while the premise is held*)
    val (n1, n2) =
      twice "extract_concepts, a premise without a search" (extracted "H \<subseteq> L \<Longrightarrow> grp (sub G (core G))");
    val _ = expect "13, extract_concepts with a premise without a search" (n1 >= 1 andalso n2 = 2 * n1);
    (*inside one extraction with a premise held, every search is made: none of them shares a
      table, also not with another search of the same extraction*)
    val _ = calls := 0;
    val n = made_by ctxt [extracted "core G \<subseteq> H \<Longrightarrow> grp (sub G (core G))"];
    val _ = out ("13, one extraction with a premise held: calls " ^ string_of_int (! calls) ^ ", made " ^ string_of_int n);
    val _ = expect "13, one extraction with a premise held" (! calls >= 2 andalso n = ! calls);
    val (m1, m2) = twice "extract_concepts, no premise" (extracted "grp (sub G (core G))");
    val _ = expect "13, extract_concepts without a premise" (m1 >= 1 andalso m2 < 2 * m1);
    fun taken_apart s c =
      ignore (Simplifier.mksimps_context (Thm.assume (Thm.cterm_of c (S.goal c s))) c);
    val one = taken_apart "grp (sub G (core G))" and two = taken_apart "grp (sub G (core G \<inter> dcore G))";
    val ctxt_d =
      Context.proof_map (Concept_Type.map_selector_simpset (Simplifier.add_simp @{thm dcore_eq})) ctxt;
    val rows =
      [[one], [two], [one, one], [two, two]] |> map (fn fs =>
        let val _ = calls := 0; val n = made_by ctxt_d fs in (! calls, n) end);
    val _ = out ("13, the handler, calls and made: " ^
      commas (map (fn (k, n) => string_of_int k ^ "/" ^ string_of_int n) rows));
    (*core G: the search for cgrp (center G) in two runs of the selector Simpset inside one
      with_premise, each made.  core G and dcore G: their conditions differ as they are written
      and both come to cgrp (center G), so one run asks for it twice (for one condition met
      twice the simplifier asks once); the second search is given, by the table of that simp
      call.  The handler twice: nothing shared*)
    val _ =
      expect "13, the handler"
        (case rows of
          [(k1, n1), (k2, n2), (k11, n11), (k22, n22)] =>
            k1 >= 2 andalso n1 = k1 andalso k2 = 2 * k1 andalso n2 = n1 andalso
            k11 = 2 * k1 andalso n11 = 2 * n1 andalso k22 = 2 * k2 andalso n22 = 2 * n2
        | _ => false);
  \<close>
  show ?thesis ..
qed

text \<open>13. Where the method has proved a goal by a premise A of the subgoal, the goal asked where
  A is not: made, as without the cache.\<close>

lemma
  fixes G :: "'a grp"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val by_premise = tac "grp (sub G (core G)) \<Longrightarrow> grp (far G)";
    fun search c = shown c (searched c "grp (far G)");
    val ((r1, r2), n) = in_table (fn c => (by_premise c, search c)) ctxt;
    val _ =
      expect "13, a goal proved by a premise" (r1 = "proved" andalso r2 = search (without_cache ctxt) andalso
        n = made_by ctxt [by_premise] + made_by ctxt [ignore o search]);
  \<close>
  show ?thesis ..
qed

text \<open>17. Parameters: names that only the search's key decides.\<close>

lemma
  fixes G :: "'a grp" and H :: "'a set" and x :: nat and I :: "nat set" and K :: "nat \<Rightarrow> 'a grp"
  assumes g [concept_intro]: "grp G" and k [concept_intro]: "\<And>j. grp (K j)"
    and dqc_x: "\<And>y. dqc y = (y = x)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val ss17 =
      Simplifier.simpset_of
        (put_simpset HOL_basic_ss ctxt |> Simplifier.add_proc \<^simproc>\<open>w_trig\<close>);
    fun in17 c = Concept_Type.note_call_simpset ss17 (put_simpset ss17 c);
    fun outer s c =
      shown c (Concept_Search.search_with_counts
        {max_distance = NONE, closing = Concept_Search.simplifier NONE} (in17 c) (S.goal c s));
    (*the example of 4.14: S, for cgrp (c1 G H), first asked where x is a name of the context;
      then inside O, for cgrp (c2 G H), which opens the same binder, and whose goal on it is
      under way where S is asked: S's record is not taken, and S puts that goal aside*)
    val S1 = outer "cgrp (c1 G H)" and O = outer "cgrp (c2 G H)";
    val (rs, n) = in_table (fn c => [S1 c, O c]) ctxt;
    val _ =
      expect "17, the example of 4.14"
        (rs = map (fn f => f (without_cache ctxt)) [S1, O] andalso
         n = made_by ctxt [ignore o S1] + made_by ctxt [ignore o O]);
    (*the same key at the top and inside \<forall>x of one simp call: given, the same result*)
    fun at_two c = (seen := []; simp_on (in17 c) "wtrig G H \<and> (\<forall>x::nat. wtrig G H)"; ! seen);
    val (rs, n) = in_table at_two ctxt;
    val _ =
      expect "17, inside a binder of the simplifier"
        (length rs = 2 andalso hd rs = nth rs 1 andalso rs = at_two (without_cache ctxt) andalso
         n = made_by ctxt [ignore o S1]);
    (*gprod J K at the top and under !!i. i : I ==> _: proved, the theorem made*)
    val _ =
      (case Concept_Search.search {max_distance = NONE, closing = Concept_Search.lookup_only} ctxt
        (S.goal ctxt "grp (gpair J K I)") of
        S.I.Found {value, ...} =>
          expect "17, gprod" (Thm.prop_of (Concept_Search.prove ctxt value) aconv S.goal ctxt "grp (gpair J K I)")
      | _ => error "17, gprod: not found");
    (*the binder x of dq_r beside the fixed x, which a rule of the selector Simpset brings into
      the condition: the condition has the binder of the rule, and the fixed x apart*)
    val ctxt_x =
      Context.proof_map (Concept_Type.map_selector_simpset (Simplifier.add_simp @{thm dqc_x})) ctxt;
    val cond =
      (case Concept_Search.search {max_distance = NONE, closing = Concept_Search.no_closing} ctxt_x
        (S.goal ctxt_x "grp (dq I)") of
        S.I.Found {value, ...} => #conditions (Concept_Search.tidy ctxt_x value)
      | _ => error "17, dq: not found");
    val _ = out ("17, the condition with the fixed x: " ^ commas (map (S.show ctxt_x) cond));
    val expected = Syntax.read_prop ctxt_x "\<And>y. y \<in> I \<Longrightarrow> y = x";
    val _ =
      expect "17, the fixed x and the binder"
        (case cond of
          [c as Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs ("x", _, _)] => c aconv expected
        | _ => false);
  \<close>
  show ?thesis ..
qed

text \<open>19. The closing has no bound on its steps; the procedure swallows the EXCEEDED of a counter
  around the search, which still gives a value: that is not kept, and with steps enough the
  same key is searched again.  At every bound, as without the cache.\<close>

lemma
  fixes G :: "'a grp"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val ss19 =
      Simplifier.simpset_of
        (put_simpset HOL_basic_ss ctxt |> Simplifier.add_proc \<^simproc>\<open>w_swallow\<close>);
    fun in19 c = Concept_Type.note_call_simpset ss19 (put_simpset ss19 c);
    (*the search alone inside the bound; what it gave is shown outside*)
    fun search c =
      Concept_Search.search_with_counts
        {max_distance = NONE, closing = Concept_Search.simplifier NONE} (in19 c)
        (S.goal c "grp (swg G)");
    fun S c = shown c (search c);
    fun read f c =
      let val (r, k) = Simp_Steps.counting 1000000 search c
      in (shown c (Exn.release r), k) end;
    (*what the search gave within a counter of the bound n, even where the counter has reached
      the bound (limited would drop it), with the count*)
    fun bounded n _ c =
      (case Simp_Steps.counting n search c of
        (Exn.Res r, k) => shown c r ^ (if k > n then "; at the bound" else "")
      | (Exn.Exn exn, _) => if Exn.is_interrupt exn then Exn.reraise exn else "stopped");
    fun at n =
      let
        val (r, m) = in_table (fn c => (bounded n S c, read S c)) ctxt;
        val r' = (bounded n S (without_cache ctxt), read S (without_cache ctxt));
      in
        if r = r' then (m, #1 r)
        else error ("19, the bound " ^ string_of_int n ^ ":\n" ^ #1 r ^ "\n" ^ #1 (#2 r) ^ "\n" ^
          #1 r' ^ "\n" ^ #1 (#2 r'))
      end;
    val rows = map at (0 upto 15);
    val _ = out ("19, searches made at each bound: " ^ commas (map (string_of_int o #1) rows));
    val _ = out ("   results: " ^ commas (distinct (op =) (map #2 rows)));
    val full = made_by ctxt [ignore o S];
    (*at some bound the search gave a value under a counter that had reached its bound: made
      again with steps enough*)
    val _ =
      expect "19, a value given under a counter at its bound"
        (exists (fn (m, r) => m = 2 * full andalso String.isSuffix "; at the bound" r) rows);
  \<close>
  show ?thesis ..
qed

text \<open>20. Two premises dealt with together by asm_full_simp_tac, and one after the other by
  asm_lr_simp_tac: not given at the other.  21. The two places of the example of 4.9, the
  premises of the simpset of the call in other batches: not given at the other, each with its
  own result; the same place again: given.  Two premises that the simplifier assumed with their
  rules, and the same assumptions put by add_prems in the same batches during a simp run: not
  given at the other, each with its own result.\<close>

lemma
  fixes G K :: "'a grp" and L :: "'a set"
  assumes g [concept_intro]: "grp G" and p: "p21 0" and q: "q21 0"
    and gc: "gx 0 \<subseteq> mon.carrier (grp.mon G)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val ss20 =
      Simplifier.simpset_of
        (ctxt |> Simplifier.add_proc \<^simproc>\<open>w_20\<close> |> Simplifier.add_proc \<^simproc>\<open>w_r\<close>
         |> Simplifier.add_proc \<^simproc>\<open>w_put\<close> |> Simplifier.add_simps @{thms p q gc});
    fun in20 c = Concept_Type.note_call_simpset ss20 (put_simpset ss20 c);
    fun with_tac tac s c =
      (seen := [];
       ignore (Seq.pull (tac (in20 c) 1 (goal_state c s)));
       ! seen);
    val prems20 = "cgrp K \<Longrightarrow> grp (sub K L) \<Longrightarrow> w20 G L";
    val together = with_tac asm_full_simp_tac prems20 and in_turn = with_tac asm_lr_simp_tac prems20;
    val (a, b) = (made_by ctxt [ignore o together], made_by ctxt [ignore o in_turn]);
    val ab = made_by ctxt [ignore o together, ignore o in_turn];
    val aa = made_by ctxt [ignore o together, ignore o together];
    val _ = out ("20, together " ^ string_of_int a ^ ", in turn " ^ string_of_int b ^ ", both " ^
      string_of_int ab ^ ", together twice " ^ string_of_int aa);
    val _ = expect "20" (a >= 1 andalso ab = a + b andalso aa = a);
    val _ =
      expect "20, as without the cache"
        (#1 (in_table (fn c => (together c, in_turn c)) ctxt) =
          (together (without_cache ctxt), in_turn (without_cache ctxt)));

    val Q1 = "\<forall>x. p21 x \<longrightarrow> fx x = (gx x :: 'a set)"
    and Q2 = "\<forall>x. q21 x \<longrightarrow> fx x = (hx x :: 'a set)";
    val first = with_tac asm_full_simp_tac ("(" ^ Q1 ^ ") \<Longrightarrow> (" ^ Q2 ^ ") \<Longrightarrow> wr G 0");
    val second = with_tac asm_full_simp_tac ("(" ^ Q2 ^ ") \<Longrightarrow> (" ^ Q1 ^ ") \<longrightarrow> wr G 0");
    val _ = prems_seen := [];
    val (rs, n) = in_table (fn c => (first c, second c)) ctxt;
    val _ = out ("21, the first place: " ^ commas (#1 rs) ^ "\n   the second: " ^ commas (#2 rs) ^
      "\n   the premises of the simplifier: " ^ space_implode "; " (rev (! prems_seen)) ^
      "\n   made " ^ string_of_int n ^ " of " ^ string_of_int (made_by ctxt [ignore o first]) ^ " + " ^
      string_of_int (made_by ctxt [ignore o second]));
    (*the premises are the same list at both places, one batch at the first and two at the
      second.  Of the two rules for fx x the one inserted first applies: Q1's at the first place,
      so the closing rewrites fx 0 to gx 0, which gc closes; Q2's at the second, to hx 0, which
      stays open*)
    val _ =
      expect "21"
        (rs = (first (without_cache ctxt), second (without_cache ctxt)) andalso
         n = made_by ctxt [ignore o first] + made_by ctxt [ignore o second] andalso
         made_by ctxt [ignore o first, ignore o first] = made_by ctxt [ignore o first]);

    (*The second place again, and a third with the same assumptions put by add_prems in the same
      two batches, Q2 and then Q1, during a simp run: the same goal, the same simpset of the
      call.  Neither premise gives the handler of simp work.  By reading, every other field of the
      key is equal at these two places (the premises of the simplifier, those assumed and those of
      the contextual simpset are Q1, Q2 at both): only the flags of the batches differ.  The
      closing assumes the hypotheses in force again, with their rules, so a single premise would
      act alike at both places.  At the third only the closing inserts the rules, Q1's first, so
      it closes gx 0 by gc where the second place leaves hx 0 open*)
    val _ = put_in_run := map (fn s => [Thm.assume (Thm.cterm_of ctxt (S.goal ctxt s))]) [Q2, Q1];
    val put = with_tac asm_full_simp_tac "wput G 0";
    val (rs, n) = in_table (fn c => (second c, put c)) ctxt;
    val (a, b) = (made_by ctxt [ignore o second], made_by ctxt [ignore o put]);
    val _ = out ("21, assumed with their rules: " ^ commas (#1 rs) ^ "\n   put by add_prems: " ^
      commas (#2 rs) ^ "\n   made " ^ string_of_int n ^ " of " ^ string_of_int a ^ " + " ^
      string_of_int b);
    val _ =
      expect "21, with their rules and put"
        (#1 rs <> #2 rs andalso
         rs = (second (without_cache ctxt), put (without_cache ctxt)) andalso
         a >= 1 andalso b >= 1 andalso n = a + b andalso
         made_by ctxt [ignore o put, ignore o put] = b);
  \<close>
  show ?thesis ..
qed


text \<open>8. Three levels whose results depend on each other: ok G is True where the search X for
  grp (d1 G) finds it (four steps with goals, d1 to d4); O, for grp (sub G (if ok G then H else
  H')), has its condition closed only then; ok2 G H H' is True where O is found without
  conditions, and O2 asks it.  The depth judged inside X belongs to O's record too: at every depth
  bound, O, then O2, give with the cache what they give without it.\<close>

consts ok :: "'a grp \<Rightarrow> bool"
  ok2 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> bool"

axiomatization d1 d2 d3 d4 d5 :: "'a grp \<Rightarrow> 'a grp"
  where d1_r: "grp (d2 G) \<Longrightarrow> grp (d1 G)"
    and d2_r: "grp (d3 G) \<Longrightarrow> grp (d2 G)"
    and d3_r: "grp (d4 G) \<Longrightarrow> grp (d3 G)"
    and d4_r: "grp (d5 G) \<Longrightarrow> grp (d4 G)"
    and d5_r: "grp G \<Longrightarrow> grp (d5 G)"
    and ok_t: "grp (d1 G) \<Longrightarrow> ok G = True"
    and ok2_t: "grp (sub G (if ok G then H else H')) \<Longrightarrow> ok2 G H H' = True"

declare d1_r [concept_intro] and d2_r [concept_intro] and d3_r [concept_intro]
  and d4_r [concept_intro] and d5_r [concept_intro]

ML \<open>val ok_calls = Unsynchronized.ref 0\<close>

simproc_setup passive ok_proc ("ok G") = \<open>fn _ => fn ctxt => fn ct =>
  (Unsynchronized.inc ok_calls;
   case
    Concept_Search.search_unconditional (Concept_Search.simplifier NONE) ctxt
      (HOLogic.mk_Trueprop
        (Syntax.check_term ctxt
          (Const (\<^const_name>\<open>grp\<close>, dummyT) $
            (Const (\<^const_name>\<open>d1\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct)))))
   of
    SOME found => SOME ((Concept_Search.prove ctxt found RS @{thm ok_t}) RS @{thm eq_reflection})
  | NONE => NONE)\<close>

simproc_setup passive ok2_proc ("ok2 G H H'") = \<open>fn _ => fn ctxt => fn ct =>
  (case Thm.term_of ct of
    _ $ G $ H $ H' =>
      (case
        Concept_Search.search {max_distance = NONE, closing = Concept_Search.simplifier NONE} ctxt
          (HOLogic.mk_Trueprop
            (Syntax.check_term ctxt
              (Const (\<^const_name>\<open>grp\<close>, dummyT) $
                (Const (\<^const_name>\<open>sub\<close>, dummyT) $ G $
                  (Const (\<^const_name>\<open>If\<close>, dummyT) $
                    (Const (\<^const_name>\<open>ok\<close>, dummyT) $ G) $ H $ H')))))
       of
        S.I.Found {value, ...} =>
          let val th = Concept_Search.prove ctxt value in
            if Thm.no_prems th then SOME ((th RS @{thm ok2_t}) RS @{thm eq_reflection}) else NONE
          end
      | _ => NONE)
  | _ => NONE)\<close>

lemma
  fixes G :: "'a grp" and H H' :: "'a set"
  assumes g [concept_intro]: "grp G" and h: "H \<subseteq> mon.carrier (grp.mon G)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val ss8 =
      Simplifier.simpset_of
        (put_simpset HOL_basic_ss ctxt
         |> Simplifier.add_proc \<^simproc>\<open>ok_proc\<close> |> Simplifier.add_proc \<^simproc>\<open>ok2_proc\<close>
         |> Simplifier.add_simps @{thms if_True});
    fun in8 c = Concept_Type.note_call_simpset ss8 (put_simpset ss8 c);
    fun outer s c =
      shown c (Concept_Search.search_with_counts
        {max_distance = NONE, closing = Concept_Search.simplifier NONE} (in8 c) (S.goal c s));
    val O = outer "grp (sub G (if ok G then H else H'))";
    val O2 = outer "grp (sub G (if ok2 G H H' then H else H'))";
    fun at d =
      let
        val c = Config.put Concept_Search.max_search_distance d ctxt;
        val (rs, n) = in_table (fn c' => [O c', O2 c']) c;
        val rs' = [O (without_cache c), O2 (without_cache c)];
      in
        if rs = rs' then (n, rs)
        else error ("8, three levels, depth " ^ string_of_int d ^ ":\n" ^ cat_lines rs ^ "\n" ^ cat_lines rs')
      end;
    val rows = map at (0 upto 10);
    fun state r = if String.isSubstring "conditions []" r then "closed" else "open";
    val X =
      fn c => (case Concept_Search.search_unconditional (Concept_Search.simplifier NONE) (in8 c)
        (S.goal c "grp (d1 G)") of SOME _ => "found" | NONE => "none");
    val _ = out ("8, three levels, without the cache, X / O / O2 at each depth bound: " ^
      commas ((0 upto 10) |> map (fn d =>
        let val c = without_cache (Config.put Concept_Search.max_search_distance d ctxt)
        in X c ^ "/" ^ state (O c) ^ "/" ^ state (O2 c) end)));
    val _ = out ("8, three levels that decide: searches made at each depth bound: " ^
      commas (map (string_of_int o #1) rows));
    val _ = out ("   results: " ^ commas (distinct (op =) (maps #2 rows)));
    (*the results change with the bound*)
    val _ = expect "8, three levels that decide" (length (distinct (op =) (map #2 rows)) >= 2);
  \<close>
  show ?thesis ..
qed


text \<open>11. A search that a run of the selector Simpset starts inside the user's simp closes its
  conditions with the solvers of the simpset that the simp call came in with, not with those of
  the selector Simpset: the user's simpset has a solver of its own, hc_solver, that closes
  hc G \<subseteq> mon.carrier (grp.mon G) by hc_sub.\<close>

consts probe_hc :: "'a grp \<Rightarrow> bool"
  oprobe_hc :: "'a grp \<Rightarrow> bool"

axiomatization where hc_sub: "hc G \<subseteq> mon.carrier (grp.mon G)"

ML \<open>val hc_solver = Simplifier.mk_solver "hc" (fn ctxt => resolve_tac ctxt @{thms hc_sub})\<close>

simproc_setup passive probing_hc ("probe_hc G") = \<open>fn _ => fn ctxt => fn ct =>
  searching (Concept_Search.simplifier NONE) ctxt
    (Const (\<^const_name>\<open>grp\<close>, dummyT) $
      (Const (\<^const_name>\<open>sub\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct) $
        (Const (\<^const_name>\<open>hc\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct))))\<close>

simproc_setup passive outer_probing_hc ("oprobe_hc G") = \<open>fn _ => fn ctxt => fn ct =>
  (Concept_Type.selector_rewrite ctxt
    (Thm.cterm_of ctxt
      (Syntax.check_term ctxt
        (Const (\<^const_name>\<open>probe_hc\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct))));
   NONE)\<close>

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset
  (Simplifier.add_proc \<^simproc>\<open>probing_hc\<close>))\<close>

lemma
  fixes G :: "'a grp"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val ss =
      Simplifier.simpset_of
        (put_simpset HOL_basic_ss ctxt |> Simplifier.add_proc \<^simproc>\<open>outer_probing_hc\<close>
         |> Simplifier.add_unsafe_solver hc_solver);
    fun run c = (seen := []; simp_on (put_simpset ss c) "oprobe_hc G"; ! seen);
    val rs = run ctxt;
    val _ = out ("11, the solvers of the call: " ^ commas rs);
    val _ =
      expect "11, the solvers of the call"
        (case rs of [r] => String.isSubstring "= True" r andalso String.isSubstring "conditions []" r | _ => false);
    val _ = expect "11, the solvers of the call, as without the cache" (#1 (in_table run ctxt) = run (without_cache ctxt));
  \<close>
  show ?thesis ..
qed


text \<open>8. The same with X asked exactly once inside O: O8's rule has ok G itself as its condition,
  which the closing tries once; O9's rule has ok3 G, true where O8 is found without conditions.
  The depth judged inside X reaches O8's record only as X notes it.\<close>

consts ok3 :: "'a grp \<Rightarrow> bool"

axiomatization o8 o9 :: "'a grp \<Rightarrow> 'a grp"
  where o8_r: "ok G \<Longrightarrow> grp (o8 G)"
    and o9_r: "ok3 G \<Longrightarrow> grp (o9 G)"
    and ok3_t: "grp (o8 G) \<Longrightarrow> ok3 G = True"

declare o8_r [concept_intro] and o9_r [concept_intro]

simproc_setup passive ok3_proc ("ok3 G") = \<open>fn _ => fn ctxt => fn ct =>
  (case
    Concept_Search.search {max_distance = NONE, closing = Concept_Search.simplifier NONE} ctxt
      (HOLogic.mk_Trueprop
        (Syntax.check_term ctxt
          (Const (\<^const_name>\<open>grp\<close>, dummyT) $
            (Const (\<^const_name>\<open>o8\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct)))))
   of
    S.I.Found {value, ...} =>
      let val th = Concept_Search.prove ctxt value in
        if Thm.no_prems th then SOME ((th RS @{thm ok3_t}) RS @{thm eq_reflection}) else NONE
      end
  | _ => NONE)\<close>

lemma
  fixes G :: "'a grp"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val ss =
      Simplifier.simpset_of
        (put_simpset HOL_basic_ss ctxt
         |> Simplifier.add_proc \<^simproc>\<open>ok_proc\<close> |> Simplifier.add_proc \<^simproc>\<open>ok3_proc\<close>);
    fun outer s c =
      shown c (Concept_Search.search_with_counts
        {max_distance = NONE, closing = Concept_Search.simplifier NONE}
        (Concept_Type.note_call_simpset ss (put_simpset ss c)) (S.goal c s));
    val O8 = outer "grp (o8 G)" and O9 = outer "grp (o9 G)";
    fun at d =
      let
        val c = Config.put Concept_Search.max_search_distance d ctxt;
        val (rs, n) = in_table (fn c' => [O8 c', O9 c']) c;
        val rs' = [O8 (without_cache c), O9 (without_cache c)];
      in
        if rs = rs' then (n, rs)
        else error ("8, X asked once, depth " ^ string_of_int d ^ ":\n" ^ cat_lines rs ^ "\n" ^ cat_lines rs')
      end;
    val rows = map at (0 upto 12);
    val _ = ok_calls := 0;
    val _ = O8 (without_cache ctxt);
    val once = ! ok_calls;
    fun state r = if String.isSubstring "conditions []" r then "closed" else "open";
    val _ = out ("8, X asked once (" ^ string_of_int once ^ " call of ok_proc in O8): searches made " ^
      commas (map (string_of_int o #1) rows) ^ "; O8/O9: " ^
      commas (map (fn (_, rs) => space_implode "/" (map state rs)) rows));
    val _ = expect "8, X asked once" (once = 1 andalso length (distinct (op =) (map #2 rows)) >= 3);
  \<close>
  show ?thesis ..
qed

end
