(*the cache of the searches with searches inside searches, and with searches that simp starts
  (WITH_CONCEPT_CACHE_PLAN.md, section 8.1)*)
theory Search_Cache_Nested_Test
  imports Search_Nested_Test Search_Cache_Test
begin

consts oprobe :: "'a grp \<Rightarrow> bool"
  uprobe :: "'a grp \<Rightarrow> bool"
  usub :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  ur :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  hc :: "'a grp \<Rightarrow> 'a set"

axiomatization where ur_eq: "usub G H \<Longrightarrow> ur G H = True"
  and hc_eq: "hc G = mon.carrier (grp.mon G)"

text \<open>Procedures of the user's simpset: one runs the selector Simpset on probe G, whose procedure
  probing searches for cgrp (lp G); one searches for cgrp (lp G) as probing does; one searches
  for grp (sub G H), closing the conditions by the ready-made solver.  The results of their
  searches are noted, the latest first.\<close>

ML \<open>
  val seen = Unsynchronized.ref ([]: string list);
  fun searching closing ctxt t =
    (Unsynchronized.change seen (cons (S.result ctxt
       (Concept_Search.search {max_distance = NONE, closing = closing} ctxt
         (HOLogic.mk_Trueprop (Syntax.check_term ctxt t)))));
     NONE);
\<close>

simproc_setup passive outer_probing ("oprobe G") = \<open>fn _ => fn ctxt => fn ct =>
  (Concept_Type.selector_rewrite ctxt
    (Thm.cterm_of ctxt
      (Syntax.check_term ctxt (Const (\<^const_name>\<open>probe\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct))));
   NONE)\<close>

simproc_setup passive user_probing ("uprobe G") = \<open>fn _ => fn ctxt => fn ct =>
  searching Concept_Search.no_closing ctxt
    (Const (\<^const_name>\<open>cgrp\<close>, dummyT) $
      (Const (\<^const_name>\<open>lp\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct)))\<close>

simproc_setup passive user_sub ("usub G H") = \<open>fn _ => fn ctxt => fn ct =>
  (case Thm.term_of ct of
    _ $ G $ H =>
      searching (Concept_Search.simplifier NONE) ctxt
        (Const (\<^const_name>\<open>grp\<close>, dummyT) $ (Const (\<^const_name>\<open>sub\<close>, dummyT) $ G $ H))
  | _ => NONE)\<close>

ML \<open>
  (*The searches that f makes, in a table of its own, against what is expected.  A record is
    given only under the very simpset of its key (same_key): should a garbage collection copy
    that simpset twice between two runs, which is very rare, a check here fails with one search
    too many*)
  fun expect_made name ctxt fs expected =
    let val n = #2 (in_table (fn c => map (fn f => f c) fs) ctxt) in
      if n = expected then n
      else error (name ^ ": " ^ string_of_int n ^ " searches made, not " ^ string_of_int expected)
    end;
  fun made_by ctxt fs = #2 (in_table (fn c => map (fn f => f c) fs) ctxt);
  fun goal_state ctxt s = Goal.init (Thm.cterm_of ctxt (S.goal ctxt s));
  fun simp_on ctxt s = ignore (Seq.pull (asm_full_simp_tac ctxt 1 (goal_state ctxt s)));
  fun basic_with procs ctxt =
    Simplifier.simpset_of (put_simpset HOL_basic_ss ctxt |> fold Simplifier.add_proc procs);
\<close>

lemma
  fixes G :: "'a grp" and H :: "'a set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;

    (*4. The outermost searches of two calls, closing their conditions in different ways, come
      to the same goal inside (cgrp (center G), from the form of grp (sub G (core G))): the
      second makes it again; under the same closing the second call is given whole*)
    fun outer closing c =
      shown c (Concept_Search.search_with_counts {max_distance = NONE, closing = closing} c
        (S.goal c "grp (far G)"));
    val none = outer Concept_Search.no_closing and lookup = outer Concept_Search.lookup_only;
    val n_none = made_by ctxt [none] and n_lookup = made_by ctxt [lookup];
    val _ = \<^assert> (n_none >= 2 andalso n_lookup >= 2);
    val _ = expect_made "4, two closings" ctxt [none, lookup] (n_none + n_lookup);
    val _ = expect_made "4, one closing" ctxt [none, none] n_none;
    val _ =
      \<^assert> (#1 (in_table (fn c => [none c, lookup c]) ctxt) =
        [none (without_cache ctxt), lookup (without_cache ctxt)]);

    (*5. The premise Q 0, which has no work for the handler: assumed by the user's simplifier
      around a run of the selector Simpset that searches, and assumed by that run itself.  The
      premises of the two searches are the same; those of the simpset of the call are not*)
    val ss_user =
      basic_with [\<^simproc>\<open>outer_probing\<close>, \<^simproc>\<open>user_probing\<close>, \<^simproc>\<open>user_sub\<close>] ctxt;
    fun user c = Concept_Type.note_call_simpset ss_user (put_simpset ss_user c);
    fun by_user c = simp_on (user c) "Q 0 \<Longrightarrow> oprobe G";
    fun by_selector c =
      ignore (Seq.pull (Concept_Type.selector_simp_tac (user c) [] 1
        (goal_state c "Q 0 \<Longrightarrow> probe G")));
    val n_user = made_by ctxt [by_user] and n_selector = made_by ctxt [by_selector];
    val _ = \<^assert> (n_user >= 1 andalso n_selector >= 1);
    val _ = expect_made "5, Q 0 assumed by the user's simp, then by the selector Simpset" ctxt
      [by_user, by_selector] (n_user + n_selector);
    val _ = expect_made "5, by the selector Simpset, then by the user's simp" ctxt
      [by_selector, by_user] (n_user + n_selector);
    val _ = expect_made "5, by the user's simp twice" ctxt [by_user, by_user] n_user;
    val _ = expect_made "5, by the selector Simpset twice" ctxt [by_selector, by_selector] n_selector;

    (*5. making_form: the same search without premises, from a run of the selector Simpset and
      from the user's simp: the second is made again.  The searches inside it, from the forms
      of its goals, have making_form in both and are given*)
    fun in_form c =
      ignore (Concept_Type.selector_rewrite (user c) (Thm.cterm_of c (Syntax.read_term c "probe G")));
    fun in_simp c = simp_on (user c) "uprobe G";
    val n_form = made_by ctxt [in_form] and n_simp = made_by ctxt [in_simp];
    val _ = \<^assert> (n_form >= 2 andalso n_simp >= 2);
    val n = made_by ctxt [in_form, in_simp];
    val _ = if n > n_form andalso n < n_form + n_simp then () else error ("5, making_form: " ^ string_of_int n);
    val n = made_by ctxt [in_simp, in_form];
    val _ = if n > n_simp andalso n < n_form + n_simp then () else error ("5, making_form: " ^ string_of_int n);
    val _ = expect_made "5, in a form twice" ctxt [in_form, in_form] n_form;
    val _ = expect_made "5, in simp twice" ctxt [in_simp, in_simp] n_simp;

    (*5. from_simp: the same search as the solver concept_fact starts it on a goal from simp,
      and as a call starts it: the second is made again.  The searches inside it, to which the
      search does not pass the flag, are given*)
    fun from_simp flag c =
      ignore (Concept_Search.search {max_distance = NONE, closing = Concept_Search.simplifier NONE}
        (Config.put Concept_Search.goal_from_simp flag c) (S.goal c "grp (far G)"));
    val n_solver = made_by ctxt [from_simp true] and n_call = made_by ctxt [from_simp false];
    val _ = \<^assert> (n_solver >= 2 andalso n_call >= 2);
    val n = made_by ctxt [from_simp true, from_simp false];
    val _ =
      if n > n_solver andalso n < n_solver + n_call then ()
      else error ("5, from_simp: " ^ string_of_int n);
    val _ = expect_made "5, from the solver twice" ctxt [from_simp true, from_simp true] n_solver;

    (*11. Two simpsets alike that are not the same value: not given; the same value: given*)
    val ss1 = basic_with [\<^simproc>\<open>user_sub\<close>] ctxt and ss2 = basic_with [\<^simproc>\<open>user_sub\<close>] ctxt;
    val _ = \<^assert> (not (pointer_eq (ss1, ss2)));
    fun under ss c = simp_on (put_simpset ss c) "usub G H";
    val n1 = made_by ctxt [under ss1];
    val _ = expect_made "11, simpsets alike" ctxt [under ss1, under ss2] (2 * n1);
    val _ = expect_made "11, one simpset" ctxt [under ss1, under ss1] n1;

    (*11. simp add: a rule that closes the condition of grp (sub G (hc G)): not given, and the
      result differs; each result is that of the search without the cache*)
    val ss_add = Simplifier.simpset_of (Simplifier.add_simps @{thms hc_eq subset_refl} (put_simpset ss1 ctxt));
    fun hc_under ss c = (seen := []; simp_on (put_simpset ss c) "usub G (hc G)"; ! seen);
    val (rs, n) = in_table (fn c => (hc_under ss1 c, hc_under ss_add c)) ctxt;
    val alone = (hc_under ss1 (without_cache ctxt), hc_under ss_add (without_cache ctxt));
    val _ =
      if rs = alone andalso n = 2 * n1 andalso #1 rs <> #2 rs then ()
      else error ("11, simp add:: " ^ string_of_int n ^ " made\n" ^
        cat_lines (#1 rs @ #2 rs @ #1 alone @ #2 alone));

    (*11. In one simp, the search of the main simplification and the same one from the
      subgoaler, on the condition of ur_eq: given, the same result*)
    val ss_ur = Simplifier.simpset_of (Simplifier.add_simps @{thms ur_eq} (put_simpset ss1 ctxt));
    fun both_ways c = (seen := []; simp_on (put_simpset ss_ur c) "usub G H \<and> ur G H"; ! seen);
    val (rs, n) = in_table both_ways ctxt;
    val _ =
      if length rs = 2 andalso n = n1 andalso rs = both_ways (without_cache ctxt) andalso
        hd rs = nth rs 1 then ()
      else error ("11, the subgoaler: " ^ string_of_int n ^ " made\n" ^ cat_lines rs);

    (*11. Without a wrapper: within one simp call a search is made once; two simp calls share
      nothing; a run of the selector Simpset in a simp call has its table*)
    val made_alone = Unsynchronized.ref 0;
    val c_alone = Concept_Search.count_made_for_tests made_alone ctxt;
    val _ = simp_on (put_simpset ss1 c_alone) "usub G H \<and> usub G H";
    val _ = \<^assert> (! made_alone = n1);
    val _ = (simp_on (put_simpset ss1 c_alone) "usub G H"; simp_on (put_simpset ss1 c_alone) "usub G H");
    val _ = \<^assert> (! made_alone = 3 * n1);
    val _ = made_alone := 0;
    val _ = simp_on (user c_alone) "oprobe G";
    val n_oprobe = ! made_alone;
    val _ = made_alone := 0;
    val _ = simp_on (user c_alone) "oprobe G \<and> oprobe G";
    val _ = \<^assert> (n_oprobe >= 1 andalso ! made_alone = n_oprobe);

    (*11. Outermost searches outside simp: without a wrapper, each has a table of its own;
      wrapped, under two simpsets alike that are not the same value, not given*)
    val _ = made_alone := 0;
    val _ = (searched c_alone "grp (sub G H)"; searched c_alone "grp (sub G H)");
    val n_sub = ! made_alone div 2;
    val _ = \<^assert> (n_sub >= 1 andalso ! made_alone = 2 * n_sub);
    fun searched_under ss c = ignore (searched (put_simpset ss c) "grp (sub G H)");
    val _ = expect_made "11, outside simp, simpsets alike" ctxt
      [searched_under ss1, searched_under ss2] (2 * n_sub);
    val _ = expect_made "11, outside simp, one simpset" ctxt
      [searched_under ss1, searched_under ss1] n_sub;
  \<close>
  show ?thesis ..
qed

text \<open>A procedure of the user's simpset that searches without conditions for grp (far G), as a
  solver of simp does, with the closing in unc_closing; it notes the room of the simplifier steps
  at its entrance.  Everything about the bounds is written to search_cache_nested_test.out.\<close>

consts uunc :: "'a grp \<Rightarrow> bool"

ML \<open>
  val unc_closing = Unsynchronized.ref Concept_Search.no_closing;
  val unc_rooms = Unsynchronized.ref ([]: int option list);
  val out_path =
    Path.append (Resources.master_directory \<^theory>) (Path.basic "search_cache_nested_test.out");
  val out_lines = Unsynchronized.ref ([]: string list);
  fun out s =
    (Unsynchronized.change out_lines (cons s);
     File.write out_path (cat_lines (rev (! out_lines)) ^ "\n"));
\<close>

simproc_setup passive user_unconditional ("uunc G") = \<open>fn _ => fn ctxt => fn ct =>
  (Unsynchronized.change unc_rooms (cons (Simp_Steps.room ctxt));
   Concept_Search.search_unconditional (! unc_closing) ctxt
     (HOLogic.mk_Trueprop
       (Syntax.check_term ctxt
         (Const (\<^const_name>\<open>grp\<close>, dummyT) $
           (Const (\<^const_name>\<open>far\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct)))));
   NONE)\<close>

text \<open>6, 7.  The search X for grp (far G) is first made by itself, from the user's simp with no
  counter open, then met again inside the search O for grp (sub G (if uunc G then H else H)):
  the closing of its condition rewrites uunc G.  At every bound, O gives with the cache what it
  gives without it.\<close>

lemma
  fixes G :: "'a grp" and H :: "'a set"
  assumes g [concept_intro]: "grp G" and h: "H \<subseteq> mon.carrier (grp.mon G)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val ss_unc =
      Simplifier.simpset_of
        (put_simpset HOL_basic_ss ctxt
         |> Simplifier.add_proc \<^simproc>\<open>user_unconditional\<close>
         |> Simplifier.add_simps @{thms if_cancel subset_refl});
    fun unc c = Concept_Type.note_call_simpset ss_unc (put_simpset ss_unc c);
    fun x_alone c = simp_on (unc c) "uunc G";
    fun outer_O c =
      shown c (Concept_Search.search_with_counts {max_distance = NONE, closing = ! unc_closing}
        (unc c) (S.goal c "grp (sub G (if uunc G then H else H))"));
    fun read f c = let val (r, k) = Simp_Steps.counting 1000000 f c in (Exn.release r, k) end;
    fun shown_read (s, k) = s ^ "; steps " ^ string_of_int k;
    fun bounded n f c = (case Simp_Steps.limited n f c of SOME s => s | NONE => "stopped");

    (*6. The record of X, made with no counter open, is taken inside O in a bounded unit: the
      unit reads what it reads without the cache*)
    val _ = unc_closing := Concept_Search.simplifier NONE;
    val a = made_by ctxt [x_alone] and b = made_by ctxt [ignore o outer_O];
    val _ = \<^assert> (a >= 1 andalso b > a);
    val _ = expect_made "6, X taken inside O" ctxt [x_alone, ignore o outer_O] b;
    val (with_it, _) = in_table (fn c => (x_alone c; read outer_O c)) ctxt;
    val without = read outer_O (without_cache ctxt);
    val _ = out ("6, O after X: " ^ shown_read with_it ^ "\n   without the cache: " ^ shown_read without);
    val _ = \<^assert> (with_it = without andalso #2 without > 0);

    (*6. The same with the unit bounded by every number of steps up to what O takes: where the
      room left at X is less than its steps, X is made again; the unit stops where it stops
      without the cache*)
    fun at_bound n =
      let
        val (r, m) = in_table (fn c => (x_alone c; bounded n outer_O c)) ctxt;
        val r' = bounded n outer_O (without_cache ctxt);
      in
        if r = r' then m
        else error ("6, O within " ^ string_of_int n ^ " steps:\n" ^ r ^ "\n" ^ r')
      end;
    val made_at = map at_bound (0 upto #2 without + 1);
    val _ = out ("6, searches made at each bound: " ^ commas (map string_of_int made_at));
    val _ = \<^assert> (exists (fn m => m >= a + 2) made_at andalso exists (fn m => m = a + 1) made_at);

    (*6. O again in a bounded unit, its closing without a bound: the second O is given, and
      pays the steps of its closing as the search does*)
    val (with_it, n) = in_table (fn c => (outer_O c; read outer_O c)) ctxt;
    val _ = \<^assert> (n = b andalso with_it = without);

    (*6. The closing bounded by m steps: its steps are none of the record's; X inside it is
      taken where the room of that closing pays it.  With the cache as without, at every m*)
    fun at_closing m =
      let
        val _ = unc_closing := Concept_Search.simplifier (SOME m);
        val (r, n) = in_table (fn c => (x_alone c; read outer_O c)) ctxt;
        val r' = read outer_O (without_cache ctxt);
        val a' = made_by ctxt [x_alone];
      in
        if r = r' then (n - a', #1 r)
        else error ("6, the closing within " ^ string_of_int m ^ " steps:\n" ^ shown_read r ^ "\n" ^ shown_read r')
      end;
    val closings = map at_closing (0 upto 120);
    val _ = out ("6, closings bounded, searches made after X: " ^ commas (map (string_of_int o #1) closings));
    val _ = out ("   results: " ^ commas (distinct (op =) (map #2 closings)));
    val _ = unc_closing := Concept_Search.simplifier NONE;

    (*7. The limit of goals of the call: at every limit, O after X as without the cache*)
    val goals_O = #goals (#2 (Concept_Search.search_with_counts
      {max_distance = NONE, closing = ! unc_closing} (unc (without_cache ctxt))
      (S.goal ctxt "grp (sub G (if uunc G then H else H))")));
    fun at_limit l =
      let
        val c = Config.put Concept_Search.goal_limit l ctxt;
        val (r, n) = in_table (fn c' => (x_alone c'; outer_O c')) c;
        val r' = outer_O (without_cache c);
        val a' = made_by c [x_alone];
      in
        if r = r' then (n - a', r)
        else error ("7, the limit " ^ string_of_int l ^ ":\n" ^ r ^ "\n" ^ r')
      end;
    val limits = map at_limit (0 upto goals_O + 1);
    val _ = out ("7, goals of O " ^ string_of_int goals_O ^ "; at each limit, searches made after X: " ^
      commas (map (string_of_int o #1) limits));
    val _ = out ("   results: " ^ commas (distinct (op =) (map #2 limits)));

    (*7. The limit of goals of each closing: X inside the closing of O*)
    fun at_closing_limit l =
      let
        val c = Config.put Concept_Search.condition_solver_goal_limit l ctxt;
        val (r, n) = in_table (fn c' => (x_alone c'; outer_O c')) c;
        val r' = outer_O (without_cache c);
        val a' = made_by c [x_alone];
      in
        if r = r' then (n - a', r)
        else error ("7, the limit of a closing " ^ string_of_int l ^ ":\n" ^ r ^ "\n" ^ r')
      end;
    val closing_limits = map at_closing_limit (0 upto goals_O + 1);
    val _ = out ("7, at each limit of a closing, searches made after X: " ^
      commas (map (string_of_int o #1) closing_limits));
    val _ = out ("   results: " ^ commas (distinct (op =) (map #2 closing_limits)));
    fun is_stopped s = String.isPrefix "stopped" s;
    val _ =
      \<^assert> (exists (fn (n, _) => n >= 2) limits andalso
        exists (fn (n, r) => n = 1 andalso not (is_stopped r)) limits andalso
        exists (fn (n, _) => n >= 2) closing_limits andalso exists (fn (n, _) => n = 1) closing_limits);
  \<close>
  show ?thesis ..
qed

text \<open>More procedures of the user's simpset, each searching with the closing of the call:
  uo G H for the goal of O, grp (sub G (if uunc G then H else H)); ulp G for cgrp (lp G) with
  conditions, and uunclp G for it without conditions.  Rules whose goals stand at the distance 1
  below a condition (qq_grp, qq2_grp), and one whose goal stands at the distance 0 (qq0_grp).\<close>

consts uo :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"
  ulp :: "'a grp \<Rightarrow> bool"
  uunclp :: "'a grp \<Rightarrow> bool"
  ulpo :: "'a grp \<Rightarrow> 'a set \<Rightarrow> bool"

axiomatization qq :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and qq2 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and qq3 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and qq4 :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
  where qq_grp: "cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> grp (sub G (if ulp G then H else H)) \<Longrightarrow> grp (qq G H)"
    and qq2_grp: "cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> grp (sub G (if uunclp G then H else H)) \<Longrightarrow> grp (qq2 G H)"
    and qq3_grp: "ulpo G H \<Longrightarrow> grp (qq3 G H)"
    and qq4_grp: "cyclic (mon.carrier (grp.mon G)) \<Longrightarrow> grp (qq3 G H) \<Longrightarrow> grp (qq4 G H)"

declare qq_grp [concept_intro] and qq2_grp [concept_intro] and qq3_grp [concept_intro]
  and qq4_grp [concept_intro]

text \<open>ulpo G H, the condition of qq3_grp, searches for grp (mm G) inside the search whose
  condition it is; grp (qq3 G H) stands at the distance 0 on its own and at the distance 1 under
  qq4_grp.  The one rule of grp (mm G), mm_grp, leaves no condition: uok G is closed by a
  procedure that first searches for cgrp (lp G), with conditions.\<close>

consts uok :: "'a grp \<Rightarrow> bool"

axiomatization mm :: "'a grp \<Rightarrow> 'a grp"
  where mm_grp: "uok G \<Longrightarrow> grp (mm G)"
    and uok_eq: "uok G = True"

declare mm_grp [concept_intro]

simproc_setup passive user_ok ("uok G") = \<open>fn _ => fn ctxt => fn ct =>
  (ignore (searching (Concept_Search.simplifier NONE) ctxt
     (Const (\<^const_name>\<open>cgrp\<close>, dummyT) $
       (Const (\<^const_name>\<open>lp\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct))));
   SOME
    (Drule.infer_instantiate ctxt [(("G", 0), Thm.dest_arg ct)]
      (@{thm uok_eq} RS @{thm eq_reflection})))\<close>

simproc_setup passive user_lp_o ("ulpo G H") = \<open>fn _ => fn ctxt => fn ct =>
  (case Thm.term_of ct of
    _ $ G $ _ =>
      searching (Concept_Search.simplifier NONE) ctxt
        (Const (\<^const_name>\<open>grp\<close>, dummyT) $ (Const (\<^const_name>\<open>mm\<close>, dummyT) $ G))
  | _ => NONE)\<close>

simproc_setup passive user_o ("uo G H") = \<open>fn _ => fn ctxt => fn ct =>
  (case Thm.term_of ct of
    _ $ G $ H =>
      searching (Concept_Search.simplifier NONE) ctxt
        (Const (\<^const_name>\<open>grp\<close>, dummyT) $
          (Const (\<^const_name>\<open>sub\<close>, dummyT) $ G $
            (Const (\<^const_name>\<open>If\<close>, dummyT) $ (Const (\<^const_name>\<open>uunc\<close>, dummyT) $ G) $ H $ H)))
  | _ => NONE)\<close>

simproc_setup passive user_lp ("ulp G") = \<open>fn _ => fn ctxt => fn ct =>
  searching (Concept_Search.simplifier NONE) ctxt
    (Const (\<^const_name>\<open>cgrp\<close>, dummyT) $
      (Const (\<^const_name>\<open>lp\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct)))\<close>

simproc_setup passive user_unc_lp ("uunclp G") = \<open>fn _ => fn ctxt => fn ct =>
  (Unsynchronized.change seen (cons
    (case
      Concept_Search.search_unconditional (Concept_Search.simplifier NONE) ctxt
        (HOLogic.mk_Trueprop
          (Syntax.check_term ctxt
            (Const (\<^const_name>\<open>cgrp\<close>, dummyT) $
              (Const (\<^const_name>\<open>lp\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct)))))
     of SOME _ => "found" | NONE => "none"));
   NONE)\<close>

text \<open>7, 8, 9: X, O, and O2 = grp (sub G (if uo G H then H else H)), whose closing starts O
  inside it, which starts X inside it.\<close>

lemma
  fixes G :: "'a grp" and H H' :: "'a set"
  assumes g [concept_intro]: "grp G" and h: "H \<subseteq> mon.carrier (grp.mon G)"
    and h': "H' \<subseteq> mon.carrier (grp.mon G)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = unc_closing := Concept_Search.simplifier NONE;
    val ss_unc =
      Simplifier.simpset_of
        (put_simpset HOL_basic_ss ctxt
         |> fold Simplifier.add_proc
          [\<^simproc>\<open>user_unconditional\<close>, \<^simproc>\<open>user_o\<close>, \<^simproc>\<open>user_lp\<close>,
           \<^simproc>\<open>user_unc_lp\<close>, \<^simproc>\<open>user_lp_o\<close>, \<^simproc>\<open>user_ok\<close>]
         |> Simplifier.add_simps @{thms if_cancel subset_refl});
    fun unc c = Concept_Type.note_call_simpset ss_unc (put_simpset ss_unc c);
    fun x_alone c = (simp_on (unc c) "uunc G"; "X");
    fun outer s c =
      shown c (Concept_Search.search_with_counts
        {max_distance = NONE, closing = Concept_Search.simplifier NONE} (unc c) (S.goal c s));
    val outer_O = outer "grp (sub G (if uunc G then H else H))";
    val outer_O' = outer "grp (sub G (if uunc G then H' else H'))";
    val outer_O2 = outer "grp (sub G (if uo G H then H else H))";
    val outer_lp = outer "cgrp (lp G)";
    val outer_O3 = outer "grp (sub G (if ulp G then H else H))";

    (*f in one table, at each setting of the option; each result as without the cache.  The
      searches made at each setting*)
    fun sweep name config range fs =
      range |> map (fn l =>
        let
          val c = config l ctxt;
          val (rs, n) = in_table (fn c' => map (fn f => f c') fs) c;
          val rs' = map (fn f => f (without_cache c)) fs;
        in
          if rs = rs' then (n, rs)
          else error (name ^ " " ^ string_of_int l ^ ":\n" ^ cat_lines rs ^ "\n" ^ cat_lines rs')
        end);
    fun made_list name (xs: (int * string list) list) =
      out (name ^ ": " ^ commas (map (string_of_int o #1) xs));
    fun results (xs: (int * string list) list) =
      out ("   results: " ^ commas (distinct (op =) (maps #2 xs)));
    val limit = Config.put Concept_Search.goal_limit;

    (*7. Three levels: X is taken inside O; O is kept, its goals with those that X paid; O is
      then asked inside O2.  At every limit of goals, as without the cache; O asked again from
      outside is given (no search more), the same value and goals*)
    fun goals_of s =
      #goals (#2 (Concept_Search.search_with_counts
        {max_distance = NONE, closing = Concept_Search.simplifier NONE}
        (unc (without_cache ctxt)) (S.goal ctxt s)));
    val goals_O2 = goals_of "grp (sub G (if uo G H then H else H))";
    val three = sweep "7, three levels" limit (0 upto goals_O2 + 1) [x_alone, outer_O, outer_O2];
    val _ = made_list "7, three levels, searches made at each limit" three;
    val again =
      sweep "7, O twice" limit (0 upto goals_O2 + 1) [x_alone, outer_O]
      ~~ sweep "7, O twice" limit (0 upto goals_O2 + 1) [x_alone, outer_O, outer_O];
    val _ = \<^assert> (forall (fn ((n, rs), (n', rs')) => n = n' andalso rs @ [List.last rs] = rs') again);

    (*7. The outermost search for cgrp (lp G) stopped by its own limit, found and cut short, or
      not: asked again from outside it is given, the same value and goals; inside O3 its record
      is not taken where its goals are more than the room*)
    val goals_O3 = goals_of "grp (sub G (if ulp G then H else H))";
    fun lp_cases config =
      let
        val once = sweep "7, cgrp (lp G)" config (0 upto goals_O3 + 1) [outer_lp, outer_O3];
        val twice = sweep "7, cgrp (lp G) twice" config (0 upto goals_O3 + 1) [outer_lp, outer_lp, outer_O3];
        fun compare ((n: int, [r1, r3]), (n', [r1', r2', r3'])) =
              if n = n' andalso r1 = r1' andalso r1 = r2' andalso r3 = r3' then r1
              else error ("7, cgrp (lp G) asked again:\n" ^ cat_lines [r1, r3, r1', r2', r3'])
          | compare _ = error "7";
      in (map compare (once ~~ twice), once) end;
    val (kinds, once) = lp_cases limit;
    val _ = made_list "7, cgrp (lp G) then O3, searches made at each limit" once;
    val _ = out ("   cgrp (lp G) alone: " ^ commas (distinct (op =) kinds));
    val _ = \<^assert> (exists (String.isPrefix "found, cut short") kinds andalso exists (String.isPrefix "stopped") kinds);
    val (kinds1, once1) =
      lp_cases (fn l => limit l #> Config.put Concept_Search.max_solution_number 1);
    val _ = made_list "7, one solution wanted, searches made at each limit" once1;
    val _ = out ("   cgrp (lp G) alone: " ^ commas (distinct (op =) kinds1));

    (*8. The depth bound: at every bound, X alone, O and O' (X at the same start), O2 (X one
      level deeper), each as without the cache*)
    val depths =
      sweep "8, depth" (Config.put Concept_Search.max_search_distance) (0 upto 8)
        [x_alone, outer_O, outer_O', outer_O2];
    val _ = made_list "8, X, O, O', O2: searches made at each depth bound" depths;
    val _ = results depths;
    val depths' =
      sweep "8, depth" (Config.put Concept_Search.max_search_distance) (0 upto 8)
        [outer_O2, outer_O, outer_O', x_alone];
    val _ = made_list "8, O2, O, O', X: searches made at each depth bound" depths';
    (*at some bound X is made again inside O (its record of the start 0 does not serve at the
      start 1), and that record, which does not fit, serves O' at the same start*)
    fun made_upto d k =
      #1 (hd (sweep "8" (Config.put Concept_Search.max_search_distance) [d]
        (take k [x_alone, outer_O, outer_O', outer_O2])));
    val steps8 =
      (0 upto 8) |> map (fn d => map (made_upto d) [1, 2, 3, 4]);
    val _ = out ("8, made after X, O, O', O2 at each bound: " ^
      commas (map (fn ns => "[" ^ commas (map string_of_int ns) ^ "]") steps8));
    val _ =
      \<^assert> (exists (fn [a, b, c, _] => b - a >= 2 andalso c - b = 1 | _ => false) steps8);

    (*9. cgrp (lp G) with conditions has a step that leaves one: asked at the distance 0 (O3)
      and at the distance 1 (under qq_grp), its record is not taken at the other distance.
      Without conditions (under qq2_grp) the step is not met: the record is taken*)
    val at_1 = outer "grp (qq G H)" and at_1' = outer "grp (qq2 G H)";
    val at_0' = outer "grp (sub G (if uunclp G then H else H))";
    val n0 = made_by ctxt [ignore o outer_O3] and n1 = made_by ctxt [ignore o at_1];
    val n01 = made_by ctxt [ignore o outer_O3, ignore o at_1];
    val m0 = made_by ctxt [ignore o at_0'] and m1 = made_by ctxt [ignore o at_1'];
    val m01 = made_by ctxt [ignore o at_0', ignore o at_1'];
    val _ = out ("9, with conditions: " ^ commas (map string_of_int [n0, n1, n01]) ^
      "; without: " ^ commas (map string_of_int [m0, m1, m01]));
    (*with conditions, cgrp (lp G) is made again under qq (the searches inside it without
      conditions are taken); without, only qq2 is made*)
    val _ = \<^assert> (n01 >= n0 + 2 andalso m01 = m0 + 1);
    val _ =
      \<^assert> (#1 (in_table (fn c => [outer_O3 c, at_1 c, at_0' c, at_1' c]) ctxt) =
        map (fn f => f (without_cache ctxt)) [outer_O3, at_1, at_0', at_1']);

    (*9, through a hit: cgrp (lp G) is asked first on its own, then given inside the search for
      grp (mm G) that the condition of qq3_grp starts, whose own steps leave no condition; its
      record has the step that leaves one from the book of that hit, so where it is asked again
      at the distance 1 (under qq4_grp) it is made again, and cgrp (lp G) in it too*)
    val qq3_at_0 = outer "grp (qq3 G H)" and qq3_at_1 = outer "grp (qq4 G H)";
    val k3 = made_by ctxt [ignore o qq3_at_0];
    val k0 = made_by ctxt [ignore o outer_lp, ignore o qq3_at_0];
    val k01 = made_by ctxt [ignore o outer_lp, ignore o qq3_at_0, ignore o qq3_at_1];
    val _ = out ("9, through a hit: " ^ commas (map string_of_int [k3, k0, k01]));
    (*cgrp (lp G) is given inside: no search more than without asking it first*)
    val _ = \<^assert> (k0 = k3);
    (*under qq4_grp: qq4, grp (mm G) and cgrp (lp G) are made*)
    val _ = \<^assert> (k01 >= k0 + 3);
    val _ =
      \<^assert> (#1 (in_table (fn c => [outer_lp c, qq3_at_0 c, qq3_at_1 c]) ctxt) =
        map (fn f => f (without_cache ctxt)) [outer_lp, qq3_at_0, qq3_at_1]);
  \<close>
  show ?thesis ..
qed


text \<open>The first step that closes a goal at once is its only step
  (CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md 3.2): its siblings judge no depth.  The search X1
  for grp (xc G) tells grp (xa G) one step further, at the distance 1, which xa_grp closes at
  once; xa_far, its sibling, has a goal and would judge the depth 2 there.  X1 is first made by
  itself, at the start 0, from the user's simp; then the closing of the condition of O1,
  grp (sub G (if ux G then H else H)), rewrites ux G and asks X1 at the start 1.\<close>

consts ux :: "'a grp \<Rightarrow> bool"

axiomatization xa :: "'a grp \<Rightarrow> 'a grp" and xb :: "'a grp \<Rightarrow> 'a grp"
    and xc :: "'a grp \<Rightarrow> 'a grp"
  where xa_grp: "grp G \<Longrightarrow> grp (xa G)"
    and xa_far: "cgrp (xb G) \<Longrightarrow> grp (xa G)"
    and xc_grp: "grp (xa G) \<Longrightarrow> grp (xc G)"

declare xa_grp [concept_intro] and xa_far [concept_intro] and xc_grp [concept_intro]

simproc_setup passive user_x ("ux G") = \<open>fn _ => fn ctxt => fn ct =>
  (Concept_Search.search_unconditional (Concept_Search.simplifier NONE) ctxt
     (HOLogic.mk_Trueprop
       (Syntax.check_term ctxt
         (Const (\<^const_name>\<open>grp\<close>, dummyT) $
           (Const (\<^const_name>\<open>xc\<close>, dummyT) $ Thm.term_of (Thm.dest_arg ct)))));
   NONE)\<close>

lemma
  fixes G :: "'a grp" and H :: "'a set"
  assumes g [concept_intro]: "grp G" and h: "H \<subseteq> mon.carrier (grp.mon G)"
  shows True
proof -
  ML_val \<open>
    val ctxt = Config.put Concept_Search.max_search_distance 3 \<^context>;
    val ss_x =
      Simplifier.simpset_of
        (put_simpset HOL_basic_ss ctxt
         |> Simplifier.add_proc \<^simproc>\<open>user_x\<close>
         |> Simplifier.add_simps @{thms if_cancel subset_refl});
    fun x c = Concept_Type.note_call_simpset ss_x (put_simpset ss_x c);
    fun x1_alone c = (simp_on (x c) "ux G"; "X1");
    fun outer_O1 c =
      shown c (Concept_Search.search_with_counts
        {max_distance = NONE, closing = Concept_Search.simplifier NONE} (x c)
        (S.goal c "grp (sub G (if ux G then H else H))"));
    (*the record of X1 at the start 0 has the depth 0: at the depth bound 3 it serves at the
      start 1, and X1 is not made again inside O1 (mutant: all steps are handed back, xa_far
      judges the depth 2, and the record does not serve: 3 searches)*)
    val (rs, n) = in_table (fn c => [x1_alone c, outer_O1 c]) ctxt;
    val _ =
      S.expect
       [("X1 then O1: the searches made", "2", string_of_int n),
        ("X1 then O1: as without the cache", "true",
          Bool.toString (rs = [x1_alone (without_cache ctxt), outer_O1 (without_cache ctxt)]))];
  \<close>
  show ?thesis ..
qed

end
