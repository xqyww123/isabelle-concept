(*the cache of the searches: the premises dealt with in the context, item 7 of the key
  (WITH_CONCEPT_CACHE_PLAN.md, 8.1, item 5)*)
theory Search_Cache_Handled_Test
  imports Search_Cache_Places_Test
begin

text \<open>The search Q for cc5 K is started by a procedure of the selector Simpset on trigb G K.  It
  is met at two kinds of places, each time with the premise cc5 K of the simplifier, with
  making_form, and with the same premises of the simpset of the call:
  \<^item> S: a closing of the outer search assumes cc5 K (taken apart: making_form is false there),
    and a procedure of the user's simpset runs the selector Simpset on trigb G K;
  \<^item> R: the selector Simpset, giving the outer goal its form, assumes cc5 K under imp_cong
    (only registered) and rewrites trigb G K.
  Then the same with the premise xin K at R and at N, below.
  Then two premises that both give grp K0, dealt with in either order.
  cc5 is a concept of its own: the stand-in of Search_Nested_Test, which searches for every
  fact on grp, cgrp and mon that the selector Simpset meets, would prove a hypothesis cgrp K
  away.\<close>

concept 'a cc5 = carrier :: "'a set"

consts t5 :: "'a grp \<Rightarrow> 'a cc5 \<Rightarrow> bool"
  trigb :: "'a grp \<Rightarrow> 'a cc5 \<Rightarrow> bool"
  xin :: "'a cc5 \<Rightarrow> bool"
  t5x :: "'a grp \<Rightarrow> 'a cc5 \<Rightarrow> bool"

axiomatization o5s o5s' :: "'a grp \<Rightarrow> 'a cc5 \<Rightarrow> 'a grp"
    and o5r o5r' :: "'a grp \<Rightarrow> 'a cc5 \<Rightarrow> bool \<Rightarrow> 'a grp"
  where r5s: "(cc5 K \<Longrightarrow> t5 G K) \<Longrightarrow> grp (o5s G K)"
    and r5s': "(cc5 K \<Longrightarrow> t5 G K) \<Longrightarrow> grp (o5s' G K)"
    and r5r: "grp G \<Longrightarrow> grp (o5r G K b)"
    and r5r': "grp G \<Longrightarrow> grp (o5r' G K b)"

declare r5s [concept_intro] and r5s' [concept_intro] and r5r [concept_intro]
  and r5r' [concept_intro]

text \<open>Place N: a closing by rewriting_and_lookup has xin K, a hypothesis in force, as a premise
  of its simplifier, put by Simplifier.add_prems without the handler.  A hypothesis in force is
  never a concept fact (a premise with one is a condition: is_concept_premise); xin K has work
  for the handler by the extraction rule xin_cc5.  At R the selector Simpset assumes xin K
  (only registered).\<close>

axiomatization o5n o5n' n5 :: "'a grp \<Rightarrow> 'a cc5 \<Rightarrow> 'a grp"
  where xin_cc5: "xin K \<Longrightarrow> cc5 K"
    and r5n: "(xin K \<Longrightarrow> grp (n5 G K)) \<Longrightarrow> grp (o5n G K)"
    and r5n': "(xin K \<Longrightarrow> grp (n5 G K)) \<Longrightarrow> grp (o5n' G K)"
    and n5_r: "t5 G K \<Longrightarrow> grp (n5 G K)"

declare xin_cc5 [concept_extraction]
declare r5n [concept_intro] and r5n' [concept_intro] and n5_r [concept_intro]

ML \<open>
  val seen5 = Unsynchronized.ref ([]: string list);
  (*the searches made by Q and inside it*)
  val q_made = Unsynchronized.ref 0;
\<close>

simproc_setup passive u5 ("t5 G K") = \<open>fn _ => fn ctxt => fn ct =>
  (case Thm.term_of ct of
    _ $ G $ K =>
      (Concept_Type.selector_rewrite ctxt
        (Thm.cterm_of ctxt
          (Syntax.check_term ctxt (Const (\<^const_name>\<open>trigb\<close>, dummyT) $ G $ K)));
       NONE)
  | _ => NONE)\<close>

simproc_setup passive s5 ("trigb G K") = \<open>fn _ => fn ctxt => fn ct =>
  (case Thm.term_of ct of
    _ $ _ $ K =>
      (Unsynchronized.change seen5 (cons
        ("[handled " ^
          commas (map (fn {prop, how, prems, fresh, ...} =>
            S.show ctxt prop ^ " " ^
            (case how of Concept_Reasoner.Taken_Apart => "apart" | Concept_Reasoner.Registered_Only => "registered" | Concept_Reasoner.Merged => "merged") ^
            " (" ^ commas (map (S.show ctxt) prems) ^ ")" ^ (if is_some fresh then " fresh" else ""))
            (Concept_Reasoner.handled_premises ctxt)) ^
          "; making_form " ^ Bool.toString (Concept_Type.making_form ctxt) ^ "; prems " ^
          commas (map (S.show ctxt o Thm.prop_of) (Simplifier.prems_of ctxt)) ^ "] " ^
        (case
          Concept_Search.search_unconditional Concept_Search.no_closing
            (Concept_Search.count_made_for_tests q_made ctxt)
            (HOLogic.mk_Trueprop (Syntax.check_term ctxt (Const (\<^const_name>\<open>cc5\<close>, dummyT) $ K)))
         of SOME found => S.derivation ctxt (#derivation found) | NONE => "none")));
       NONE)
  | _ => NONE)\<close>

text \<open>The same search, started with a proved fact among the premises of the simplifier (TrueI,
  which assumes nothing): inside a run of the selector Simpset, the premises of the simpset of the
  call stay those of the simpset that the run replaced, so only that list differs.\<close>

consts trigp :: "'a grp \<Rightarrow> 'a cc5 \<Rightarrow> bool"

simproc_setup passive s5p ("trigp G K") = \<open>fn _ => fn ctxt => fn ct =>
  (case Thm.term_of ct of
    _ $ _ $ K =>
      (Unsynchronized.change seen5 (cons
        (case
          Concept_Search.search_unconditional Concept_Search.no_closing
            (Concept_Search.count_made_for_tests q_made (Simplifier.add_prems @{thms TrueI} ctxt))
            (HOLogic.mk_Trueprop (Syntax.check_term ctxt (Const (\<^const_name>\<open>cc5\<close>, dummyT) $ K)))
         of SOME _ => "found" | NONE => "none"));
       NONE)
  | _ => NONE)\<close>

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (fn ctxt =>
  ctxt |> Simplifier.add_proc \<^simproc>\<open>s5\<close> |> Simplifier.add_proc \<^simproc>\<open>s5p\<close>
  |> Simplifier.add_cong @{thm imp_cong}))\<close>

lemma
  fixes G K0 :: "'a grp" and K :: "'a cc5"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val ss5 = Simplifier.simpset_of (ctxt |> Simplifier.add_proc \<^simproc>\<open>u5\<close>);
    fun in5 c = Concept_Type.note_call_simpset ss5 (put_simpset ss5 c);
    fun outer closing s c =
      (seen5 := []; calls := 0;
       ignore (Concept_Search.search_with_counts {max_distance = NONE, closing = closing}
         (in5 c) (S.goal c s));
       ("stand-in calls " ^ string_of_int (! calls)) :: ! seen5);
    val simp = Concept_Search.simplifier NONE;
    fun made fs = made_by ctxt (map (fn f => ignore o f) fs);
    fun q fs = (q_made := 0; ignore (made fs); ! q_made);
    fun apart name f f' =
      let
        val (n, n', both, ff) = (q [f], q [f'], q [f, f'], q [f, f]);
        val (rs, _) = in_table (fn c => (f c, f' c)) ctxt;
        val rs' = (f (without_cache ctxt), f' (without_cache ctxt));
        val _ = out ("5, " ^ name ^ ": " ^ string_of_int n ^ ", " ^ string_of_int n' ^ ", both " ^
          string_of_int both ^ ", the first twice " ^ string_of_int ff ^ "\n   Q: " ^
          commas (#1 rs) ^ "\n   Q at the other: " ^ commas (#2 rs));
      in
        expect name (n >= 1 andalso n' >= 1 andalso both = n + n' andalso ff = n andalso rs = rs')
      end;
    fun shared name f f' = expect name (q [f, f'] = q [f]);

    (*taken apart (S) and only registered (R)*)
    val S1 = outer simp "grp (o5s G K)" and S2 = outer simp "grp (o5s' G K)";
    val R1 = outer simp "grp (o5r G K (cc5 K \<longrightarrow> trigb G K))";
    val R2 = outer simp "grp (o5r' G K (cc5 K \<longrightarrow> trigb G K))";
    val _ = apart "taken apart, only registered" S1 R1;
    val _ = shared "taken apart at both" S1 S2;
    val _ = shared "only registered at both" R1 R2;

    (*only registered (R) and without the handler (N): not yet; at N the hypothesis in force
      cc5 K does not reach the simplifier of the closing, so Q there differs in its premises
      too (concept A1, 2026-12-08)*)

    (*only registered (R) and without the handler (N), under the closing by rewriting*)
    val rewriting = Former_Scheme.rewriting_and_lookup NONE NONE;
    val N1 = outer rewriting "grp (o5n G K)" and N2 = outer rewriting "grp (o5n' G K)";
    val R1x = outer rewriting "grp (o5r G K (xin K \<longrightarrow> trigb G K))";
    val R2x = outer rewriting "grp (o5r' G K (xin K \<longrightarrow> trigb G K))";
    val _ = apart "only registered, without the handler" R1x N1;
    val _ = shared "without the handler at both" N1 N2;
    val _ = shared "only registered at both, by rewriting" R1x R2x;

    (*a proved fact more among the premises of the simplifier, inside a run of the selector
      Simpset*)
    fun in_run s c =
      (seen5 := []; ignore (Concept_Type.selector_rewrite (in5 c) (Thm.cterm_of c (Syntax.read_term c s)));
       ! seen5);
    val with_fact = in_run "trigp G K" and without_fact = in_run "trigb G K";
    val (a, b, ab, aa) =
      (q [with_fact], q [without_fact], q [with_fact, without_fact], q [with_fact, with_fact]);
    val _ = out ("5, a proved fact among the premises of the simplifier: " ^
      commas (map string_of_int [a, b, ab, aa]));
    val _ = expect "5, a proved fact among the premises of the simplifier"
      (a >= 1 andalso b >= 1 andalso ab = a + b andalso aa = a);

    (*two premises that both give grp K0, dealt with in the two orders, then the premises of
      the simplifier in one order: not given at the other order; at the same order, given*)
    val P1 = Thm.assume (Thm.cterm_of ctxt (S.goal ctxt "cgrp K0"));
    val P2 = Thm.assume (Thm.cterm_of ctxt (S.goal ctxt "grp K0"));
    fun dealt ths c =
      c |> fold (fn th => #2 o Simplifier.mksimps_context th) ths |> Simplifier.add_prems [P1, P2];
    fun asked ths c =
      let val c' = dealt ths (Concept_Type.note_call_simpset ss5 c)
      in [shown c' (searched c' "grp K0")] end;
    val (f12, f21) = (asked [P1, P2], asked [P2, P1]);
    val (a, b, ab, aa) = (made [f12], made [f21], made [f12, f21], made [f12, f12]);
    val (rs, _) = in_table (fn c => (f12 c, f21 c)) ctxt;
    val _ = out ("5, the order of dealing: " ^ string_of_int a ^ ", " ^ string_of_int b ^
      ", both " ^ string_of_int ab ^ ", the first twice " ^ string_of_int aa ^ "\n   " ^
      commas (#1 rs) ^ "\n   " ^ commas (#2 rs));
    val _ =
      expect "5, the order of dealing"
        (a >= 1 andalso ab = a + b andalso aa = a andalso
         rs = (f12 (without_cache ctxt), f21 (without_cache ctxt)));
  \<close>
  show ?thesis ..
qed



text \<open>A premise taken apart in a closing whose work starts a search: grp (sub G (core G)) gets
  its form by the stand-in's search for cgrp (center G), inside the outer search.  The item of
  that premise gets a fresh number, so Q, asked in two such closings, is made in both.\<close>

consts t5f :: "'a grp \<Rightarrow> 'a cc5 \<Rightarrow> bool"

axiomatization o5f o5f' :: "'a grp \<Rightarrow> 'a cc5 \<Rightarrow> 'a grp"
  where r5f: "(grp (sub G (core G)) \<Longrightarrow> t5f G K) \<Longrightarrow> grp (o5f G K)"
    and r5f': "(grp (sub G (core G)) \<Longrightarrow> t5f G K) \<Longrightarrow> grp (o5f' G K)"

declare r5f [concept_intro] and r5f' [concept_intro]

simproc_setup passive u5f ("t5f G K") = \<open>fn _ => fn ctxt => fn ct =>
  (case Thm.term_of ct of
    _ $ G $ K =>
      (Concept_Type.selector_rewrite ctxt
        (Thm.cterm_of ctxt
          (Syntax.check_term ctxt (Const (\<^const_name>\<open>trigb\<close>, dummyT) $ G $ K)));
       NONE)
  | _ => NONE)\<close>

lemma
  fixes G :: "'a grp" and K :: "'a cc5"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val ss = Simplifier.simpset_of (ctxt |> Simplifier.add_proc \<^simproc>\<open>u5f\<close>);
    fun outer s c =
      (seen5 := [];
       ignore (Concept_Search.search_with_counts
         {max_distance = NONE, closing = Concept_Search.simplifier NONE}
         (Concept_Type.note_call_simpset ss (put_simpset ss c)) (S.goal c s));
       ! seen5);
    val Fa = outer "grp (o5f G K)" and Fb = outer "grp (o5f' G K)";
    fun q fs = (q_made := 0; ignore (made_by ctxt (map (fn f => ignore o f) fs)); ! q_made);
    val (a, ab) = (q [Fa], q [Fa, Fb]);
    val (rs, _) = in_table Fa ctxt;
    val _ = out ("5, a fresh item: Q made " ^ string_of_int a ^ ", in two closings " ^
      string_of_int ab ^ "\n   " ^ commas rs);
    (*the asks of Q under the fresh item are made again in the second closing; the others,
      with no premise dealt with, are given*)
    val fresh = length (filter (String.isSubstring " fresh") rs);
    val _ = expect "5, a fresh item" (fresh >= 1 andalso ab = a + fresh);
  \<close>
  show ?thesis ..
qed

end
