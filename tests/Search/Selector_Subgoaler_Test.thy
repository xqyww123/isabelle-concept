theory Selector_Subgoaler_Test
  imports Search_Toys_Test
begin

text \<open>The subgoaler of the selector Simpset (selector_simpset_init in concept_type.ML): a
  condition concept t without schematic variables is closed by a premise of the simplifier that
  states it, else handed to the solvers as written, where concept_condition searches it; every
  other condition is simplified first, by asm_simp_tac.  Each line is what a call gives and its
  counters, as Toy.counted gives them, or the line of Toy.run for a goal by a method.  The calls
  run with the cache of searches, as the package runs them; the line of a call without the cache
  has no count of searches, which is 0 there.  Every line is written to
  selector_subgoaler_test.out in this directory at once, and the check at the end fails on a line
  that differs from the expected one.\<close>

text \<open>dq_e: an equation whose condition holds its left side; dr_e1 and dr_e2: two such
  equations, the second rewriting what the first gives; pe: one such equation, with no rule for
  pv\<close>

axiomatization dq_p dq_v dq_f :: "'a tc \<Rightarrow> 'a tc"
  where dq_r: "concept (dq_f x) \<Longrightarrow> concept (dq_v x)"
    and dq_e: "concept (dq_p x) \<Longrightarrow> dq_p x = dq_v x"
axiomatization dr_p dr_q dr_v dr_f :: "'a tc \<Rightarrow> 'a tc"
  where dr_r: "concept (dr_f x) \<Longrightarrow> concept (dr_v x)"
    and dr_e1: "concept (dr_p x) \<Longrightarrow> dr_p x = dr_q x"
    and dr_e2: "concept (dr_q x) \<Longrightarrow> dr_q x = dr_v x"
axiomatization pp pv :: "'a tc \<Rightarrow> 'a tc" where pe: "concept (pp x) \<Longrightarrow> pp x = pv x"
declare dq_r [concept_intro] and dr_r [concept_intro]

text \<open>e4: a condition that is no concept fact, which k4 rewrites; e4n: the same with no rule for
  kk4n.  e5: a condition written off its form, concept (w5 x), whose form is concept (u5 x)\<close>

axiomatization hh4 bb4 hh4n bb4n :: "nat \<Rightarrow> 'a tc" and kk4 kk4n :: "nat \<Rightarrow> nat" and cc4 :: nat
    and Q4 :: "nat \<Rightarrow> bool"
  where e4: "Q4 (kk4 n) \<Longrightarrow> hh4 n = bb4 n" and k4: "kk4 n = cc4"
    and e4n: "Q4 (kk4n n) \<Longrightarrow> hh4n n = bb4n n"
axiomatization w5 u5 l5 r5 :: "'a tc \<Rightarrow> 'a tc"
  where s5: "w5 x = u5 x" and e5: "concept (w5 x) \<Longrightarrow> l5 x = r5 x"

text \<open>e6, whose condition concept (w6 x) an equation w6 T = u6 T of the running simplification
  would rewrite; c7, a rule on concept itself, which rewrites the condition of e7; e9, whose
  condition a premise states.  c4i_e: a condition off its form, concept (c4i_w (c4i_m x)), whose
  form is concept (c4i_u x); the equations put in by concept_import_simp\<close>

axiomatization w6 u6 l6 r6 :: "'a tc \<Rightarrow> 'a tc" and P6 :: "'a tc \<Rightarrow> bool"
  where e6: "concept (w6 x) \<Longrightarrow> l6 x = r6 x"
axiomatization w7 u7 l7 r7 :: "'a tc \<Rightarrow> 'a tc" and P7 :: "'a tc \<Rightarrow> bool"
  where c7: "concept (w7 x) = concept (u7 x)" and e7: "concept (w7 x) \<Longrightarrow> l7 x = r7 x"
axiomatization w9 l9 r9 :: "'a tc \<Rightarrow> 'a tc" and P9 :: "'a tc \<Rightarrow> bool" and B9 :: bool
  where e9: "concept (w9 x) \<Longrightarrow> l9 x = r9 x"
axiomatization c4i_w c4i_u c4i_l c4i_r c4i_m :: "'a tc \<Rightarrow> 'a tc"
  where c4i_s: "c4i_w (c4i_m x) = c4i_u x" and c4i_e: "concept (c4i_w y) \<Longrightarrow> c4i_l y = c4i_r y"

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset
  (fold Simplifier.add_simp @{thms dq_e dr_e1 dr_e2 pe e4 k4 e4n s5 e5 e6 c7 e7 e9}))\<close>
declare c4i_s [concept_import_simp] and c4i_e [concept_import_simp]

ML \<open>
structure SST =
struct

val out_path =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "selector_subgoaler_test.out");
val lines = Unsynchronized.ref ([]: string list);
(*the file is written again after every line: a later failure loses nothing*)
fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

(*the context of Toy, with or without the cache of searches, at a simp depth limit; a :: nat
  fixed beside T*)
fun context thy cache n =
  Toy.context thy [] cache |> Config.put Raw_Simplifier.simp_depth_limit n
  |> Proof_Context.add_fixes [(Binding.name "a", SOME \<^typ>\<open>nat\<close>, NoSyn)] |> #2;
fun read_prop ctxt s = Thm.cterm_of ctxt (Syntax.read_prop ctxt s);
fun assumed s ctxt = Assumption.add_assumes [read_prop ctxt s] ctxt |>> the_single;
(*facts assumed and handed to the package*)
fun handed facts ctxt =
  let val (ths, ctxt') = fold_map assumed facts ctxt
  in Concept_Reasoner.extract_concepts ths ctxt' end;

(*the calls*)
fun conv s ctxt =
  Thm.term_of (Thm.rhs_of
    (Concept_Type.selector_conv ctxt (Thm.cterm_of ctxt (Syntax.read_term ctxt s))));
(*the conclusion of the subgoal that selector_simp_tac leaves*)
fun simp_tac rules s ctxt =
  the (SINGLE (Concept_Type.selector_simp_tac ctxt rules 1) (Goal.init (read_prop ctxt s)))
  |> Thm.prems_of |> hd |> Logic.strip_imp_concl;
(*s, assumed, simplified by selector_simplify*)
fun simplified s ctxt =
  Thm.prop_of (the (Concept_Type.selector_simplify ctxt (Thm.assume (read_prop ctxt s))));

fun result (Exn.Res s) = Toy.one_line s
  | result (Exn.Exn exn) = "EXCEPTION " ^ Toy.one_line (Toy.clean (Runtime.exn_message exn));
(*the lines of a call, without the count of searches where the cache is off*)
fun shown_lines cache = if cache then I else Toy.without_searches;
(*a line: what f gives in ctxt and the counters of the call*)
fun check name f ctxt =
  let val (r, counts, _) = Toy.counted (fn c => Toy.shown c (f c)) ctxt in
    out (hd (shown_lines (Config.get ctxt Concept_Search.cache_for_tests)
      [name ^ " | " ^ result r ^ " | " ^ counts]))
  end;
(*a line: what f gives in ctxt under a counter of searches, and the counter*)
fun search_counter name f ctxt =
  let
    val counter = Unsynchronized.ref 0;
    val r =
      Exn.result (fn c => Toy.shown ctxt (f c)) (Concept_Search.with_search_counter counter ctxt);
  in out (name ^ " | " ^ result r ^ " | counter " ^ string_of_int (! counter)) end;
(*a line: a goal by a method at a simp depth limit, with or without the cache, as Toy.run
  gives it*)
fun toy name thy n facts concl m cache =
  out (name ^ " | " ^
    hd (shown_lines cache (Toy.run (Config.put_global Raw_Simplifier.simp_depth_limit n thy)
      {facts = facts, concl = concl, method = m, config = []} cache)));

fun finish expected =
  let
    val seen = rev (! lines);
    val bad =
      map_filter (fn (e, l) => if e = l then NONE else SOME ("expected: " ^ e ^ "\nseen:     " ^ l))
        (ListPair.zip (expected, seen));
  in
    if length seen <> length expected then
      error ("Selector_Subgoaler_Test: " ^ string_of_int (length seen) ^ " lines for " ^
        string_of_int (length expected))
    else if null bad then ()
    else error (cat_lines ("Selector_Subgoaler_Test:" :: bad))
  end;

end
\<close>

text \<open>An equation whose condition holds its left side: the goals of a call do not depend on
  simp_depth_limit, and the equation applies where its condition holds as written, at the limits
  40 and 41 alike.  The 33 goals are the bound on the searches around a search,
  concept_fact_max_nesting_depth, and one more.  With the chain dr_e1, dr_e2 and both conditions
  handed over, the goals likewise do not depend on simp_depth_limit, but the searches for one
  condition nest inside those for the other up to the step bound, and dr_p T stays.  The calls by
  simp and on the chain run without the cache.  The facts are handed over at the limit 3: if the
  subgoaler recursed on the condition again, handing them over at 40 would take minutes rather
  than seconds.\<close>

ML \<open>
  val _ = [40, 10, 3] |> List.app (fn n =>
    SST.toy ("one equation, concept (dq_p T) by simp, simp depth limit " ^ string_of_int n)
      \<^theory> n ["concept (dq_f T)"] "concept (dq_p T)" "simp" false);
  val ctxt_dr =
    SST.handed ["concept (dr_p T)", "concept (dr_q T)"] (SST.context \<^theory> false 3);
  val _ = [40, 10, 3] |> List.app (fn n =>
    SST.check ("the chain: selector_conv (dr_p T), concept (dr_p T) and concept (dr_q T) " ^
        "handed over, simp depth limit " ^ string_of_int n)
      (SST.conv "dr_p T") (Config.put Raw_Simplifier.simp_depth_limit n ctxt_dr));
  val ctxt3 = SST.handed ["concept (pp T)"] (SST.context \<^theory> true 3);
  val _ = [40, 41] |> List.app (fn n =>
    SST.check
      ("selector_conv (pp T), concept (pp T) handed over, simp depth limit " ^ string_of_int n)
      (SST.conv "pp T") (Config.put Raw_Simplifier.simp_depth_limit n ctxt3));
\<close>

text \<open>A condition that is no concept fact is simplified first: k4 rewrites the condition of e4,
  which the premise Q4 cc4 then closes.  A condition written off its form is closed where only
  its form is known\<close>

ML \<open>
  val ctxt0 = SST.context \<^theory> true 40;
  val (q, ctxt4) = SST.assumed "Q4 cc4" ctxt0;
  val ctxt4 = Simplifier.add_prems [q] ctxt4;
  val _ = SST.check "a condition that is no concept fact: selector_conv (hh4 a), Q4 cc4 a premise"
    (SST.conv "hh4 a :: nat tc") ctxt4;
  val _ = SST.check "the same without the premise" (SST.conv "hh4 a :: nat tc") ctxt0;
  val _ = SST.check "selector_conv (hh4n a), Q4 cc4 a premise, no rule for kk4n"
    (SST.conv "hh4n a :: nat tc") ctxt4;
  val ctxt5 = SST.handed ["concept (u5 T)"] ctxt0;
  val _ = SST.check "a condition off its form: selector_conv (l5 T), concept (u5 T) handed over"
    (SST.conv "l5 T") ctxt5;
  val _ = SST.check "the same, nothing handed over" (SST.conv "l5 T") ctxt0;
\<close>

text \<open>What only the running simplification has does not act on such a condition: a rule added
  for one call of selector_simp_tac rewrites the subgoal, not the condition concept (w6 T) of e6;
  nor does a premise w6 T = u6 T assumed during the run, in a tactic or in a conversion, so a
  fact on w6 T closes the condition and one on u6 T does not\<close>

ML \<open>
  val ctxt0 = SST.context \<^theory> true 40;
  val ctxt6 = SST.handed ["concept (u6 T)"] ctxt0;
  val ctxt6m = SST.handed ["concept (w6 T)"] ctxt0;
  val (w, ctxt6w) = SST.assumed "w6 T = u6 T" ctxt6;
  val _ =
    SST.check
      "a rule for one call: selector_simp_tac [w6 T = u6 T] on P6 (w6 T), concept (u6 T) handed over"
      (SST.simp_tac [w] "P6 (w6 T)") ctxt6w;
  val _ = SST.check "the same on P6 (l6 T)" (SST.simp_tac [w] "P6 (l6 T)") ctxt6w;
  val _ =
    SST.check
      "a premise assumed: selector_simp_tac on w6 T = u6 T \<Longrightarrow> P6 (l6 T), concept (u6 T) handed over"
      (SST.simp_tac [] "w6 T = u6 T \<Longrightarrow> P6 (l6 T)") ctxt6;
  val _ = SST.check "the same, concept (w6 T) handed over"
    (SST.simp_tac [] "w6 T = u6 T \<Longrightarrow> P6 (l6 T)") ctxt6m;
  val _ = SST.check "selector_conv (w6 T = u6 T \<longrightarrow> P6 (l6 T)), concept (u6 T) handed over"
    (SST.conv "w6 T = u6 T \<longrightarrow> P6 (l6 T)") ctxt6;
\<close>

text \<open>A condition off its form whose fact is known on its form only: the search tells the
  condition as written, then its form, two goals.  A premise that states the condition closes
  it, in a conversion and in selector_simplify, without a search; a premise that would leave a
  subgoal does not close it, the search does; a conjunct is no premise, and the search finds
  nothing\<close>

ML \<open>
  val ctxt0 = SST.context \<^theory> true 40;
  val ctxt4 = SST.handed ["concept (c4i_u T)"] ctxt0;
  val _ =
    SST.check "a fact on the form: selector_conv (c4i_l (c4i_m T)), concept (c4i_u T) handed over"
      (SST.conv "c4i_l (c4i_m T)") ctxt4;
  val _ = SST.check "a premise states the condition: selector_conv (concept (w9 T) \<longrightarrow> P9 (l9 T))"
    (SST.conv "concept (w9 T) \<longrightarrow> P9 (l9 T)") ctxt0;
  val _ = SST.check "selector_simplify (concept (w9 T) \<Longrightarrow> P9 (l9 T))"
    (SST.simplified "concept (w9 T) \<Longrightarrow> P9 (l9 T)") ctxt0;
  val _ = SST.search_counter "the same under a counter of searches"
    (SST.simplified "concept (w9 T) \<Longrightarrow> P9 (l9 T)") ctxt0;
  val ctxt9 = SST.handed ["concept (w9 T)"] ctxt0;
  val _ =
    SST.check
      "selector_simplify ((B9 \<Longrightarrow> concept (w9 T)) \<Longrightarrow> P9 (l9 T)), concept (w9 T) handed over"
      (SST.simplified "(B9 \<Longrightarrow> concept (w9 T)) \<Longrightarrow> P9 (l9 T)") ctxt9;
  val _ = SST.check "selector_conv (concept (w9 T) \<and> P9 (l9 T))"
    (SST.conv "concept (w9 T) \<and> P9 (l9 T)") ctxt0;
\<close>

text \<open>A rule on concept itself, c7, rewrites a concept fact where it stands in a term, not the
  condition concept (w7 T) of e7, which is searched as written: a fact on u7 T does not close it,
  one on w7 T does, and in selector_simplify the premise concept (w7 T), which c7 rewrites, no
  longer closes it.  The rule c7i of the intro table, concept (u7 x) \<Longrightarrow> concept (w7 x), says
  what c7 says to the search\<close>

ML \<open>
  val ctxt0 = SST.context \<^theory> true 40;
  val ctxt7 = SST.handed ["concept (u7 T)"] ctxt0;
  val ctxt7w = SST.handed ["concept (w7 T)"] ctxt0;
  val _ = SST.check "a rule on concept: selector_conv (l7 T), concept (u7 T) handed over"
    (SST.conv "l7 T") ctxt7;
  val _ = SST.check "selector_conv (concept (w7 T)), concept (u7 T) handed over"
    (SST.conv "concept (w7 T)") ctxt7;
  val _ = SST.check "selector_simplify (concept (w7 T) \<Longrightarrow> P7 (l7 T))"
    (SST.simplified "concept (w7 T) \<Longrightarrow> P7 (l7 T)") ctxt0;
  val _ = SST.check "selector_conv (l7 T), concept (w7 T) handed over" (SST.conv "l7 T") ctxt7w;
\<close>

lemma c7i [concept_intro]: "concept (u7 x) \<Longrightarrow> concept (w7 x)"
  sorry

ML \<open>
  val ctxt0 = SST.context \<^theory> true 40;
  val ctxt7 = SST.handed ["concept (u7 T)"] ctxt0;
  val _ = SST.check "with c7i: selector_conv (l7 T), concept (u7 T) handed over"
    (SST.conv "l7 T") ctxt7;
  val _ = SST.toy "with c7i: concept (w7 T) by concept_fact" \<^theory> 40 ["concept (u7 T)"]
    "concept (w7 T)" "concept_fact" true;
  val _ = SST.check "with c7i: selector_simplify (concept (w7 T) \<Longrightarrow> P7 (l7 T))"
    (SST.simplified "concept (w7 T) \<Longrightarrow> P7 (l7 T)") ctxt0;
\<close>

ML \<open>
  val _ = SST.finish
   ["one equation, concept (dq_p T) by simp, simp depth limit 40 | failed; goals 33; steps 0; closings 0 held, 0 open",
    "one equation, concept (dq_p T) by simp, simp depth limit 10 | failed; goals 33; steps 0; closings 0 held, 0 open",
    "one equation, concept (dq_p T) by simp, simp depth limit 3 | failed; goals 33; steps 0; closings 0 held, 0 open",
    "the chain: selector_conv (dr_p T), concept (dr_p T) and concept (dr_q T) handed over, simp depth limit 40 | dr_p T | goals 169; steps 151; closings 0 held, 0 open",
    "the chain: selector_conv (dr_p T), concept (dr_p T) and concept (dr_q T) handed over, simp depth limit 10 | dr_p T | goals 169; steps 151; closings 0 held, 0 open",
    "the chain: selector_conv (dr_p T), concept (dr_p T) and concept (dr_q T) handed over, simp depth limit 3 | dr_p T | goals 169; steps 151; closings 0 held, 0 open",
    "selector_conv (pp T), concept (pp T) handed over, simp depth limit 40 | pv T | goals 33; steps 33; closings 0 held, 0 open; searches 34",
    "selector_conv (pp T), concept (pp T) handed over, simp depth limit 41 | pv T | goals 33; steps 33; closings 0 held, 0 open; searches 34",
    "a condition that is no concept fact: selector_conv (hh4 a), Q4 cc4 a premise | bb4 a | goals 0; steps 2; closings 0 held, 0 open; searches 0",
    "the same without the premise | hh4 a | goals 0; steps 1; closings 0 held, 0 open; searches 0",
    "selector_conv (hh4n a), Q4 cc4 a premise, no rule for kk4n | hh4n a | goals 0; steps 0; closings 0 held, 0 open; searches 0",
    "a condition off its form: selector_conv (l5 T), concept (u5 T) handed over | r5 T | goals 2; steps 2; closings 0 held, 0 open; searches 1",
    "the same, nothing handed over | l5 T | goals 2; steps 1; closings 0 held, 0 open; searches 1",
    "a rule for one call: selector_simp_tac [w6 T = u6 T] on P6 (w6 T), concept (u6 T) handed over | P6 (u6 T) | goals 0; steps 1; closings 0 held, 0 open; searches 0",
    "the same on P6 (l6 T) | P6 (l6 T) | goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "a premise assumed: selector_simp_tac on w6 T = u6 T \<Longrightarrow> P6 (l6 T), concept (u6 T) handed over | P6 (l6 T) | goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "the same, concept (w6 T) handed over | P6 (r6 T) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "selector_conv (w6 T = u6 T \<longrightarrow> P6 (l6 T)), concept (u6 T) handed over | w6 T = u6 T \<longrightarrow> P6 (l6 T) | goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "a fact on the form: selector_conv (c4i_l (c4i_m T)), concept (c4i_u T) handed over | c4i_r (c4i_m T) | goals 2; steps 2; closings 0 held, 0 open; searches 1",
    "a premise states the condition: selector_conv (concept (w9 T) \<longrightarrow> P9 (l9 T)) | concept (w9 T) \<longrightarrow> P9 (r9 T) | goals 0; steps 2; closings 0 held, 0 open; searches 0",
    "selector_simplify (concept (w9 T) \<Longrightarrow> P9 (l9 T)) | concept (w9 T) \<Longrightarrow> P9 (r9 T) | goals 0; steps 1; closings 0 held, 0 open; searches 0",
    "the same under a counter of searches | concept (w9 T) \<Longrightarrow> P9 (r9 T) | counter 0",
    "selector_simplify ((B9 \<Longrightarrow> concept (w9 T)) \<Longrightarrow> P9 (l9 T)), concept (w9 T) handed over | (B9 \<Longrightarrow> concept (w9 T)) \<Longrightarrow> P9 (r9 T) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "selector_conv (concept (w9 T) \<and> P9 (l9 T)) | concept (w9 T) \<and> P9 (l9 T) | goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "a rule on concept: selector_conv (l7 T), concept (u7 T) handed over | l7 T | goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "selector_conv (concept (w7 T)), concept (u7 T) handed over | concept (u7 T) | goals 0; steps 1; closings 0 held, 0 open; searches 0",
    "selector_simplify (concept (w7 T) \<Longrightarrow> P7 (l7 T)) | concept (u7 T) \<Longrightarrow> P7 (l7 T) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "selector_conv (l7 T), concept (w7 T) handed over | r7 T | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "with c7i: selector_conv (l7 T), concept (u7 T) handed over | r7 T | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "with c7i: concept (w7 T) by concept_fact | proved; goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "with c7i: selector_simplify (concept (w7 T) \<Longrightarrow> P7 (l7 T)) | concept (u7 T) \<Longrightarrow> P7 (r7 T) | goals 1; steps 2; closings 0 held, 0 open; searches 1"]
\<close>

end
