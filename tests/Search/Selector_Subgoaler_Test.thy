theory Selector_Subgoaler_Test
  imports Search_Toys_Test
begin

text \<open>The subgoaler of the selector Simpset (selector_simpset_init in concept_type.ML): a
  condition concept t without schematic variables, and in a run that is asked so every concept
  fact without schematic variables (the last section), is closed by a premise of the simplifier
  that states it, else handed to the solvers as written, where concept_condition searches it;
  every other condition is simplified first, by asm_simp_tac.  Each line is what a call gives and
  its counters, as Toy.counted gives them, or the line of Toy.run for a goal by a method.  The calls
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

section \<open>Every concept fact, in a run that is asked so\<close>

text \<open>In a run that is asked so (Concept_Type.request_all_concept_facts: the pass that makes a
  copy asks), a condition that is a fact of a concept predicate without schematic variables is
  treated as concept t is: a premise that states it closes it, else it is handed to the solvers
  as written; in a run that is not asked it is simplified first, as before.  rng and fld are
  concepts on the toy concept tc.  eq_f, eq_r: equations whose condition is a fact of a concept
  predicate; eq_a: such an equation on a structure; eq_b: an equation whose condition
  concept (wa S) the search can prove only from concept (wb S), by the form that eq_a would give
  it; eq_c, eq_d: the same with an equation without condition; eq_p, eq_q: a condition that is no
  concept fact, which a conditional rewrite whose condition is fld S makes True\<close>

concept 'a rng = mm: "'a tc" + zero :: 'a
  + assumes zero_in: "zero \<in> tc.tcar mm"
concept 'a fld = "'a rng"
  + assumes two: "zero \<noteq> tc.tone mm"

axiomatization
  op1 op2 op3 :: "'a tc \<Rightarrow> 'a \<Rightarrow> 'a" and finv rinv :: "'a rng \<Rightarrow> 'a \<Rightarrow> 'a"
  and tagp :: "'a \<Rightarrow> bool" and wa wb la lb wc lc ld :: "'a rng \<Rightarrow> 'a tc"
  and tagq :: "'a tc \<Rightarrow> bool" and Bq :: bool and Pq :: "'a rng \<Rightarrow> bool"
  where eq_f: "fld S \<Longrightarrow> op1 (rng.mm S) x = finv S x"
    and eq_r: "rng S \<Longrightarrow> op2 (rng.mm S) x = rinv S x"
    and eq_a: "fld S \<Longrightarrow> wa S = wb S"
    and eq_b: "concept (wa S) \<Longrightarrow> la S = lb S"
    and eq_c: "wc S = wb S"
    and eq_d: "concept (wc S) \<Longrightarrow> lc S = ld S"
    and eq_p: "Pq S \<Longrightarrow> op3 (rng.mm S) x = finv S x"
    and eq_q: "fld S \<Longrightarrow> Pq S"

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset
  (fold Simplifier.add_simp @{thms eq_f eq_r eq_a eq_b eq_c eq_d eq_p eq_q}))\<close>

ML \<open>
structure SSF =
struct

(*the context of SST at the simp depth limit 40 with the cache of searches; S :: 'a rng and
  x :: 'a fixed beside T, these facts assumed and handed to the package*)
fun context thy facts =
  SST.context thy true 40
  |> Proof_Context.add_fixes
    [(Binding.name "S", SOME \<^typ>\<open>'a rng\<close>, NoSyn),
     (Binding.name "x", SOME \<^typ>\<open>'a\<close>, NoSyn)]
  |> #2 |> SST.handed facts;

val asked = Concept_Type.request_all_concept_facts;

(*a line: f, then g in one table of the cache of searches, each with its counters*)
fun in_table name f g ctxt =
  let
    fun one f c =
      let val (r, counts, _) = Toy.counted (fn c' => Toy.shown c' (f c')) c
      in SST.result r ^ " | " ^ counts end;
    val line =
      #1 (Concept.with_concept_cache (fn c => fn () => (one f c ^ " ;; " ^ one g c, c)) ctxt ());
  in SST.out (name ^ " | " ^ line) end;

(*a line for each of the run asked so and the run not asked*)
fun both name f ctxt =
  (SST.check (name ^ ", asked") f (asked ctxt); SST.check (name ^ ", not asked") f ctxt);

end
\<close>

text \<open>The order: a premise of the simplifier that states the condition closes it without a
  search; else the search does, from the intro table; in a run that is not asked the condition is
  simplified and closed by a premise, and no search starts.  A premise that would leave a
  subgoal does not close the condition\<close>

ML \<open>
  val c0 = SSF.context \<^theory> [];
  val cr = SSF.context \<^theory> ["rng S"];
  val cf = SSF.context \<^theory> ["fld S"];
  val _ = SST.search_counter
    "asked: selector_simplify (rng S \<Longrightarrow> tagp (op2 (rng.mm S) x)) under a counter of searches"
    (SST.simplified "rng S \<Longrightarrow> tagp (op2 (rng.mm S) x)") (SSF.asked c0);
  val _ = SST.search_counter "the same, not asked"
    (SST.simplified "rng S \<Longrightarrow> tagp (op2 (rng.mm S) x)") c0;
  val _ = SSF.both "selector_simplify (tagp (op2 (rng.mm S) x)), rng S handed over"
    (SST.simplified "tagp (op2 (rng.mm S) x)") cr;
  val _ = SST.search_counter "the same, asked, under a counter of searches"
    (SST.simplified "tagp (op2 (rng.mm S) x)") (SSF.asked cr);
  val _ = SST.check "asked, fld S handed over: the condition rng S of eq_r"
    (SST.simplified "tagp (op2 (rng.mm S) x)") (SSF.asked cf);
  val _ = SST.check "asked, fld S handed over: eq_f"
    (SST.simplified "tagp (op1 (rng.mm S) x)") (SSF.asked cf);
  val _ = SST.check "asked, rng S handed over: eq_f, whose condition the place does not give"
    (SST.simplified "tagp (op1 (rng.mm S) x)") (SSF.asked cr);
  val _ = SST.check
    "asked, a premise that would leave a subgoal: (Bq \<Longrightarrow> fld S) \<Longrightarrow> tagp (op1 (rng.mm S) x), fld S handed over"
    (SST.simplified "(Bq \<Longrightarrow> fld S) \<Longrightarrow> tagp (op1 (rng.mm S) x)") (SSF.asked cf);
  val _ = SST.check "asked, nothing handed over: eq_f"
    (SST.simplified "tagp (op1 (rng.mm S) x)") (SSF.asked c0);
\<close>

text \<open>Another entry is asked only where its caller asks: selector_conv leaves the term, with
  fld S handed over; asked, it rewrites it (no caller of the package asks it).  A condition that
  is no concept fact is simplified in a run asked so, and a condition of that simplification that
  is a fact of a concept predicate is searched: the subgoaling inside a run belongs to the run\<close>

ML \<open>
  val cf = SSF.context \<^theory> ["fld S"];
  val _ = SSF.both "selector_conv (op1 (rng.mm S) x), fld S handed over"
    (SST.conv "op1 (rng.mm S) x") cf;
  val _ = SSF.both "a condition of a condition: selector_simplify (tagp (op3 (rng.mm S) x)), fld S handed over"
    (SST.simplified "tagp (op3 (rng.mm S) x)") cf;
\<close>

text \<open>No entry started inside a run is asked so.  With fld S and concept (wb S) handed over, the
  condition concept (wa S) of eq_b goes to the search as written; its form would be
  concept (wb S) if eq_a were used there, whose condition fld S only a run that is asked so
  proves.  So la S stays, asked or not; wa S itself is rewritten in the run that is asked so;
  eq_c, which has no condition, is used inside the search\<close>

ML \<open>
  val cw = SSF.context \<^theory> ["fld S", "concept (wb S)"];
  val _ = SSF.both "selector_simplify (tagq (la S)), fld S and concept (wb S) handed over"
    (SST.simplified "tagq (la S)") cw;
  val _ = SST.check "the same on tagq (wa S), asked" (SST.simplified "tagq (wa S)") (SSF.asked cw);
  val _ = SSF.both "the same on tagq (lc S)" (SST.simplified "tagq (lc S)") cw;
  val _ = SST.check "selector_simplify (tagq (la S)), fld S and concept (wa S) handed over, asked"
    (SST.simplified "tagq (la S)") (SSF.asked (SSF.context \<^theory> ["fld S", "concept (wa S)"]));
\<close>

text \<open>One table of the cache: the search for concept (wa S) made in a run that is asked so and
  in one that is not, in both orders; the second is given by the cache and gives what it gives
  alone\<close>

ML \<open>
  val cw = SSF.context \<^theory> ["fld S", "concept (wb S)"];
  val cw' = SSF.context \<^theory> ["fld S", "concept (wa S)"];
  val asked_run = SST.simplified "tagq (la S)" o SSF.asked;
  val plain_run = SST.simplified "tagq (la S)";
  val conv_run = SST.conv "tagq (la S)";
  val _ = SSF.in_table "one table, concept (wb S) handed over: asked, then not asked"
    asked_run plain_run cw;
  val _ = SSF.in_table "not asked, then asked" plain_run asked_run cw;
  val _ = SSF.in_table "asked, then selector_conv" asked_run conv_run cw;
  val _ = SSF.in_table "selector_conv, then asked" conv_run asked_run cw;
  val _ = SSF.in_table "one table, concept (wa S) handed over: asked, then not asked"
    asked_run plain_run cw';
  val _ = SSF.in_table "not asked, then asked" plain_run asked_run cw';
\<close>

text \<open>What the change costs: in a run asked so, such a condition is no longer simplified before
  it is closed.  (b) The condition and the premise differ in writing and an equation on the
  structure makes them one: the search makes the form.  (c) An equation on the predicate makes
  them one; (c') the same, the premise written as the condition is, which that equation rewrites
  before it is assumed; (d) the condition is True by an equation; (f) the condition is a fact
  declared concept_import_simp.  In c, c', d and f the term stays in a run asked so, as for
  concept t (c7 above)\<close>

axiomatization
  va vb vc vd ve vf :: "'a rng \<Rightarrow> 'a rng" and lg lh li lj lk ll lm ln :: "'a rng \<Rightarrow> 'a tc"
  where s_b: "va S = vb S" and e_b: "fld (va S) \<Longrightarrow> lg S = lh S"
    and s_c: "fld (vc S) = fld (vd S)" and e_c: "fld (vc S) \<Longrightarrow> li S = lj S"
    and s_d: "fld (ve S) = True" and e_d: "fld (ve S) \<Longrightarrow> lk S = ll S"
    and f_f: "fld (vf S)" and e_f: "fld (vf S) \<Longrightarrow> lm S = ln S"

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset
  (fold Simplifier.add_simp @{thms s_b e_b s_c e_c s_d e_d e_f}))\<close>
declare f_f [concept_import_simp]

ML \<open>
  val c0 = SSF.context \<^theory> [];
  val _ = SSF.both "b, an equation on the structure: selector_simplify (fld (vb S) \<Longrightarrow> tagq (lg S))"
    (SST.simplified "fld (vb S) \<Longrightarrow> tagq (lg S)") c0;
  val _ = SSF.both "c, an equation on the predicate: selector_simplify (fld (vd S) \<Longrightarrow> tagq (li S))"
    (SST.simplified "fld (vd S) \<Longrightarrow> tagq (li S)") c0;
  val _ = SSF.both "c', the premise as the condition is written: selector_simplify (fld (vc S) \<Longrightarrow> tagq (li S))"
    (SST.simplified "fld (vc S) \<Longrightarrow> tagq (li S)") c0;
  val _ = SSF.both "d, the condition True by an equation: selector_simplify (tagq (lk S))"
    (SST.simplified "tagq (lk S)") c0;
  val _ = SSF.both "f, the condition a fact declared concept_import_simp: selector_simplify (tagq (lm S))"
    (SST.simplified "tagq (lm S)") c0;
\<close>

text \<open>The remedy, as c7i above: the implication and the facts declared concept_intro, the
  equations kept.  Asked and not asked then give what the run not asked gave before\<close>

lemma r_c [concept_intro]: "fld (vd S) \<Longrightarrow> fld (vc S)"
  by (simp add: s_c)
lemma r_d [concept_intro]: "fld (ve S)"
  by (simp add: s_d)
declare f_f [concept_intro]

ML \<open>
  val c0 = SSF.context \<^theory> [];
  val _ = SSF.both "with r_c: c" (SST.simplified "fld (vd S) \<Longrightarrow> tagq (li S)") c0;
  val _ = SSF.both "with r_c: c'" (SST.simplified "fld (vc S) \<Longrightarrow> tagq (li S)") c0;
  val _ = SSF.both "with r_d: d" (SST.simplified "tagq (lk S)") c0;
  val _ = SSF.both "with f_f concept_intro: f" (SST.simplified "tagq (lm S)") c0;
\<close>

section \<open>A closing whose contextual simpset rewrites in a cycle\<close>

text \<open>cy_ts and cy_st, simp rules of the context, rewrite in a cycle at one position, whose
  least term is cy_spin x; cy_p closes cy_P there.  The condition cy_P (cy_turn x) of cy_i is
  closed in the contextual simpset with the simplifier's loop detection at "skip", whatever the
  caller's option simp_loop_detection says (Concept_Type.put_closing_simpset): concept (cy_c T)
  is proved alike by simp, auto and concept_fact at "none", "skip" and "error", and none of them
  raises LOOP.  A call in a visible context tells at least one warning of the loop detection, a
  call in a context that is not visible none\<close>

axiomatization cy_c cy_l cy_r cy_turn cy_spin :: "'a tc \<Rightarrow> 'a tc" and cy_P :: "'a tc \<Rightarrow> bool"
  where cy_i: "cy_P (cy_turn x) \<Longrightarrow> concept (cy_c x)"
    and cy_e: "concept (cy_c x) \<Longrightarrow> cy_l x = cy_r x"
    and cy_ts: "cy_turn x = cy_spin x" and cy_st: "cy_spin x = cy_turn x"
    and cy_p: "cy_P (cy_spin x)"
declare cy_i [concept_intro]
setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simp @{thm cy_e}))\<close>

ML \<open>
  (*the context of SST with the cache of searches and the simp rules cy_ts, cy_st and cy_p, the
    caller's option simp_loop_detection at option*)
  fun at_option option =
    SST.context \<^theory> true 40 |> Simplifier.add_simps @{thms cy_ts cy_st cy_p}
    |> Config.put Raw_Simplifier.simp_loop_detection option;
  fun tactic "auto" ctxt = CHANGED_PROP (auto_tac ctxt)
    | tactic m ctxt = Toy.method m ctxt;
  (*the goal s with what the method m leaves of it as premises; the call within 100000
    simplifier steps, which a closing that rewrites in a cycle without end reaches*)
  fun by_method m s ctxt =
    (case
      Simp_Steps.limited 100000 (fn c => SINGLE (tactic m c) (Goal.init (SST.read_prop c s))) ctxt
     of
      SOME (SOME st) => Thm.prop_of (Goal.conclude st)
    | SOME NONE => error "the method failed"
    | NONE => error "the simplifier steps reached the bound");
  (*a line as SST.check writes it, and whether the call told a warning of the loop detection: at
    least one or none, since how many closings a call runs is not pinned*)
  fun check_warned name f ctxt =
    let
      val (r, counts, told) = Toy.counted (fn c => Toy.shown c (f c)) ctxt;
      val warned = exists (String.isPrefix "warning: The simplifier leaves ") told;
    in
      SST.out (name ^ " | " ^ SST.result r ^ " | " ^ counts ^ " | " ^
        (if warned then "a warning of the loop detection" else "no warning of the loop detection"))
    end;
  val _ = ["simp", "auto", "concept_fact"] |> List.app (fn m =>
    ["none", "skip", "error"] |> List.app (fn option => [true, false] |> List.app (fn visible =>
      check_warned
        ("a cycle in the contextual simpset: concept (cy_c T) by " ^ m ^ ", the caller's option " ^
          option ^ (if visible then ", visible" else ", not visible"))
        (by_method m "concept (cy_c T)")
        (Context_Position.set_visible visible (at_option option)))));
\<close>

text \<open>A condition is closed alike inside a run of the selector Simpset and outside any run:
  cy_P (cy_turn T) in the search for concept (cy_c T) that concept_condition starts in the run of
  selector_conv (cy_l T), the subgoaler handing it the condition of cy_e, and in the search of
  concept_fact outside any run, at the caller's option "none" and "error", in either order in one
  table of the cache.  The two searches have different keys, so neither is given the other's
  record\<close>

ML \<open>
  val in_run = SST.conv "cy_l T";
  val outside = by_method "concept_fact" "concept (cy_c T)";
  val _ = ["none", "error"] |> List.app (fn option =>
    let val name = "one table, the caller's option " ^ option ^ ": " in
      SSF.in_table (name ^ "selector_conv (cy_l T), then concept (cy_c T) by concept_fact")
        in_run outside (at_option option);
      SSF.in_table (name ^ "concept (cy_c T) by concept_fact, then selector_conv (cy_l T)")
        outside in_run (at_option option)
    end);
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
    "with c7i: selector_simplify (concept (w7 T) \<Longrightarrow> P7 (l7 T)) | concept (u7 T) \<Longrightarrow> P7 (r7 T) | goals 1; steps 2; closings 0 held, 0 open; searches 1",
    "asked: selector_simplify (rng S \<Longrightarrow> tagp (op2 (rng.mm S) x)) under a counter of searches | rng S \<Longrightarrow> tagp (rinv S x) | counter 0",
    "the same, not asked | rng S \<Longrightarrow> tagp (rinv S x) | counter 0",
    "selector_simplify (tagp (op2 (rng.mm S) x)), rng S handed over, asked | tagp (rinv S x) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "selector_simplify (tagp (op2 (rng.mm S) x)), rng S handed over, not asked | tagp (op2 (rng.mm S) x) | goals 0; steps 0; closings 0 held, 0 open; searches 0",
    "the same, asked, under a counter of searches | EXCEPTION exception Search_Needed raised | counter 1",
    "asked, fld S handed over: the condition rng S of eq_r | tagp (rinv S x) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "asked, fld S handed over: eq_f | tagp (finv S x) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "asked, rng S handed over: eq_f, whose condition the place does not give | tagp (op1 (rng.mm S) x) | goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "asked, a premise that would leave a subgoal: (Bq \<Longrightarrow> fld S) \<Longrightarrow> tagp (op1 (rng.mm S) x), fld S handed over | (Bq \<Longrightarrow> fld S) \<Longrightarrow> tagp (finv S x) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "asked, nothing handed over: eq_f | tagp (op1 (rng.mm S) x) | goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "selector_conv (op1 (rng.mm S) x), fld S handed over, asked | finv S x | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "selector_conv (op1 (rng.mm S) x), fld S handed over, not asked | op1 (rng.mm S) x | goals 0; steps 0; closings 0 held, 0 open; searches 0",
    "a condition of a condition: selector_simplify (tagp (op3 (rng.mm S) x)), fld S handed over, asked | tagp (finv S x) | goals 1; steps 2; closings 0 held, 0 open; searches 1",
    "a condition of a condition: selector_simplify (tagp (op3 (rng.mm S) x)), fld S handed over, not asked | tagp (op3 (rng.mm S) x) | goals 0; steps 0; closings 0 held, 0 open; searches 0",
    "selector_simplify (tagq (la S)), fld S and concept (wb S) handed over, asked | tagq (la S) | goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "selector_simplify (tagq (la S)), fld S and concept (wb S) handed over, not asked | tagq (la S) | goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "the same on tagq (wa S), asked | tagq (wb S) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "the same on tagq (lc S), asked | tagq (ld S) | goals 2; steps 2; closings 0 held, 0 open; searches 1",
    "the same on tagq (lc S), not asked | tagq (ld S) | goals 2; steps 2; closings 0 held, 0 open; searches 1",
    "selector_simplify (tagq (la S)), fld S and concept (wa S) handed over, asked | tagq (lb S) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "one table, concept (wb S) handed over: asked, then not asked | tagq (la S) | goals 1; steps 0; closings 0 held, 0 open; searches 1 ;; tagq (la S) | goals 0; steps 0; closings 0 held, 0 open; searches 0",
    "not asked, then asked | tagq (la S) | goals 1; steps 0; closings 0 held, 0 open; searches 1 ;; tagq (la S) | goals 0; steps 0; closings 0 held, 0 open; searches 0",
    "asked, then selector_conv | tagq (la S) | goals 1; steps 0; closings 0 held, 0 open; searches 1 ;; tagq (la S) | goals 0; steps 0; closings 0 held, 0 open; searches 0",
    "selector_conv, then asked | tagq (la S) | goals 1; steps 0; closings 0 held, 0 open; searches 1 ;; tagq (la S) | goals 0; steps 0; closings 0 held, 0 open; searches 0",
    "one table, concept (wa S) handed over: asked, then not asked | tagq (lb S) | goals 1; steps 1; closings 0 held, 0 open; searches 1 ;; tagq (lb S) | goals 0; steps 1; closings 0 held, 0 open; searches 0",
    "not asked, then asked | tagq (lb S) | goals 1; steps 1; closings 0 held, 0 open; searches 1 ;; tagq (lb S) | goals 0; steps 1; closings 0 held, 0 open; searches 0",
    "b, an equation on the structure: selector_simplify (fld (vb S) \<Longrightarrow> tagq (lg S)), asked | fld (vb S) \<Longrightarrow> tagq (lh S) | goals 2; steps 2; closings 0 held, 0 open; searches 1",
    "b, an equation on the structure: selector_simplify (fld (vb S) \<Longrightarrow> tagq (lg S)), not asked | fld (vb S) \<Longrightarrow> tagq (lh S) | goals 0; steps 2; closings 0 held, 0 open; searches 0",
    "c, an equation on the predicate: selector_simplify (fld (vd S) \<Longrightarrow> tagq (li S)), asked | fld (vd S) \<Longrightarrow> tagq (li S) | goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "c, an equation on the predicate: selector_simplify (fld (vd S) \<Longrightarrow> tagq (li S)), not asked | fld (vd S) \<Longrightarrow> tagq (lj S) | goals 0; steps 2; closings 0 held, 0 open; searches 0",
    "c', the premise as the condition is written: selector_simplify (fld (vc S) \<Longrightarrow> tagq (li S)), asked | fld (vd S) \<Longrightarrow> tagq (li S) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "c', the premise as the condition is written: selector_simplify (fld (vc S) \<Longrightarrow> tagq (li S)), not asked | fld (vd S) \<Longrightarrow> tagq (lj S) | goals 0; steps 3; closings 0 held, 0 open; searches 0",
    "d, the condition True by an equation: selector_simplify (tagq (lk S)), asked | tagq (lk S) | goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "d, the condition True by an equation: selector_simplify (tagq (lk S)), not asked | tagq (ll S) | goals 0; steps 2; closings 0 held, 0 open; searches 0",
    "f, the condition a fact declared concept_import_simp: selector_simplify (tagq (lm S)), asked | tagq (lm S) | goals 1; steps 0; closings 0 held, 0 open; searches 1",
    "f, the condition a fact declared concept_import_simp: selector_simplify (tagq (lm S)), not asked | tagq (ln S) | goals 0; steps 2; closings 0 held, 0 open; searches 0",
    "with r_c: c, asked | fld (vd S) \<Longrightarrow> tagq (lj S) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "with r_c: c, not asked | fld (vd S) \<Longrightarrow> tagq (lj S) | goals 0; steps 2; closings 0 held, 0 open; searches 0",
    "with r_c: c', asked | fld (vd S) \<Longrightarrow> tagq (lj S) | goals 1; steps 2; closings 0 held, 0 open; searches 1",
    "with r_c: c', not asked | fld (vd S) \<Longrightarrow> tagq (lj S) | goals 0; steps 3; closings 0 held, 0 open; searches 0",
    "with r_d: d, asked | tagq (ll S) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "with r_d: d, not asked | tagq (ll S) | goals 0; steps 2; closings 0 held, 0 open; searches 0",
    "with f_f concept_intro: f, asked | tagq (ln S) | goals 1; steps 1; closings 0 held, 0 open; searches 1",
    "with f_f concept_intro: f, not asked | tagq (ln S) | goals 0; steps 2; closings 0 held, 0 open; searches 0",
    "a cycle in the contextual simpset: concept (cy_c T) by simp, the caller's option none, visible | concept (cy_c T) | goals 1; steps 4; closings 1 held, 0 open; searches 1 | a warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by simp, the caller's option none, not visible | concept (cy_c T) | goals 1; steps 4; closings 1 held, 0 open; searches 1 | no warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by simp, the caller's option skip, visible | concept (cy_c T) | goals 1; steps 4; closings 1 held, 0 open; searches 1 | a warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by simp, the caller's option skip, not visible | concept (cy_c T) | goals 1; steps 4; closings 1 held, 0 open; searches 1 | no warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by simp, the caller's option error, visible | concept (cy_c T) | goals 1; steps 4; closings 1 held, 0 open; searches 1 | a warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by simp, the caller's option error, not visible | concept (cy_c T) | goals 1; steps 4; closings 1 held, 0 open; searches 1 | no warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by auto, the caller's option none, visible | concept (cy_c T) | goals 1; steps 4; closings 1 held, 0 open; searches 1 | a warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by auto, the caller's option none, not visible | concept (cy_c T) | goals 1; steps 4; closings 1 held, 0 open; searches 1 | no warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by auto, the caller's option skip, visible | concept (cy_c T) | goals 1; steps 4; closings 1 held, 0 open; searches 1 | a warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by auto, the caller's option skip, not visible | concept (cy_c T) | goals 1; steps 4; closings 1 held, 0 open; searches 1 | no warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by auto, the caller's option error, visible | concept (cy_c T) | goals 1; steps 4; closings 1 held, 0 open; searches 1 | a warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by auto, the caller's option error, not visible | concept (cy_c T) | goals 1; steps 4; closings 1 held, 0 open; searches 1 | no warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by concept_fact, the caller's option none, visible | concept (cy_c T) | goals 1; steps 0; closings 1 held, 0 open; searches 1 | a warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by concept_fact, the caller's option none, not visible | concept (cy_c T) | goals 1; steps 0; closings 1 held, 0 open; searches 1 | no warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by concept_fact, the caller's option skip, visible | concept (cy_c T) | goals 1; steps 0; closings 1 held, 0 open; searches 1 | a warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by concept_fact, the caller's option skip, not visible | concept (cy_c T) | goals 1; steps 0; closings 1 held, 0 open; searches 1 | no warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by concept_fact, the caller's option error, visible | concept (cy_c T) | goals 1; steps 0; closings 1 held, 0 open; searches 1 | a warning of the loop detection",
    "a cycle in the contextual simpset: concept (cy_c T) by concept_fact, the caller's option error, not visible | concept (cy_c T) | goals 1; steps 0; closings 1 held, 0 open; searches 1 | no warning of the loop detection",
    "one table, the caller's option none: selector_conv (cy_l T), then concept (cy_c T) by concept_fact | cy_r T | goals 1; steps 1; closings 1 held, 0 open; searches 1 ;; concept (cy_c T) | goals 1; steps 0; closings 1 held, 0 open; searches 1",
    "one table, the caller's option none: concept (cy_c T) by concept_fact, then selector_conv (cy_l T) | concept (cy_c T) | goals 1; steps 0; closings 1 held, 0 open; searches 1 ;; cy_r T | goals 1; steps 1; closings 1 held, 0 open; searches 1",
    "one table, the caller's option error: selector_conv (cy_l T), then concept (cy_c T) by concept_fact | cy_r T | goals 1; steps 1; closings 1 held, 0 open; searches 1 ;; concept (cy_c T) | goals 1; steps 0; closings 1 held, 0 open; searches 1",
    "one table, the caller's option error: concept (cy_c T) by concept_fact, then selector_conv (cy_l T) | concept (cy_c T) | goals 1; steps 0; closings 1 held, 0 open; searches 1 ;; cy_r T | goals 1; steps 1; closings 1 held, 0 open; searches 1"]
\<close>

end
