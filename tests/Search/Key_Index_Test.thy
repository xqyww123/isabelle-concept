(*The index within a key of the intro table (Key_Entries in concept_reasoner.ML;
  ai-artifacts/CONCEPT_DESIGN_B_REASONING.md 38.2, step 4; the tests of 7.1 and 7.3 of design.md
  in ai-artifacts/concept_A_within_key_index_design_2026-12-12).  The index has exactly the
  propositions of each key, in the part of the theory and in the contextual part, after
  registrations, completions of both kinds of declaration, merges, joins of drafts and a
  deletion.  The candidates of a goal are the entries of its key whose structure terms match that
  of the goal, its schematic variables fixed, and those that the net does not tell apart from
  them: an entry with an abstraction at a position is a candidate of every goal there.  A read hands back the key's own table where every
  entry is a candidate, and contracts a query that is not in beta-eta normal form.  Each check is
  an assertion; what is checked goes to key_index_test.out next to this theory*)
theory Key_Index_Test
  imports Concept.Concept
begin

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a comm_monoid = "'a monoid"
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
concept 'a comm_group = "'a group"

text \<open>kk i stands for an instance of group whose view group.monoid has the source ee i
  (src_i, the source equation).  r_src has the view at the head of its structure term, so its
  completions are on ee i; r_view has it below units, so its completions stay under units.  The
  rules on ee ?n, units ?H, nd ?M and cl ?P have a variable at the position; cl_abs has an
  abstraction there.\<close>

consts Pc :: "'b \<Rightarrow> bool"  \<comment> \<open>a premise of any type: each axiom uses its own instance\<close>

axiomatization kk :: "nat \<Rightarrow> 'a group" and ee :: "nat \<Rightarrow> 'a monoid"
  and units :: "'a monoid \<Rightarrow> 'a group" and cm :: "'a monoid" and ff :: "'a monoid"
  and nd :: "'a monoid \<Rightarrow> 'a monoid" and cl :: "('a \<Rightarrow> bool) \<Rightarrow> 'a monoid"
  where src_1: "group.monoid (kk 1) = ee 1"
    and src_2: "group.monoid (kk 2) = ee 2"
    and src_3: "group.monoid (kk 3) = ee 3"
    and src_4: "group.monoid (kk 4) = ee 4"
    and src_5: "group.monoid (kk 5) = ee 5"
    and r_src: "Pc G \<Longrightarrow> comm_monoid (group.monoid G)"
    and r_view: "Pc G \<Longrightarrow> comm_group (units (group.monoid G))"
    and r_var: "Pc H \<Longrightarrow> comm_group (units H)"
    and r_ee: "Pc n \<Longrightarrow> comm_monoid (ee n)"
    and ee_1: "comm_monoid (ee 1)"
    and ee_2: "comm_monoid (ee 2)"
    and ff_cm: "comm_monoid ff"
    and nd_1: "Pc M \<Longrightarrow> comm_monoid (nd M)"
    and nd_2: "Pc M \<Longrightarrow> Pc cm \<Longrightarrow> comm_monoid (nd M)"
    and cl_abs: "Pc A \<Longrightarrow> comm_monoid (cl (\<lambda>x. x \<in> A))"
    and cl_const: "comm_monoid (cl Pc)"
    and cl_var: "Pc P \<Longrightarrow> comm_monoid (cl P)"

ML \<open>
structure KI =
struct

structure R = Concept_Reasoner;
structure K = R.Key_Entries;
val clean = Protocol_Message.clean_output;

val out = \<^master_dir> + \<^path>\<open>key_index_test.out\<close>;
val _ = File.write out "";
fun note s = File.append out (s ^ "\n");
fun expect name ok text =
  let val line = name ^ (if text = "" then "" else ": " ^ text) in
    note ((if ok then "PASS " else "FAIL ") ^ line);
    if ok then () else error ("key index test, " ^ line)
  end;

(*equations fed as the declaration declares them*)
fun feed declaration ths =
  Context.theory_map
    (R.add_instance_equations
      {declaration = declaration, conditioned = false, rewrites = ths, pos = Position.none});

fun read ctxt = Syntax.read_term (Proof_Context.set_mode Proof_Context.mode_schematic ctxt);
fun read_prop ctxt = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt);

(*a term without its types and with ?v for each schematic variable: entries and texts compare so*)
val bare =
  Term.map_types (K dummyT) #> Term.map_aterms (fn Var _ => Var (("v", 0), dummyT) | a => a);

(*a term as text, each schematic variable as ?v*)
fun show ctxt =
  clean o Syntax.string_of_term ctxt o
    Term.map_aterms (fn Var (_, T) => Var (("v", 0), T) | a => a);

fun structure_of ctxt ({rule, ...}: R.entry) =
  #3 (the (R.dest_fact (Proof_Context.theory_of ctxt) (Thm.concl_of rule)));

(*the structure terms of entries, each once, as texts*)
fun structures ctxt entries =
  map (structure_of ctxt) entries |> distinct (op aconv o apply2 bare) |> map (show ctxt)
  |> sort_strings |> commas;

(*Whether the two are one object, asked anew up to three times: a garbage collection between the
  two may copy an object twice; a value made anew is never the same object*)
fun one_object f = exists (fn _ => pointer_eq (f ())) (1 upto 3);

fun same_entry (e: R.entry, e': R.entry) =
  #concept e = #concept e' andalso Thm.eq_thm_prop (#rule e, #rule e');

fun index thy label = expect ("the index agrees with the table, " ^ label) (R.index_agrees thy) "";
fun context_index ctxt label =
  expect ("the index agrees with the contextual part, " ^ label) (R.context_index_agrees ctxt) "";

(*The candidates of the goal: their structure terms are exactly those of the texts expected;
  they are the entries of entries_for with these structure terms, in its order; both reads give
  the same matched entries in the same order; the index leaves entries out exactly where
  removed*)
fun candidates ctxt name goal_text expected removed =
  let
    val goal = read_prop ctxt goal_text;
    val full = R.entries_for ctxt goal;
    val cand = Seq.list_of (R.candidate_entry_seq ctxt goal);
    val wanted = map (bare o read ctxt) expected;
    fun is_wanted e = member (op aconv) wanted (bare (structure_of ctxt e));
    val matching = R.match_rule ctxt {trace = false} goal;
    val matched = filter (is_some o matching);
    val ok =
      eq_set (op aconv) (map (bare o structure_of ctxt) cand, wanted) andalso
      eq_list same_entry (cand, filter is_wanted full) andalso
      eq_list same_entry (matched cand, matched full) andalso
      removed = (length cand < length full);
  in
    expect name ok
      ("candidates on " ^ structures ctxt cand ^ "; the key on " ^ structures ctxt full)
  end;

(*the same of entries_without_premises at the structure term of the text, against the full read
  of the key*)
fun without_premises ctxt name text expected removed =
  let
    val t = read ctxt text;
    val full = R.entries_without_premises_in_full ctxt t;
    val indexed = R.entries_without_premises ctxt t;
    val wanted = map (bare o read ctxt) expected;
    fun is_wanted e = member (op aconv) wanted (bare (structure_of ctxt e));
    val ok =
      eq_set (op aconv) (map (bare o structure_of ctxt) indexed, wanted) andalso
      eq_list same_entry (indexed, filter is_wanted full) andalso
      removed = (length indexed < length full);
  in
    expect name ok
      ("without premises on " ^ structures ctxt indexed ^ "; the key on " ^
        structures ctxt full)
  end;

(*whether a candidate of the goal has the proposition of the text*)
fun has_candidate ctxt name goal_text prop_text expected =
  let
    val p = bare (read_prop ctxt prop_text);
    val found =
      exists (fn ({rule, ...}: R.entry) => bare (Thm.prop_of rule) aconv p)
        (Seq.list_of (R.candidate_entry_seq ctxt (read_prop ctxt goal_text)));
  in expect name (found = expected) (if found then "a candidate" else "no candidate") end;

(*entries of the propositions, each with its proposition as its value*)
fun make props = fold (fn p => K.update (p, p)) props (K.init (fn _ => EQUAL));

(*whether a table has exactly the propositions*)
fun exactly tab props = eq_set (op aconv) (Termtab.keys tab, props);

end
\<close>

ML \<open>KI.index \<^theory> "before any rule of this theory"\<close>

declare r_src [concept_intro] and r_view [concept_intro] and r_var [concept_intro]
  and r_ee [concept_intro] and ee_1 [concept_intro] and ee_2 [concept_intro]
  and ff_cm [concept_intro] and nd_1 [concept_intro] and nd_2 [concept_intro]
  and cl_abs [concept_intro] and cl_const [concept_intro] and cl_var [concept_intro]

ML \<open>KI.index \<^theory> "after the registrations"\<close>

text \<open>Completions: d1 and d2 declare concepts (stored alone), i3 an instance (taken apart).\<close>

setup \<open>KI.feed (Concept_Reasoner.Concept_Definition "d1") @{thms src_1}\<close>
setup \<open>KI.feed (Concept_Reasoner.Concept_Definition "d2") @{thms src_2}\<close>
ML \<open>KI.index \<^theory> "after the completions at the declarations of concepts"\<close>
setup \<open>KI.feed (Concept_Reasoner.Instance "i3") @{thms src_3}\<close>
ML \<open>KI.index \<^theory> "after the completions at the declaration of an instance"\<close>


section \<open>Key_Entries itself\<close>

ML \<open>
local
  open KI;
  val ctxt = \<^context>;
  val p_view = read_prop ctxt "Pc ?G \<Longrightarrow> comm_group (units (group.monoid ?G))";
  val p_var = read_prop ctxt "Pc ?H \<Longrightarrow> comm_group (units ?H)";
  val p_e1 = read_prop ctxt "comm_group (units (ee 1))";
  val p_e2 = read_prop ctxt "comm_group (units (ee 2))";
  val es = make [p_view, p_var, p_e1, p_e2];
  val t = read ctxt "units (ee 1)";
  val t2 = read ctxt "units (ee 2)";
  val keep = fn _ => fn _ => raise Termtab.SAME;
in

(*a beta redex and an eta expansion are contracted before the net is asked*)
val _ =
  let
    val (u, e1) = Term.dest_comb t;
    val redex = Abs ("x", fastype_of e1, u $ Bound 0) $ e1;
  in
    expect "a query that is a beta redex"
      (not (Envir.beta_eta_contract redex aconv redex) andalso
        exactly (K.candidates (K true) redex es) [p_var, p_e1]) ""
  end;
val _ =
  let
    val p_const = read_prop ctxt "comm_monoid (cl Pc)";
    val p_abs = read_prop ctxt "Pc ?A \<Longrightarrow> comm_monoid (cl (\<lambda>x. x \<in> ?A))";
    val p_cvar = read_prop ctxt "Pc ?P \<Longrightarrow> comm_monoid (cl ?P)";
    val (c, pc) = Term.dest_comb (read ctxt "cl Pc");
    val eta = c $ Abs ("x", domain_type (fastype_of pc), pc $ Bound 0);
  in
    expect "a query with an eta-expanded argument"
      (not (Envir.beta_eta_contract eta aconv eta) andalso
        exactly (K.candidates (K true) eta (make [p_const, p_abs, p_cvar]))
          [p_const, p_abs, p_cvar]) ""
  end;

(*P2 (b) of the ruling: the key's own table where every entry that select accepts is a
  candidate, else a table of the candidates*)
val _ =
  let val es_nd =
    make (map (read_prop ctxt) ["Pc ?M \<Longrightarrow> comm_monoid (nd ?M)", "comm_monoid (nd ?M)"])
  in
    expect "every entry a candidate: the key's own table"
      (one_object (fn () => (K.candidates (K true) (read ctxt "nd cm") es_nd, K.table es_nd))) ""
  end;
val _ =
  let val c = K.candidates (K true) t es in
    expect "some entries no candidates: a table of the candidates"
      (not (pointer_eq (c, K.table es)) andalso exactly c [p_var, p_e1]) ""
  end;
val _ =
  let val es_np = make (map (read_prop ctxt) ["comm_group (units (ee 1))", "group (units (ee 1))"])
  in
    expect "without premises, every entry a candidate: the key's own table"
      (one_object (fn () => (K.candidates Logic.no_prems t es_np, K.table es_np))) ""
  end;
val _ =
  expect "without premises, an entry with a premise left out: a table of the candidates"
    (exactly (K.candidates Logic.no_prems t es) [p_e1]) "";

(*the writers keep the index exact.  Each writes another term, so that a group whose order was
  not made again shows*)
val _ =
  expect "update of a proposition that is there"
    (let val es' = K.update (p_e1, p_e2) es
     in K.index_agrees (op aconv) es' andalso exactly (K.table es') [p_view, p_var, p_e1, p_e2] end) "";
val _ =
  let val es' = K.delete_safe p_e1 es in
    expect "delete_safe"
      (K.index_agrees (op aconv) es' andalso exactly (K.candidates (K true) t es') [p_var] andalso
        one_object (fn () => (K.delete_safe p_e1 es', es'))) ""
  end;
val _ =
  let val es' = K.delete_safe p_e1 es in
    expect "map_entry"
      (K.index_agrees (op aconv) (K.map_entry p_var (fn _ => p_view) es) andalso
        one_object (fn () => (K.map_entry p_e1 I es', es')))
      ""
  end;
val _ =
  let
    val a = make [p_view, p_var, p_e1];
    val b = make [p_e1, p_e2];
    fun joined ab =
      let val j = K.join (fn _ => fn _ => p_view) ab in
        K.index_agrees (op aconv) j andalso exactly (K.table j) [p_view, p_var, p_e1, p_e2] andalso
          exactly (K.candidates (K true) t2 j) [p_var, p_e2]
      end;
  in
    expect "join, the larger side first" (joined (a, b)) "";
    expect "join, the smaller side first" (joined (b, a)) "";
    expect "join of one value with itself" (one_object (fn () => (K.join keep (a, a), a))) "";
    expect "join with an empty side"
      (one_object (fn () => (K.join keep (K.init (fn _ => EQUAL), b), b))) "";
    expect "join where the first side has all"
      (one_object (fn () => (K.join keep (a, make [p_e1]), a))) ""
  end;

(*ordered merges the orders of the groups that it reads: what it gives is the entries that it
  reads, sorted in the order of the key.  The order of the values puts entries of different
  groups between each other and leaves ties, which the propositions break*)
val _ =
  let
    fun ord (p, p') = int_ord (size_of_term p mod 3, size_of_term p' mod 3);
    fun key_ord ((p, _), (p', _)) =
      (case ord (p, p') of EQUAL => Term_Ord.fast_term_ord (p, p') | r => r);
    val p_ee = map (fn i => read_prop ctxt ("comm_group (units (ee " ^ string_of_int i ^ "))"))
      (1 upto 12);
    val p_kk = map (fn i => read_prop ctxt ("comm_group (units (group.monoid (kk " ^
      string_of_int i ^ ")))")) (1 upto 5);
    (*a second entry in the group of units (ee 3), in another class of the order of values*)
    val p_pe3 = read_prop ctxt "Pc ?n \<Longrightarrow> comm_group (units (ee 3))";
    val many =
      fold (fn p => K.update (p, p)) (p_view :: p_var :: p_pe3 :: p_ee @ p_kk) (K.init ord);
    fun props read es = map #1 (Seq.list_of (K.ordered read es));
    fun sorted ps = map #1 (sort key_ord (map (fn p => (p, p)) ps));
    val t3 = read ctxt "units (ee 3)";
  in
    expect "ordered, the whole key of 19 groups"
      (props NONE many = sorted (p_view :: p_var :: p_pe3 :: p_ee @ p_kk)) "";
    expect "ordered, the candidates of units (ee 3): two groups, one of two entries"
      (props (SOME t3) many = sorted [p_var, nth p_ee 2, p_pe3]) "";
    expect "ordered, one group" (props NONE (make [p_e1]) = [p_e1]) "";
    expect "ordered, no group" (null (props NONE (K.init ord))) ""
  end;

end
\<close>


section \<open>The candidates of goals in the theory\<close>

ML \<open>
local
  open KI;
  val ctxt = \<^context>;
in
(*on a source, the view at the head*)
val _ = candidates ctxt "on a source" "comm_monoid (ee 1)" ["ee 1", "ee ?v"] true;
(*another numeral: only the entries with a variable there*)
val _ = candidates ctxt "on another constant at the source's place" "comm_monoid (ee 7)"
  ["ee ?v"] true;
(*on the view, below units: the completions on ee i are left out*)
val _ = candidates ctxt "on the view" "comm_group (units (group.monoid G))"
  ["units (group.monoid ?v)", "units ?v"] true;
val _ = candidates ctxt "on a source below the head" "comm_group (units (ee 2))"
  ["units (ee 2)", "units ?v"] true;
val _ = candidates ctxt "on another constant" "comm_group (units cm)" ["units ?v"] true;
(*the decision "match": a variable of the goal meets only variables of the entries*)
val _ = candidates ctxt "a schematic variable of the goal" "comm_group (units ?X)"
  ["units ?v"] true;
val _ = candidates ctxt "a schematic variable of the goal below the view"
  "comm_group (units (group.monoid ?X))" ["units (group.monoid ?v)", "units ?v"] true;
val _ = candidates ctxt "a schematic variable of the goal at the source's place"
  "comm_group (units (ee ?X))" ["units ?v"] true;
(*an abstraction of an entry is a candidate of every goal at its position; an abstraction of
  the goal meets only it and variables*)
val _ = candidates ctxt "an entry with an abstraction, a goal with the constant"
  "comm_monoid (cl Pc)" ["cl Pc", "cl (\<lambda>x. x \<in> ?v)", "cl ?v"] false;
val _ = candidates ctxt "an entry with an abstraction, a goal with a free variable"
  "comm_monoid (cl Q)" ["cl (\<lambda>x. x \<in> ?v)", "cl ?v"] true;
val _ = candidates ctxt "an entry with an abstraction, a goal with an abstraction"
  "comm_monoid (cl (\<lambda>x. x \<in> B))" ["cl (\<lambda>x. x \<in> ?v)", "cl ?v"] true;
(*every entry of the key a candidate*)
val _ = candidates ctxt "every entry of the key a candidate" "comm_monoid (nd cm)" ["nd ?v"]
  false;

(*entries_without_premises: the entries of ee 2 and those with premises left out; at ff the
  whole key*)
val _ = without_premises ctxt "without premises, on a source" "ee 1" ["ee 1"] true;
val _ = without_premises ctxt "without premises, every entry of the key a candidate" "ff"
  ["ff"] false;

(*before the deletion below*)
val _ = has_candidate ctxt "the completion of r_src on ee 1 is a candidate" "comm_monoid (ee 1)"
  "Pc (kk 1) \<Longrightarrow> comm_monoid (ee 1)" true;
val _ = has_candidate ctxt "ee_1 is a candidate" "comm_monoid (ee 1)" "comm_monoid (ee 1)" true;
end
\<close>


section \<open>The contextual part\<close>

lemma
  fixes G H K :: "'a monoid"
  assumes g [concept_intro]: "comm_group (units G)" and h [concept_intro]: "comm_group (units H)"
    and gc [concept_intro]: "comm_monoid G"
  shows True
proof -
  ML_val \<open>
  local
    open KI;
    val ctxt = \<^context>;
    (*comm_group (units K) as a premise of the simplifier: its entry is there only while that
      premise is in force (as in Discharge_Test)*)
    val p = #1 (Thm.assume_hyps (Thm.cterm_of ctxt (read_prop ctxt "comm_group (units K)")) ctxt);
    val collected =
      R.destruct_assms {safe_intro = false, notation = false, masked_entries = true}
        R.Internal_Call [p] ctxt;
    fun in_force ths =
      Simplifier.add_prems ths (Simplifier.put_simpset (Simplifier.simpset_of ctxt) collected);
  in
  val _ = context_index ctxt "after the assumptions";
  val _ = candidates ctxt "on a variable of the context" "comm_group (units G)"
    ["units G", "units ?v"] true;
  val _ = candidates ctxt "at the key of a variable of the context" "comm_monoid G" ["G"] false;
  val _ = without_premises ctxt "without premises, at the key of a variable of the context" "G"
    ["G"] false;
  val _ = without_premises ctxt "without premises, on a variable of the context" "units G"
    ["units G"] true;
  val _ = context_index collected "after a premise of the simplifier";
  val _ = candidates (in_force [p]) "an entry with a mask that holds" "comm_group (units K)"
    ["units K", "units ?v"] true;
  val _ = candidates (in_force []) "an entry with a mask that does not hold"
    "comm_group (units K)" ["units ?v"] true;
  end
  \<close>
  show ?thesis ..
qed

text \<open>The assumptions of an unnamed block are taken into the contextual part of its level where
  auto_concept_extraction is on (take_indexed); it is on for the block alone.\<close>

declare [[auto_concept_extraction]]

context
  fixes B :: "'a monoid"
  assumes b: "comm_group (units B)"
begin

ML \<open>
  KI.context_index \<^context> "at a level of a block";
  KI.candidates \<^context> "at a level of a block, on its variable" "comm_group (units B)"
    ["units B", "units ?v"] true
\<close>

end

declare [[auto_concept_extraction = false]]


section \<open>Merges\<close>

ML \<open>
local
  open KI;
  val base = \<^theory>;
  fun child name parents f =
    Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));
  val add_4 = feed (R.Concept_Definition "a4") @{thms src_4};
  val add_5 = feed (R.Concept_Definition "b5") @{thms src_5};
  val A = child "Key_Index_Test_A" [base] add_4;
  val B = child "Key_Index_Test_B" [base] add_5;
  val joined = Context.join_thys [add_4 base, add_5 base];
in
val _ = index A "in a parent";
val _ = index (child "Key_Index_Test_AB" [A, B] I) "after the merge of two parents";
val _ = index (child "Key_Index_Test_BA" [B, A] I) "after the merge in the other order";
val _ =
  candidates (Proof_Context.init_global (child "Key_Index_Test_AB2" [A, B] I))
    "after the merge, on a source of the first parent" "comm_monoid (ee 4)" ["ee 4", "ee ?v"]
    true;
val _ =
  candidates (Proof_Context.init_global (child "Key_Index_Test_BA2" [B, A] I))
    "after the merge, on a source of the second parent" "comm_monoid (ee 4)" ["ee 4", "ee ?v"]
    true;
val _ = index joined "after two drafts are joined";
val _ =
  candidates (Proof_Context.init_global joined) "after two drafts are joined, on a source"
    "comm_monoid (ee 5)" ["ee 5", "ee ?v"] true;
end
\<close>


section \<open>Deletion\<close>

declare r_src [concept_intro del]

ML \<open>
  KI.index \<^theory> "after a deletion";
  KI.has_candidate \<^context> "the completion of r_src on ee 1 has left with r_src"
    "comm_monoid (ee 1)" "Pc (kk 1) \<Longrightarrow> comm_monoid (ee 1)" false;
  KI.has_candidate \<^context> "ee_1, of another source, stays" "comm_monoid (ee 1)"
    "comm_monoid (ee 1)" true;
  KI.candidates \<^context> "after a deletion, on a source" "comm_monoid (ee 1)" ["ee 1", "ee ?v"]
    true
\<close>

end
