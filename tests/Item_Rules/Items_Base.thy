(*The concepts and helpers of the tests of item rules (CONCEPT_ITEM_RULES_PLAN.md 13): concepts
  whose items have item rules or are marked by them, an instance on a skeleton that is not a
  variable, and the reads of the intro table, of context_facts and of concept_fact that the
  checks make*)
theory Items_Base
  imports Concept.Concept
begin

ML_file "../thread_messages.ML"

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a comm_monoid = "'a monoid"
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
concept 'a comm_group = "'a group" + assumes cm: "comm_monoid (group.monoid \<S>)"
concept 'a ring = "'a monoid" + add: "'a comm_group" where carrier = carrier
concept 'a cring = "'a ring" + assumes cm: "comm_monoid (ring.monoid \<S>)"
concept 'a field = "'a cring" + assumes nontrivial: "carrier \<noteq> {}"

text \<open>Items on a view, on a family of fields, on a function of a view; a refinement; a
  descendant; a nested view.\<close>

axiomatization f3 :: "nat \<Rightarrow> 'a group \<Rightarrow> 'a group" and n0 :: nat and n2 :: nat
  and tp :: "'a \<Rightarrow> bool"

concept 'a twin = a :: "'a group" + b :: "'a group" + assumes ta: "comm_group a" and tb: "comm_group b"
concept 'a dec = d0 :: "'a ring" + d1 :: "'a ring" + assumes e0: "field d0" and e1: "field d1"
concept 'a graded = comp :: "nat \<Rightarrow> 'a group" + assumes gc: "comm_group (comp i)"
concept 'a tf = "'a twin" + assumes tfa: "group (f3 n0 (twin.a \<S>))"
concept 'a twinr = "'a twin" + assumes tr: "True"
concept 'a quad = p: "'a dec" + q: "'a dec"
concept 'a zfn = z :: "'a group" + assumes zc: "comm_group z" and zi: "cring (undefined :: int ring)"

ML \<open>
structure IT =
struct

structure R = Concept_Reasoner;
val clean = Protocol_Message.clean_output;

(*the output file of a test, beside its theory; a check writes PASS or FAIL with its name, and
  finish fails where one failed*)
fun checker thy name =
  let
    val path = Path.append (Resources.master_directory thy) (Path.basic name);
    val _ = File.write path "";
    val failed = Unsynchronized.ref ([]: string list);
    fun note line = File.append path (line ^ "\n");
    fun check what ok =
      (note ((if ok then "PASS " else "FAIL ") ^ what);
       if ok then () else Unsynchronized.change failed (cons what));
    fun finish () =
      if null (! failed) then ()
      else error (string_of_int (length (! failed)) ^ " checks failed: " ^ commas (rev (! failed)));
  in {note = note, check = check, finish = finish} end;

(*with Isabelle's own uncheck phase alone, so that the test sees the term, not a notation of it*)
fun show ctxt t = clean (Pretty.string_of
  (Syntax.unparse_term ctxt (singleton (Proof_Context.standard_term_uncheck ctxt) t)));
fun full thy s =
  #1 (dest_Const (Proof_Context.read_const {proper = true, strict = true}
    (Proof_Context.init_global thy) s));

(*the items of the list of a concept, each as its proposition with its printed mark*)
fun items thy c =
  R.activation_list thy (full thy c)
  |> map (fn {rule, mark} =>
      (show (Proof_Context.init_global thy) (Thm.prop_of rule),
       Option.map (space_implode ".") mark));

fun prop ctxt s = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s;

(*the states in which concept_fact closes a goal in ctxt; instantiate: its schematic variables
  may be instantiated*)
fun states instantiate ctxt s =
  let val goal = Thm.cterm_of ctxt (prop ctxt s) in
    Concept_Fact.concept_fact_tac
      {instantiate = instantiate, conditions = false, max_distance = NONE, warn_goal_limit = false}
      ctxt 1 (Goal.init goal)
    |> Seq.list_of
  end;

fun proves ctxt s = not (null (states false ctxt s));

(*the goal with schematic variables closed by instantiating them: each result, its proposition*)
fun instances ctxt s =
  states true ctxt s |> map (show ctxt o Thm.prop_of o Goal.conclude);

(*the entries of the table for a goal*)
fun entries_for ctxt goal =
  R.entries_for ctxt (R.form_prop (the (R.form_of_goal ctxt (prop ctxt goal))));
(*their rules; a stored fact is its own rule*)
fun rules_for ctxt goal = map (R.canonical o Thm.prop_of o #rule) (entries_for ctxt goal);
(*an entry of the theory has schematic type variables, one of a proof fixed ones: the
  proposition matches either way*)
fun has_rule ctxt goal expected =
  let val e = prop ctxt expected in
    exists (fn r => r aconv R.canonical e orelse
      r aconv R.canonical (Logic.varify_types_global e)) (rules_for ctxt goal)
  end;
fun has ctxt s = has_rule ctxt s s;
(*an item that is passed over, or formed and reached: not stored, and proved*)
fun reached check ctxt name s =
  (check (name ^ ": not stored") (not (has ctxt s));
   check (name ^ ": proved") (proves ctxt s));

(*the context with the facts assumed and taken apart together*)
fun assumed facts ctxt =
  let
    val (ths, ctxt') =
      Assumption.add_assumes (map (Thm.cterm_of ctxt o prop ctxt) facts) ctxt;
  in
    R.destruct_assms {safe_intro = true, notation = false, masked_entries = false}
      R.In_Context ths ctxt'
  end;
(*the context with s assumed and taken apart under the limit n*)
fun assumed_at_limit n ctxt s = assumed [s] (Config.put R.extraction_limit n ctxt);
(*the least limit up to 20 at which the table has goal after s is taken apart*)
fun least_limit ctxt goal s =
  find_first (fn n => has (assumed_at_limit n ctxt s) goal) (0 upto 20);
fun limit_text NONE = "none"
  | limit_text (SOME n) = string_of_int n;

(*context_facts for the concept C (a name), those without premises, as (proposition, theorem)
  pairs*)
fun facts stated ctxt C =
  R.context_facts {stated = stated, premises = false} ctxt (full (Proof_Context.theory_of ctxt) C);
val given = facts false;
fun show_list ctxt (l: (term * (unit -> thm)) list) = commas (map (show ctxt o fst) l);
(*the proposition, its schematic variables and its types not counted*)
fun shape t = Term.map_types (K dummyT) (R.canonical t);
fun times ctxt l s =
  let val p = shape (prop ctxt s) in length (filter (fn (q, _) => shape q aconv p) l) end;
(*the place of s in l, from 0; ~1 where it is not there*)
fun place ctxt l s =
  let val p = shape (prop ctxt s) in
    the_default ~1
      (Option.map fst (get_index (fn (q, _) => if shape q aconv p then SOME () else NONE) l))
  end;
(*the proposition offered is that of its theorem, forced*)
fun honest l =
  forall (fn (prop, th) => R.canonical (Thm.prop_of (th ())) aconv R.canonical prop) l;

(*the warnings that f prints on x in this thread (the lines of the trace are warnings too)*)
fun warned f x = Thread_Messages.warnings (fn () => f x);
(*a theory with parents, made here and ended*)
fun child name parents f = Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));

(*an equation as its own declaration, as an instance declares it*)
fun equation conditioned th thy =
  Context.theory_map
    (R.add_instance_equations
      {declaration = R.Instance ("test: " ^ Thm.string_of_thm_global thy th),
       conditioned = conditioned, rewrites = [th], pos = Position.none}) thy;

(*an instance, and its facts and rule without proofs; a qualified name n has mandatory
  qualifiers*)
fun fake thy s = Skip_Proof.make_thm thy (Logic.varify_global (Syntax.read_prop_global thy s));
fun path s = map (rpair Position.none) (space_explode "." s);
fun inst n Ts C params wh prems thy =
  let
    val vars = map (fn (x, T) => Free (x, Syntax.read_typ_global thy T)) params;
    val ctxt = fold Variable.declare_term vars (Proof_Context.init_global thy);
    val (qualifiers, base) = split_last (Long_Name.explode n);
  in
    #2 (Concept_Type.define_instance ctxt
      {family = NONE, name = fold_rev (Binding.qualify true) qualifiers (Binding.name base),
       define = true,
       concept = (map (Syntax.read_typ_global thy) Ts, Sign.intern_const thy C), params = vars,
       where_ = map (pair true o apfst path) wh,
       premises = map (Syntax.read_term ctxt) prems, conditions = NONE} thy
      |> (fn {define, ...} => define [] thy))
  end;
fun inst_facts c dests of_concept rule thy =
  let val c' = Sign.intern_const thy c in
    thy
    |> Concept_Package.add_instance_facts c'
        {destructions = map (fn (l, s) => (l, fake thy s)) dests, of_concept = fake thy of_concept}
    |> (fn thy' =>
        R.add_instance_entries Position.none {rule = fake thy' rule, theorem = fake thy' of_concept} thy')
  end;

end
\<close>

text \<open>An instance of twin: its structure term mentions the instance constant pair, on a skeleton
  that is not a variable.\<close>

setup \<open>IT.inst "pair" ["'a"] "twin" [("G", "'a group"), ("K", "'a group")]
  [("a", "G"), ("b", "K")] ["comm_group G", "comm_group K"]\<close>
setup \<open>IT.inst_facts "pair" [("hostg", "concept (pair G K) \<Longrightarrow> comm_group G"),
    ("hostk", "concept (pair G K) \<Longrightarrow> comm_group K")]
  "concept (pair G K) \<Longrightarrow> twin (pair G K)" "comm_group G \<Longrightarrow> comm_group K \<Longrightarrow> twin (pair G K)"\<close>

text \<open>The instance units of group on a monoid: an instance constant inside an item
  (Units_Count) and inside a fact (Items_M6, in session Concept_Item_Values_Test).\<close>

axiomatization unit_set :: "'a monoid \<Rightarrow> 'a set" and unit_inv :: "'a monoid \<Rightarrow> 'a \<Rightarrow> 'a"

setup \<open>IT.inst "units" ["'a"] "group" [("M", "'a monoid")]
  [("carrier", "unit_set M"), ("mult", "monoid.mult M"), ("one", "monoid.one M"), ("inv", "unit_inv M")]
  ["monoid M"]\<close>
setup \<open>IT.inst_facts "units" [("host", "concept (units M) \<Longrightarrow> monoid M")]
  "concept (units M) \<Longrightarrow> group (units M)" "monoid M \<Longrightarrow> group (units M)"\<close>

end
