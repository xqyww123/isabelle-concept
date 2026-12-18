(*The gate of D17 (38.4 of CONCEPT_DESIGN_B_REASONING.md, item 1 and the half of item 3 with
  destruction lemmas) as a test.  A completion made with the rewrites of an instance is taken
  apart; these goals are proved only so.  One made with the equations of a concept is stored
  alone*)
theory D17_Gate
  imports Concept.Concept
begin

consts Qg :: "'a \<Rightarrow> bool" Pc :: "'a \<Rightarrow> bool"

concept 'a carrier_struct = carrier :: "'a set"
concept 'a semigroup = "'a carrier_struct" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a monoid = "'a semigroup" + one :: 'a
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
concept 'a comm_monoid = "'a monoid"
concept 'a comm_group = "'a group" + assumes cm: "comm_monoid (group.monoid \<S>)"
concept 'a ring = "'a monoid" + add: "'a comm_group" where carrier = carrier
concept 'a cring = "'a ring" + assumes mc: "comm_monoid (ring.monoid \<S>)"

ML \<open>
structure D17_Gate =
struct
fun out thy =
  Path.append (Resources.master_directory thy)
    (Path.basic (Context.theory_base_name thy ^ ".out"));
fun note thy s = File.append (out thy) (s ^ "\n");
fun proved ctxt s =
  let
    val st = Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt s));
    val tac =
      Concept_Fact.concept_fact_tac
        {instantiate = false, conditions = true, max_distance = NONE, warn_goal_limit = false}
        ctxt 1;
  in (case Seq.pull (tac st) of SOME (st', _) => Thm.no_prems st' | NONE => false) end;
fun expect ctxt label s =
  let val ok = proved ctxt s in
    note (Proof_Context.theory_of ctxt)
      ((if ok then "PASS" else "FAIL") ^ " | " ^ label ^ " | " ^ s);
    if ok then () else error ("D17 gate: not proved: " ^ s)
  end;
fun feed_as declaration ths =
  Context.theory_map
    (Concept_Reasoner.add_instance_equations
      {declaration = declaration, conditioned = false, rewrites = ths, pos = Position.none});
val feed = feed_as o Concept_Reasoner.Instance;
val feed_concept = feed_as o Concept_Reasoner.Concept_Definition;
(*the entry of the theory whose proposition is s but for types: its depth and whether it has
  passed through an instance in a concept, shown*)
fun note_of ctxt s =
  let
    val thy = Proof_Context.theory_of ctxt;
    val untyped = Term.map_types (K dummyT);
    val p =
      untyped (Concept_Reasoner.canonical (Logic.varify_types_global
        (Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s)));
    fun shown (NONE, _) = "own"
      | shown (SOME {walked, record}, _) =
          "walked " ^ commas walked ^
          (case record of
            NONE => ", no record"
          | SOME {closed, ...} => if closed then ", closed" else ", open");
  in
    (case filter (fn q => untyped q aconv p) (Concept_Reasoner.theory_propositions thy) of
      [q] => Option.map shown (Concept_Reasoner.entry_note thy q)
    | _ => NONE)
  end;
(*a check on the table: the entry is stored, its note showing part; or it is absent*)
fun expect_entry ctxt label s expected =
  let
    val observed = note_of ctxt s;
    val ok =
      (case (observed, expected) of
        (SOME n, SOME part) => String.isSubstring part n
      | (NONE, NONE) => true
      | _ => false);
  in
    note (Proof_Context.theory_of ctxt)
      ((if ok then "PASS" else "FAIL") ^ " | " ^ label ^ " | " ^ s ^ " | " ^
        (case observed of SOME n => "stored: " ^ n | NONE => "absent"));
    if ok then () else error ("D17 gate: " ^ label)
  end;
end
\<close>

ML \<open>File.write (D17_Gate.out \<^theory>) ""\<close>

text \<open>An instance in a concept with destruction lemmas: ambient gives group zG\<close>

concept_instance (in group) nrm: group
  where carrier = "N" (transparent)
    mult = "semigroup.mult (monoid.semigroup (group.monoid \<S>))" (transparent)
    one = "monoid.one (group.monoid \<S>)" (transparent)
    inv = "group.inv \<S>" (transparent)
  if n: "Pc N"
  for N :: "'a set"
  sorry

consts zG :: "int group" zN :: "int set" zq :: nat
consts wrapn :: "'a \<Rightarrow> int group"

lemma gn [concept_intro]: "Qg x \<Longrightarrow> comm_group (wrapn x)" sorry
lemma en: "wrapn zq = group.nrm zG zN" sorry
setup \<open>D17_Gate.feed "test: en" @{thms en}\<close>

ML \<open>
  D17_Gate.expect \<^context> "destruction lemma ambient" "Qg zq \<Longrightarrow> group zG";
  D17_Gate.expect_entry \<^context> "reached by taking the completion apart, with its depth"
    "Qg zq \<Longrightarrow> group zG" (SOME "walked instance test: en, closed")
\<close>

text \<open>An instance step that gives no values (a ground rule), in both orders\<close>

consts zG2 :: "int group" zG3 :: "int group" wrapg2 :: "nat \<Rightarrow> int group"
  wrapg3 :: "nat \<Rightarrow> int group"

lemma g2 [concept_intro]: "Qg zq \<Longrightarrow> comm_group (wrapg2 zq)" sorry
lemma e2: "wrapg2 zq = group.nrm zG2 zN" sorry
setup \<open>D17_Gate.feed "test: e2" @{thms e2}\<close>

lemma e3: "wrapg3 zq = group.nrm zG3 zN" sorry
setup \<open>D17_Gate.feed "test: e3" @{thms e3}\<close>
lemma g3 [concept_intro]: "Qg zq \<Longrightarrow> comm_group (wrapg3 zq)" sorry

ML \<open>
  D17_Gate.expect \<^context> "no values, the rule first" "Qg zq \<Longrightarrow> group zG2";
  D17_Gate.expect \<^context> "no values, the instance first" "Qg zq \<Longrightarrow> group zG3"
\<close>

text \<open>A completion made with the equations of a concept is stored alone: the ambient row that
  taking it apart would give is not in the table\<close>

consts zG4 :: "int group" wrapc :: "nat \<Rightarrow> int group"

lemma gc [concept_intro]: "Qg x \<Longrightarrow> comm_group (wrapc x)" sorry
lemma ec: "wrapc zq = group.nrm zG4 zN" sorry
setup \<open>D17_Gate.feed_concept "test: ec" @{thms ec}\<close>

ML \<open>
  D17_Gate.expect_entry \<^context> "the completion of a concept is stored"
    "Qg zq \<Longrightarrow> comm_group (group.nrm zG4 zN)" (SOME "walked concept test: ec");
  D17_Gate.expect_entry \<^context> "and not taken apart" "Qg zq \<Longrightarrow> group zG4" NONE
\<close>

text \<open>A stronger concept at an instance whose view monoid has the source zm\<close>

concept_instance zm: "int monoid" where carrier = "UNIV" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent) sorry
consts wrapr :: "'a \<Rightarrow> int ring"
concept_instance zr: "int ring"
  where monoid = zm (transparent)  add.mult = "(+)" (transparent)  add.one = "0" (transparent)  add.inv = "uminus" (transparent)
  sorry

lemma cr [concept_intro]: "Qg x \<Longrightarrow> cring (wrapr x)" sorry
lemma er: "wrapr zq = zr" sorry
setup \<open>D17_Gate.feed "test: er" @{thms er}\<close>

ML \<open>D17_Gate.expect \<^context> "the view with a source" "Qg zq \<Longrightarrow> comm_monoid zm"\<close>

end
