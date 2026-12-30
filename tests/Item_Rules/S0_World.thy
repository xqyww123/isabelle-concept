(*The world of the tests of step 0 of the completion (32 and 33.4 of
  CONCEPT_DESIGN_B_REASONING.md: the depth rule, the join of depths, the merge, and through_body,
  the flag of what has passed through an instance in a concept).  Equations are fed through
  Concept_Reasoner.add_instance_equations with the declarations named here; they are stated with
  sorry.  The concepts of the hom tower below record their own projection equations as
  declarations (step 1), and these complete two_layers and gkl when those rules are registered: so
  in S0_Chain_* and in S0_Depth2, where gh1 comes after K and L, the order of feeding does not
  decide the checks; the orders that declarations can have are tested in
  S1_Order_Concepts_Chain_* and S1_Order_Instance_Chain_*.  Each test writes NAME.out beside its
  theory; a FAIL fails the build*)
theory S0_World
  imports Concept.Concept
begin

concept 'a carrier_struct = carrier :: "'a set"
concept 'a semigroup = "'a carrier_struct" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a monoid = "'a semigroup" + one :: 'a
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
concept 'a csg = "'a semigroup"
concept 'a cmon = "'a monoid"

concept ('a, 'b) hom = A: "'a carrier_struct" + B: "'b carrier_struct" + f :: "'a \<Rightarrow> 'b"
concept ('a, 'b) semigroup_hom = "('a, 'b) hom"
  + SA: "'a semigroup" where carrier_struct = A
  + SB: "'b semigroup" where carrier_struct = B
concept ('a, 'b) monoid_hom = "('a, 'b) semigroup_hom"
  + MA: "'a monoid" where semigroup = SA
  + MB: "'b monoid" where semigroup = SB
concept ('a, 'b) gh1 = "('a, 'b) monoid_hom"
  + GA: "'a group" where monoid = MA
  + GB: "'b group" where monoid = MB

text \<open>two instances in a concept, for the mark: their declarations are those of instances in a
  concept (they have the destruction lemma ambient)\<close>
concept_instance (in group) sub: group
  where carrier = "H" (transparent)
    mult = "semigroup.mult (monoid.semigroup (group.monoid \<S>))" (transparent)
    one = "monoid.one (group.monoid \<S>)" (transparent)
    inv = "group.inv \<S>" (transparent)
  for H :: "'a set"
  sorry
concept_instance (in group) nrm: group
  where carrier = "N" (transparent)
    mult = "semigroup.mult (monoid.semigroup (group.monoid \<S>))" (transparent)
    one = "monoid.one (group.monoid \<S>)" (transparent)
    inv = "group.inv \<S>" (transparent)
  for N :: "'a set"
  sorry

ML \<open>
structure S0 =
struct

structure R = Concept_Reasoner;
val clean = Protocol_Message.clean_output;
(*with Isabelle's own uncheck phase alone, so that the test sees the term, not a notation of it*)
fun show ctxt t = clean (Pretty.string_of
  (Syntax.unparse_term ctxt (singleton (Proof_Context.standard_term_uncheck ctxt) t)));

(*the output NAME.out beside the theory*)
fun out thy =
  Path.append (Resources.master_directory thy)
    (Path.basic (Context.theory_base_name thy ^ ".out"));
fun start thy = File.write (out thy) "";
fun note thy s = File.append (out thy) (s ^ "\n");

(*equations fed as the declaration declares them*)
fun feed declaration ths =
  Context.theory_map
    (R.add_instance_equations
      {declaration = declaration, conditioned = false, rewrites = ths, pos = Position.none});

(*a proposition as the table knows it: read with schematic variables, its type variables
  schematic, with canonical variables*)
fun entry_prop ctxt s =
  R.canonical
    (Logic.varify_types_global
      (Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s));

(*the entry of the theory whose proposition is this one but for types, the types of the text
  being free: its depth and whether it has passed through an instance in a concept*)
fun note_of ctxt s =
  let
    val thy = Proof_Context.theory_of ctxt;
    val untyped = Term.map_types (K dummyT);
    val p = untyped (entry_prop ctxt s);
  in
    (case filter (fn q => untyped q aconv p) (R.theory_propositions thy) of
      [] => NONE
    | [q] => R.entry_note thy q
    | qs => error ("more than one entry but for types: " ^ string_of_int (length qs) ^ ", " ^ s))
  end;

(*the mark of the one entry under the key of goal whose rule is this proposition but for types*)
fun safety_of ctxt goal s =
  let
    val untyped = Term.map_types (K dummyT);
    val p = untyped (entry_prop ctxt s);
  in
    R.entries_for ctxt (Syntax.read_prop ctxt goal)
    |> filter (fn {rule, ...}: R.entry => untyped (R.canonical (Thm.prop_of rule)) aconv p)
    |> map (fn {safety, ...}: R.entry =>
        (case safety of R.Unsafe => "unsafe" | R.Safe_By_User => "safe by the user"
        | R.Safe_By_System => "safe by the system"))
  end;
fun has ctxt s = is_some (note_of ctxt s);

(*the propositions of the entries of the theory with the constant c, for a look*)
fun dump ctxt c =
  R.theory_propositions (Proof_Context.theory_of ctxt)
  |> filter (Term.exists_Const (fn (c', _) => c' = c))
  |> map (show ctxt) |> sort_strings
  |> List.app (fn line => note (Proof_Context.theory_of ctxt) ("  entry: " ^ line));

fun show_note (NONE, through_body) = "own" ^ (if through_body then ", through body" else "")
  | show_note (SOME {walked, record}, through_body) =
      "walked " ^ commas walked ^
      (case record of
        NONE => ", no record"
      | SOME {closed, brought = (is, js)} =>
          (if closed then ", closed" else ", open") ^
          ", brought " ^ ML_Syntax.print_list ML_Syntax.print_int is ^ " " ^
          ML_Syntax.print_list ML_Syntax.print_int js) ^
      (if through_body then ", through body" else "");

(*a check that the indexes of completion answer as a scan does*)
fun index thy label =
  note thy
    ((if R.index_agrees thy then "PASS" else "FAIL") ^ " | the indexes agree with a scan, " ^
      label);

(*a check: whether the table has the entry, against what is expected; FAIL fails the build*)
fun expect ctxt label s expected =
  let
    val thy = Proof_Context.theory_of ctxt;
    val observed = note_of ctxt s;
    val ok = is_some observed = expected;
    val _ =
      note thy (space_implode " | "
        [if ok then "PASS" else "FAIL", label,
         "expected " ^ (if expected then "stored" else "absent"),
         (case observed of SOME n => "stored: " ^ show_note n | NONE => "absent")]);
  in if ok then () else note thy "  (failed)" end;

(*a check: the table has the entry, and its note shows part*)
fun expect_note ctxt label s part =
  let
    val observed = Option.map show_note (note_of ctxt s);
    val ok = (case observed of SOME n => String.isSubstring part n | NONE => false);
  in
    note (Proof_Context.theory_of ctxt) (space_implode " | "
      [if ok then "PASS" else "FAIL", label, "expected stored with " ^ quote part,
       (case observed of SOME n => "stored: " ^ n | NONE => "absent")])
  end;

(*at the end of a test: a FAIL fails the build*)
fun finish thy =
  if exists (String.isPrefix "FAIL") (split_lines (File.read (out thy)))
  then error "FAIL" else ();

end
\<close>

text \<open>constants of the tests\<close>
consts Pk :: "'a semigroup \<Rightarrow> bool"
consts w :: "'a semigroup \<Rightarrow> 'a semigroup"
consts c :: "'b \<Rightarrow> 'a semigroup"
consts v :: "'b \<Rightarrow> 'a semigroup"
consts m :: "'c \<Rightarrow> 'b"
consts u :: "'c \<Rightarrow> 'a semigroup"

end
