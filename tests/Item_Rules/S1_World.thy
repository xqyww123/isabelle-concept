(*The world of the tests of step 1 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md):
  the equations of a concept definition, its projection equations and the values of the fields
  that its headers map or give, are fed into the completion when the concept is declared.  The
  tests declare the concepts whose equations they need themselves, so that their declarations are
  the moment at which the equations are recorded.  Each test writes NAME.out beside its theory; a
  FAIL fails the build*)
theory S1_World
  imports Concept.Concept
begin

consts Qg :: "'a \<Rightarrow> bool" Pc :: "'a \<Rightarrow> bool" Q :: "'a \<Rightarrow> bool"

concept 'a carrier_struct = carrier :: "'a set"
concept 'a semigroup = "'a carrier_struct" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a monoid = "'a semigroup" + one :: 'a
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
concept 'a comm_monoid = "'a monoid"
concept 'a comm_group = "'a group" + assumes cm: "comm_monoid (group.monoid \<S>)"
concept 'a cg = "'a group" + assumes cg_t: "Pc \<S>"
concept 'a ring = "'a monoid" + add: "'a comm_group" where carrier = carrier
concept 'a csg = "'a semigroup"

text \<open>for the example of mapped fields: a subgroup on any set\<close>
concept_instance (in group) sub: group
  where carrier = "H" (transparent)
    mult = "semigroup.mult (monoid.semigroup (group.monoid \<S>))" (transparent)
    one = "monoid.one (group.monoid \<S>)" (transparent)
    inv = "group.inv \<S>" (transparent)
  for H :: "'a set"
  sorry

text \<open>the hom tower below group_hom\<close>
concept ('a, 'b) hom = A: "'a carrier_struct" + B: "'b carrier_struct" + f :: "'a \<Rightarrow> 'b"
concept ('a, 'b) semigroup_hom = "('a, 'b) hom"
  + SA: "'a semigroup" where carrier_struct = A
  + SB: "'b semigroup" where carrier_struct = B
concept ('a, 'b) monoid_hom = "('a, 'b) semigroup_hom"
  + MA: "'a monoid" where semigroup = SA
  + MB: "'b monoid" where semigroup = SB

ML \<open>
structure S1 =
struct

structure R = Concept_Reasoner;
val clean = Protocol_Message.clean_output;
(*with Isabelle's own uncheck phase alone, so that the test sees the term, not a notation of it*)
fun show ctxt t = clean (Pretty.string_of
  (Syntax.unparse_term ctxt (singleton (Proof_Context.standard_term_uncheck ctxt) t)));
fun prop ctxt s = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s;

(*the output NAME.out beside the theory*)
fun out thy =
  Path.append (Resources.master_directory thy)
    (Path.basic (Context.theory_base_name thy ^ ".out"));
fun start thy = File.write (out thy) "";
fun note thy s = File.append (out thy) (s ^ "\n");

fun pass thy ok words = note thy (space_implode " | " ((if ok then "PASS" else "FAIL") :: words));

(*the verdict on an observation: proved where proved is expected, anything else where it is not*)
fun verdict thy name observed expect_proved =
  pass thy ((observed = "proved") = expect_proved)
    [name, "observed=" ^ observed,
     "expected=" ^ (if expect_proved then "proved" else "not proved")];

fun result ctxt st =
  (case Seq.pull st of
    SOME (st', _) =>
      (case Thm.prems_of st' of
        [] => "proved"
      | left => "left: " ^ commas (map (show ctxt) left))
  | NONE => "not proved")
  handle ERROR msg => "error: " ^ clean msg;

fun init ctxt p = Goal.init (Thm.cterm_of ctxt p);

fun proves_term ctxt p =
  result ctxt
    (Concept_Fact.concept_fact_tac
      {instantiate = false, conditions = true, max_distance = NONE, warn_goal_limit = false}
      ctxt 1 (init ctxt p));
fun proves ctxt s = proves_term ctxt (prop ctxt s);

(*by simp: the goal rewritten, and closed by the solver concept_fact*)
fun simp_proves ctxt s = result ctxt (asm_full_simp_tac ctxt 1 (init ctxt (prop ctxt s)));

(*what simp leaves of a goal: its subgoal, or none*)
fun simp_left ctxt p =
  (case Seq.pull (asm_full_simp_tac ctxt 1 (init ctxt p)) of
    SOME (st, _) => (case Thm.prems_of st of [g] => SOME g | _ => NONE)
  | NONE => SOME p);

(*equations fed as the declaration declares them, as an instance with rewrites feeds them*)
fun feed declaration ths =
  Context.theory_map
    (R.add_instance_equations
      {declaration = declaration, conditioned = false, rewrites = ths, pos = Position.none});

(*the theory that the attribute text, as "concept_intro del", gives on th*)
fun declared text th thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val toks =
      Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
    val src =
      Attrib.check_src ctxt (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
  in #2 (Thm.theory_attributes [Attrib.attribute_global thy src] (Thm.transfer thy th) thy) end;

(*a theory with these parents, made here and ended*)
fun child name parents f = Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));

(*a check of a goal by concept_fact*)
fun expect ctxt label s expect_proved =
  verdict (Proof_Context.theory_of ctxt) label (proves ctxt s) expect_proved;

(*the entries of the theory whose depth has walked declarations that accepts accepts, by
  their names*)
fun made_by accepts thy =
  R.theory_propositions thy |> filter (fn p =>
    (case R.entry_note thy p of
      SOME (SOME {walked, ...}, _) => accepts walked
    | _ => false));
(*those that a concept definition has made*)
val made_by_concepts = made_by (exists (String.isPrefix "concept "));
fun note_made_by_concepts thy =
  note thy ("  entries made by concept definitions: " ^
    string_of_int (length (made_by_concepts thy)));

(*a test: the goal as written by concept_fact, a control that holds without the step under test
  too; note_made, which notes what that step has made; the goal in simp form by concept_fact,
  and the goal as written by simp, which the step under test proves; where simp leaves a goal,
  whether it is the simp form given*)
fun check_with note_made ctxt label written normal =
  let
    val thy = Proof_Context.theory_of ctxt;
    val p = prop ctxt written;
    val n = prop ctxt normal;
    val _ = verdict thy (label ^ ", written, concept_fact (control)") (proves_term ctxt p) true;
    val _ = note_made thy;
    val _ = verdict thy (label ^ ", simp form, concept_fact") (proves_term ctxt n) true;
    val _ = verdict thy (label ^ ", written, simp") (simp_proves ctxt written) true;
    val _ =
      (case simp_left ctxt p of
        SOME g => note thy ("  simp leaves the simp form given: " ^ Value.print_bool (g aconv n))
      | NONE => ());
  in () end;
val check = check_with note_made_by_concepts;

(*at the end of a test: a FAIL in its output fails the build*)
fun finish thy =
  let val text = File.read (out thy) in
    if exists (String.isPrefix "FAIL") (split_lines text)
    then error ("A check failed; see " ^ Path.implode (out thy)) else ()
  end;

end
\<close>

end
