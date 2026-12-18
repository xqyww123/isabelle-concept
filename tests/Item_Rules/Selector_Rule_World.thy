(*The world of the tests of a rule that the user adds to the selector Simpset with
  concept_import_simp, and deletes from it (33.6 of CONCEPT_DESIGN_B_REASONING.md): the entries
  that an added rule rewrites as they stand get their new form beside the old one, and no
  variable of an entry gets a value.  sfp and sfq are structures of a set of sets, the other
  constants structures of a set.  The tests register the rules and add Pow_iff themselves; they
  use the checks of S1_World.  Each test writes NAME.out beside its theory; a FAIL fails the
  build*)
theory Selector_Rule_World
  imports S1_World
begin

text \<open>These tests are about what the feed stores, so three rewrites leave the simpset of the
  theory, which gives an entry its simplified shape and a goal its simplified writing (11.3 and
  11.4 of CONCEPT_SKELETON_MATCHING_PLAN.md).  With Pow_iff, an entry would have its new form
  already as its shape, and a goal written with the left side would meet it; with Collect_mem_eq
  and the procedure Collect_mem, an entry on {x. x \<in> ?S}, as r3, would have the shape
  sfm (sfp ?S), which meets every goal on sfp\<close>

declare Pow_iff [simp del] Collect_mem_eq [simp del]
declare [[simproc del: Collect_mem]]

concept 'a sfm = carrier :: "'a set"
concept 'a sfg = carrier :: "'a set" + one :: 'a

consts sfp :: "'a set set \<Rightarrow> 'a sfm" sfq :: "'a set set \<Rightarrow> 'a sfm"
consts sgp :: "'a set \<Rightarrow> 'a sfg" sgq :: "'a set \<Rightarrow> 'a sfg"
  sgr :: "'a set \<Rightarrow> 'a sfg" sgs :: "'a set \<Rightarrow> 'a sfg" sgt :: "'a set \<Rightarrow> 'a sfg"
consts sfc :: "'a set"

text \<open>r2 has r1 as its premise; r3 is about an arbitrary set, so that only a value for S would
  make Pow_iff meet it; r4 has no variable; r5 is r1 but for what the fixed rules of the selector
  Simpset take away; r6 has two places that Pow_iff rewrites, and one that only a value for S would
  make it meet\<close>

lemma r1: "sfm (sfp {x. x \<in> Pow A})" sorry
lemma r2: "sfm (sfp {x. x \<in> Pow A}) \<Longrightarrow> sfg (sgp A)" sorry
lemma r3: "sfm (sfp {x. x \<in> S})" sorry
lemma r4: "sfm (sfp {x. x \<in> Pow sfc})" sorry
lemma r5: "sfm (sfp {x. x \<in> UNIV \<and> x \<in> Pow A})" sorry
lemma r6: "sfm (sfp {x. x \<in> Pow A \<and> x \<in> Pow B \<and> x \<in> S})" sorry

text \<open>for the goals told on a premise that no fact in hand gives: q1 proves the premise of q2 and
  q2', and has a premise itself, the fact s1\<close>

lemma q1: "sfg (sgs A) \<Longrightarrow> sfm (sfq {x. x \<in> Pow A})" sorry
lemma s1: "sfg (sgs A)" sorry
lemma q2: "sfm (sfq {x. x \<in> Pow A}) \<Longrightarrow> sfg (sgr A)" sorry
lemma q2': "sfm (sfq {x. x \<in> Pow A}) \<Longrightarrow> sfg (sgt A)" sorry

ML \<open>
structure Selector_Rule =
struct

structure R = Concept_Reasoner;

(*S1.declared on the fact of this name*)
fun declared text name thy =
  S1.declared text (Proof_Context.get_thm (Proof_Context.init_global thy) name) thy;

val intro = declared "concept_intro";
val intro_del = declared "concept_intro del";
val add = declared "concept_import_simp";
val del = declared "concept_import_simp del";

(*the proposition that s states, its type variables schematic, as those of an entry are*)
fun entry_prop thy s = Logic.varify_types_global (S1.prop (Proof_Context.init_global thy) s);

(*the entry of the theory with this proposition, whatever the names of its variables*)
fun entry thy s =
  let val p = entry_prop thy s
  in find_first (fn q => Pattern.equiv thy (p, q)) (R.theory_propositions thy) end;

(*an entry with its sources*)
fun entry_line thy q =
  let val show = S1.show (Proof_Context.init_global thy) in
    show q ^
    (case R.entry_sources thy q of
      SOME {rules, given, completions_of} =>
        "; rules " ^ commas (sort_strings (map show rules)) ^ (if given then "; given" else "") ^
        "; completions of " ^ commas (sort_strings (map show completions_of))
    | NONE => "; no sources")
  end;

(*the checks write to the output of out, the theory of the test; thy: the theory checked*)

(*the entries about the structures sfp, sfq and sfh, for a look*)
fun note_entries out thy =
  R.theory_propositions thy
  |> filter (Term.exists_Const (fn (c, _) =>
      member (op =) ["sfp", "sfq", "sfh"] (Long_Name.base_name c)))
  |> map (entry_line thy) |> sort_strings |> List.app (S1.note out o prefix "  entry: ");

fun expect_entry out thy label s expected =
  let val found = entry thy s in
    S1.pass out (is_some found = expected)
      [label, "entry " ^ s, "expected " ^ (if expected then "stored" else "absent"),
       (case found of SOME q => entry_line thy q | NONE => "absent")]
  end;

(*the entries that thy1 has and thy0 has not are these, each once*)
fun expect_added out (thy0, thy1) label ss =
  let
    val added = subtract (op aconv) (R.theory_propositions thy0) (R.theory_propositions thy1);
    val ok =
      length added = length ss andalso
      eq_set (Pattern.equiv thy1) (added, map (entry_prop thy1) ss);
  in
    S1.pass out ok
      [label, "entries added", "expected " ^ (if null ss then "none" else commas ss),
       (if null added then "none" else commas (map (entry_line thy1) added))]
  end;

(*the entry s is there as the completion of the entry that r states alone, made by a rule of the
  selector Simpset: no declaration of equations has made it, and it has no record, for no step
  gave values*)
fun expect_completion out thy label s r =
  let
    val ok =
      (case (entry thy s, entry thy r) of
        (SOME q, SOME p) =>
          (case (R.entry_sources thy q, R.entry_note thy q) of
            (SOME {rules = [], given = false, completions_of = [p']},
              SOME (SOME {walked = [], record = NONE}, false)) => p aconv p'
          | _ => false)
      | _ => false);
  in
    S1.pass out ok
      [label, "entry " ^ s, "expected as the completion of " ^ r,
       (case entry thy s of SOME q => entry_line thy q | NONE => "absent")]
  end;

(*a goal by concept_fact*)
fun expect out thy label s expect_proved =
  S1.verdict out (label ^ ": " ^ s) (S1.proves (Proof_Context.init_global thy) s) expect_proved;

(*the goals that the search tells on a goal that it proves*)
fun goals_told thy s =
  let
    val ctxt = Proof_Context.init_global thy;
    val args = {max_distance = NONE, closing = Concept_Search.no_closing};
  in
    (case Concept_Search.search_with_counts args ctxt (S1.prop ctxt s) of
      (R.Found _, {goals, ...}) => SOME goals
    | _ => NONE)
  end;

fun expect_goals out thy label s expected =
  let val told = goals_told thy s in
    S1.pass out (told = SOME expected)
      [label, "goals told on " ^ s, "expected " ^ string_of_int expected,
       (case told of SOME n => string_of_int n | NONE => "not found")]
  end;

fun expect_index out thy label =
  S1.pass out (R.index_agrees thy andalso R.sources_agree thy)
    [label, "the indexes and the sources agree"];

(*a theory with these parents begun, for a merge*)
fun begun name parents = Theory.begin_theory (name, Position.none) parents;

end
\<close>

end
