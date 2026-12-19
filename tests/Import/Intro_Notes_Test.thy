(*test of the concept_intro rules written in a theory, which are notes by the hook of the theory
  target (3.7 of CONCEPT_DESIGN_E_IMPORT.md, concept E).  At a global instance the import makes
  no copy of them: the completion of the intro table gives what a copy would (4.3)*)
theory Intro_Notes_Test
  imports Concept.Concept
begin

ML \<open>
structure ITest =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "intro_notes_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);

fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

(*printed with the uncheck phase of Isabelle alone, which contracts abbreviations, so that the
  notation of a library does not change what a check reads*)
fun shown ctxt th =
  Syntax.unparse_term (Config.put show_types false ctxt)
    (singleton (Proof_Context.standard_term_uncheck ctxt) (Thm.prop_of th))
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of;

fun notes ctxt concept =
  let
    val thy = Proof_Context.theory_of ctxt;
    val rs = Concept_Import.notes_of thy (Sign.intern_const thy concept);
    val _ = out ("  notes of " ^ concept ^ ": " ^ string_of_int (length rs));
    val _ =
      rs |> List.app (fn {rule, sources, ...} =>
        out ("    " ^ shown ctxt rule ^ "   [" ^
          commas (map (fn src =>
            #1 (Token.name_of_src src) ^ " " ^
              space_implode " " (map Token.content_of (Token.args_of_src src))) sources) ^ "]"));
  in rs end;

(*concept_fact proves the proposition*)
fun provable ctxt text =
  let val prop = Syntax.read_prop ctxt text in
    can (fn () =>
      Goal.prove ctxt [] [] prop (fn {context, ...} =>
        Concept_Fact.concept_fact_tac
          {instantiate = false, conditions = false, max_distance = NONE, warn_goal_limit = false}
          context 1)) ()
  end;

(*the table has the proposition as an entry without premises.  It relies on this: a copy has no
  premise, and what the completion stores with the values of the leaves of an instance has the
  premise of the rule on it*)
fun has_copy ctxt text =
  let val prop = Syntax.read_prop ctxt text in
    Concept_Reasoner.entries_without_premises ctxt
      (#3 (the (Concept_Reasoner.dest_fact (Proof_Context.theory_of ctxt) prop)))
    |> exists (fn {rule, ...} => Thm.prop_of rule aconv prop)
  end;

(*the simp rules of the context with this text in them*)
fun simp_rules ctxt part =
  let
    val found =
      Simplifier.dest_simps (Simplifier.simpset_of ctxt) |> map (shown ctxt o #2)
      |> filter (String.isSubstring part);
    val _ = out ("  simp rules with " ^ part ^ ": " ^ commas found);
  in found end;

(*there are entries of the intro table with this conclusion, and every one has this safety*)
fun all_marked ctxt text safety =
  let
    val goal = Syntax.read_prop ctxt text;
    val safeties =
      Concept_Reasoner.entries_for ctxt goal
      |> filter (fn {rule, ...} => Thm.concl_of rule aconv goal) |> map #safety;
  in not (null safeties) andalso forall (fn s => s = safety) safeties end;

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("intro_notes_test: " ^ commas (rev (! failures))));

end
\<close>

concept 'a m5 = carrier :: "'a set" + one :: 'a
concept 'a r5 = "'a m5" + zero :: 'a

consts units5 :: "'a m5 \<Rightarrow> 'a m5"
consts units5' :: "'a m5 \<Rightarrow> 'a m5"

concept_instance zm5: m5 where carrier = "UNIV :: int set" (transparent)  one = "1" (transparent) by -
concept_instance zr5: r5 where m5 = zm5 (transparent)  zero = "0" (transparent) by -

ML_val \<open>
  val _ = ITest.check "before the rule: concept_fact does not prove the goal on the source"
    (not (ITest.provable \<^context> "m5 (units5 zm5)"));
  val _ = ITest.notes \<^context> "r5";
\<close>

text \<open>a rule whose concept premise has its variable in the conclusion\<close>

lemma units_r5 [concept_intro]: "r5 R \<Longrightarrow> m5 (units5 (r5.m5 R))"
  sorry

ML_val \<open>
  val rs = ITest.notes \<^context> "r5";
  val _ = ITest.check "a rule of the shape in the theory is a note of r5" (length rs = 1);
  val _ = ITest.check "zr5: no copy; concept_fact proves the goal by the completion"
    (not (ITest.has_copy \<^context> "m5 (units5 zm5)") andalso
      ITest.provable \<^context> "m5 (units5 zm5)");
  val _ = ITest.check "the entries of the goal are Unsafe, as the rule is"
    (ITest.all_marked \<^context> "m5 (units5 zm5)" Concept_Reasoner.Unsafe);
\<close>

text \<open>with "!": what the completion gives is Safe_By_User\<close>

lemma units_r5' [concept_intro!]: "r5 R \<Longrightarrow> m5 (units5' (r5.m5 R))"
  sorry

ML_val \<open>
  val _ = ITest.check "with !: a note, and the entries of the goal are Safe_By_User, as the rule is"
    (length (ITest.notes \<^context> "r5") = 2 andalso
      ITest.all_marked \<^context> "m5 (units5' zm5)" Concept_Reasoner.Safe_By_User);
  val _ = ITest.check "with !: the note of the rule has the source concept_intro !"
    (exists (fn {rule, sources, ...} =>
        String.isSubstring "units5'" (ITest.shown \<^context> rule) andalso
          exists (exists (fn tok => Token.content_of tok = "!") o Token.args_of_src) sources)
      (ITest.notes \<^context> "r5"));
\<close>

text \<open>the variable as the whole structure term, or under a constant that is not a field or a
  view: notes too (3.7 asks only that the conclusion has the variable)\<close>

consts mk5 :: "'a r5 \<Rightarrow> 'a m5"

lemma whole_r5 [concept_intro]: "r5 R \<Longrightarrow> m5 (r5.m5 R)"
  sorry
lemma made_r5 [concept_intro]: "r5 R \<Longrightarrow> m5 (units5 (mk5 R))"
  sorry

ML_val \<open>
  val _ = ITest.check "the part as the whole term, the variable under another constant: notes"
    (length (ITest.notes \<^context> "r5") = 4);
\<close>

text \<open>an instance declared after the rule: no copy, the completion\<close>

concept_instance zm6: m5 where carrier = "UNIV :: nat set" (transparent)  one = "1" (transparent) by -
concept_instance zr6: r5 where m5 = zm6 (transparent)  zero = "0" (transparent) by -

ML_val \<open>
  val _ = ITest.check "a later instance: no copy; concept_fact proves the goal by the completion"
    (not (ITest.has_copy \<^context> "m5 (units5 zm6)") andalso
      ITest.provable \<^context> "m5 (units5 zm6)");
\<close>

text \<open>a rule of the block is recorded once, when the block stores it, and not again by the
  hook of the theory target\<close>

lemma (in r5) units_in [concept_intro]: "m5 (units5' (units5 (r5.m5 \<S>)))"
  sorry

ML_val \<open>
  val _ = ITest.check "a rule of the block: one note, not two"
    (length (ITest.notes \<^context> "r5") = 5);
\<close>

text \<open>a deletion in the theory is a note, and takes back the completions\<close>

declare units_r5 [concept_intro del]

ML_val \<open>
  val rs = ITest.notes \<^context> "r5";
  val _ = ITest.check "the deletion is a note" (length rs = 6);
  val _ = ITest.check "the completions are taken back"
    (not (ITest.provable \<^context> "m5 (units5 zm5)") andalso
      not (ITest.provable \<^context> "m5 (units5 zm6)"));
  val _ = ITest.check "the other rule stays"
    (ITest.provable \<^context> "m5 (units5' zm5)");
\<close>

text \<open>an instance declared after the deletion\<close>

concept_instance zm7: m5 where carrier = "UNIV :: bool set" (transparent)  one = "True" (transparent) by -
concept_instance zr7: r5 where m5 = zm7 (transparent)  zero = "False" (transparent) by -

ML_val \<open>
  val _ = ITest.check
    "after the deletion, at a new instance concept_fact proves the goal of units_r5' and not that of units_r5"
    (not (ITest.provable \<^context> "m5 (units5 zm7)") andalso
      ITest.provable \<^context> "m5 (units5' zm7)");
\<close>

text \<open>a deletion by a theorem that states the rule with other names of variables (the reasoner
  knows a rule by its canonical proposition); a theory-level deletion of a rule of the block\<close>

lemma units_r5'_again: "r5 Q \<Longrightarrow> m5 (units5' (r5.m5 Q))"
  sorry

ML_val \<open>
  val _ = ITest.check "before: concept_fact proves the goals of units_r5' and of units_in"
    (ITest.provable \<^context> "m5 (units5' zm5)" andalso
      ITest.provable \<^context> "m5 (units5' (units5 zm5))");
\<close>

declare units_r5'_again [concept_intro del]
declare r5.units_in [concept_intro del]

ML_val \<open>
  val _ = ITest.check "a deletion with other names of variables takes back the completion"
    (not (ITest.provable \<^context> "m5 (units5' zm5)"));
  val _ = ITest.check "a theory-level deletion of a rule of the block takes back its completion"
    (not (ITest.provable \<^context> "m5 (units5' (units5 zm5))"));
\<close>

text \<open>the same deletion written in the block: a restatement with other names of variables takes
  back the note of the theory's rule, which the intro table knows as the same rule\<close>

consts unitsb :: "'a m5 \<Rightarrow> 'a m5"

lemma units_rb [concept_intro]: "r5 R \<Longrightarrow> m5 (unitsb (r5.m5 R))"
  sorry

lemma (in r5) units_rb_again: "m5 (unitsb (r5.m5 \<S>))"
  sorry

ML \<open>
  val _ = ITest.check "units_rb: concept_fact proves its goal at zr5"
    (ITest.provable \<^context> "m5 (unitsb zm5)");
  val r5_notes = length (ITest.notes \<^context> "r5");
\<close>

declare (in r5) units_rb_again [concept_intro del]

ML_val \<open>
  val _ = ITest.check "units_rb_again [concept_intro del] in the block: its goal at zr5 is gone"
    (not (ITest.provable \<^context> "m5 (unitsb zm5)"));
  val _ = ITest.check "units_rb_again [concept_intro del] in the block: a note of units_rb with the deletion, then its own"
    (case drop r5_notes (ITest.notes \<^context> "r5") of
      [{rule, sources = [src], ...}, {rule = rule', sources = [_], ...}] =>
        String.isSubstring "unitsb (r5.m5 ?R)" (ITest.shown \<^context> rule) andalso
          Concept_Import.is_deletion src andalso
          String.isSubstring "unitsb (r5.m5 ?\<S>)" (ITest.shown \<^context> rule')
    | _ => false);
\<close>

text \<open>a user's rule has the proposition of a note that a view makes for its host.  The deletion
  of the rule upstream, inside a block, takes back the note of the view and its simp copy at the
  instance zh6 of the host, at the level too, and leaves the user's rule\<close>

consts u6 :: "'a set \<Rightarrow> 'a m5"

concept 'a h6 = carrier :: "'a set" + v: "'a m5" where carrier = carrier
concept_instance zh6: h6 where carrier = "{1::nat}" (transparent)  v.one = "0" (transparent) by -

lemma user6 [concept_intro]: "h6 S \<Longrightarrow> m5 (u6 (h6.carrier S))"
  sorry

lemma (in m5) up6 [concept_intro, simp]: "m5 (u6 (m5.carrier \<S>))"
  sorry

ML \<open>val h6_notes = length (ITest.notes \<^context> "h6")\<close>

ML_val \<open>
  val _ = ITest.check "before: zh6 has the simp copy of up6 that comes through the view"
    (length (ITest.simp_rules \<^context> "m5 (u6 {1})") = 1);
\<close>

context m5
begin

declare up6 [concept_intro del, simp del]

ML_val \<open>
  val _ = ITest.check "in the block: the deletion reaches the copy at zh6 at the level"
    (null (ITest.simp_rules \<^context> "m5 (u6 {1})"));
\<close>

end

ML_val \<open>
  val rs = ITest.notes \<^context> "h6";
  val user6 = Thm.prop_of @{thm user6};
  val _ = ITest.check "the user's rule stays: its note has no deletion"
    (not (exists (fn {id = Concept_Import.Own _, rule, sources, ...} =>
        Thm.prop_of rule aconv user6 andalso exists Concept_Import.is_deletion sources
      | _ => false) rs));
  val _ = ITest.check "the table of h6: one note more, the deletion of the view, each once"
    (length rs = h6_notes + 1 andalso
      not (has_duplicates (op =) (map (fn {id, ...}: Concept_Import.note => id) rs)));
  val _ = ITest.check "after the block: zh6 has no simp copy of up6"
    (null (ITest.simp_rules \<^context> "m5 (u6 {1})"));
  val _ = ITest.check "after the block: concept_fact proves the goal of user6 at zh6"
    (ITest.provable \<^context> "m5 (u6 {1::nat})");
\<close>

text \<open>the deletion of a user's rule is a note of that rule, not of a note that a view has made of
  the same proposition: here that note is the later one in the table of h6\<close>

consts u7 :: "'a set \<Rightarrow> 'a m5"

lemma user7 [concept_intro]: "h6 S \<Longrightarrow> m5 (u7 (h6.carrier S))"
  sorry

lemma (in m5) up7 [concept_intro]: "m5 (u7 (m5.carrier \<S>))"
  sorry

ML_val \<open>
  val _ = ITest.check "before: no copy of user7 at zh6; concept_fact proves its goal"
    (not (ITest.has_copy \<^context> "m5 (u7 {1::nat})") andalso
      ITest.provable \<^context> "m5 (u7 {1::nat})");
\<close>

declare user7 [concept_intro del]

ML_val \<open>
  val rs = ITest.notes \<^context> "h6";
  val _ = ITest.check "the deletion of user7 is a note of the user's rule"
    (case List.last rs of
      {id = Concept_Import.Own _, rule, sources = [src], ...} =>
        Thm.prop_of rule aconv Thm.prop_of @{thm user7} andalso Concept_Import.is_deletion src
    | _ => false);
  val _ = ITest.check "and not of the note that the view has made of up7"
    (not (exists (fn {id = Concept_Import.Made _, rule, sources, ...} =>
        String.isSubstring "u7" (ITest.shown \<^context> rule) andalso
          exists Concept_Import.is_deletion sources
      | _ => false) rs));
  val _ = ITest.check
    "after the deletion, the completion of up7 with the leaf values of zh6 still proves the goal"
    (ITest.provable \<^context> "m5 (u7 {1::nat})");
\<close>

text \<open>an upstream deletion of a concept_intro rule takes back what it gave, not a user's own rule
  with the proposition that it takes at an instance or a view: alike whether a site holds a copy
  of the rule for another declaration (pa8, simp) or not (pb8)\<close>

concept 'a pm8 = carrier :: "'a set" + one :: 'a
concept 'a ph8 = carrier :: "'a set" + v: "'a pm8" where carrier = carrier
concept_instance zpm8: pm8 where carrier = "{2::nat}" (transparent)  one = "2" (transparent) by -
concept_instance zph8: ph8 where carrier = "{1::nat}" (transparent)  v.one = "0" (transparent) by -

consts pu8 :: "'a set \<Rightarrow> 'a pm8"
consts pw8 :: "'a set \<Rightarrow> 'a pm8"

lemma (in pm8) pa8 [concept_intro, simp]: "pm8 (pu8 (pm8.carrier \<S>))"
  sorry
lemma (in pm8) pb8 [concept_intro]: "pm8 (pw8 (pm8.carrier \<S>))"
  sorry
lemma user_a8 [concept_intro]: "pm8 (pu8 {2::nat})"
  sorry
lemma user_v8 [concept_intro]: "ph8 S \<Longrightarrow> pm8 (pu8 (ph8.carrier S))"
  sorry
lemma user_b8 [concept_intro]: "pm8 (pw8 {2::nat})"
  sorry

declare (in pm8) pa8 [concept_intro del]
declare (in pm8) pb8 [concept_intro del]

ML_val \<open>
  val _ = ITest.check "the deletion of pa8, which zpm8 holds for simp, leaves the user's rule there"
    (ITest.provable \<^context> "pm8 (pu8 {2::nat})");
  val _ = ITest.check "and the user's rule of the view's proposition, also at zph8"
    (ITest.provable \<^context> "ph8 S \<Longrightarrow> pm8 (pu8 (ph8.carrier S))" andalso
      ITest.provable \<^context> "pm8 (pu8 {1::nat})");
  val _ = ITest.check "the deletion of pb8, which no site holds, leaves the user's rule"
    (ITest.provable \<^context> "pm8 (pw8 {2::nat})");
  val _ = ITest.check "the simp copy of pa8 at zpm8 stays"
    (length (ITest.simp_rules \<^context> "pm8 (pu8 {2})") = 1);
\<close>

text \<open>a rule whose concept premise is concept M, that of the base concept, is no note (3.7):
  the base is on the lookup chain of a view once at each type layer, so as a note it would be
  made twice at h9.w, a view of r5 (at the view and at its m5), under one id in h9's table\<close>

concept 'a m9 = "'a m5"
concept 'a h9 = carrier :: "'a set" + w: "'a r5" where carrier = carrier

ML \<open>
fun h9_each_note_once ctxt =
  ITest.notes ctxt "h9"
  |> map (fn {id, ...}: Concept_Import.note => id)
  |> not o has_duplicates (op =);
\<close>

axiomatization pq9 :: "'a m5 \<Rightarrow> bool" and pr9 :: "'a m5 \<Rightarrow> bool"
  where m9_intro: "concept M \<Longrightarrow> pq9 M \<Longrightarrow> m9 M"
    and pr9_concept: "concept M \<Longrightarrow> pr9 M"
    and pq9_m5: "concept M \<Longrightarrow> m5 M \<Longrightarrow> pq9 M"

declare m9_intro [concept_intro]

ML_val \<open>
  val _ = ITest.check "a concept_intro rule on concept M written in a theory is no note"
    (null (ITest.notes \<^context> "concept"));
  val _ = ITest.check "the table of h9 has each note once" (h9_each_note_once \<^context>);
  val _ = ITest.check "and the intro table has it as written"
    (ITest.provable \<^context> "concept M \<Longrightarrow> pq9 M \<Longrightarrow> m9 M");
\<close>

text \<open>nor in a block, where a fact of the theory is stored as it is\<close>

declare (in h9) pr9_concept [simp]

ML_val \<open>
  val _ = ITest.check "a simp rule on concept M declared in a block is no note"
    (null (ITest.notes \<^context> "concept"));
  val _ = ITest.check "after it, the table of h9 has each note once" (h9_each_note_once \<^context>);
\<close>

text \<open>nor when another concept premise follows concept M: with two concept premises, it is no note
  of the theory either (3.3)\<close>

ML \<open>val m5_notes = length (ITest.notes \<^context> "m5")\<close>

declare (in h9) pq9_m5 [simp]

ML_val \<open>
  val _ = ITest.check "a simp rule on concept M and m5 M declared in a block is no note"
    (null (ITest.notes \<^context> "concept") andalso length (ITest.notes \<^context> "m5") = m5_notes);
  val _ = ITest.check "after it too, the table of h9 has each note once"
    (h9_each_note_once \<^context>);
\<close>

section \<open>A variable occurring only in a concept premise\<close>

text \<open>At a site both marked copies have names but only the rule keeping Y in the conclusion
  is registered (B 33.1). A proof still registers both. Count exact entries, not more general
  rules or the entries of completion, which have an extra premise.\<close>

concept 'a tm = carrier :: "'a set"
concept 'a tq = q :: "'a set"
consts twp :: "'a set \<Rightarrow> 'a tq"  twk :: "'a set \<Rightarrow> 'a tm \<Rightarrow> 'a tq"
lemma (in tm) tlose [concept_intro, concept_export]:
  "tm (Y :: 'a tm) \<Longrightarrow> tq (twp (tm.carrier \<S>))" sorry
lemma (in tm) tkeep [concept_intro, concept_export]:
  "tm (Y :: 'a tm) \<Longrightarrow> tq (twk (tm.carrier \<S>) Y)" sorry

concept_instance tl_fixed: tm where carrier = "{7::int}" (transparent) by -
concept_instance tl_varying: tm where carrier = "{n}" (transparent) for n :: int by -

ML \<open>
fun exact ctxt entries text =
  let val prop = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) text
  in exists (fn p => Pattern.equiv (Proof_Context.theory_of ctxt) (prop, p)) entries end;
fun at_five ctxt entries =
  (exact ctxt entries "tm (?Y :: int tm) \<Longrightarrow> tq (twp {5::int})",
   exact ctxt entries "tm (?Y :: int tm) \<Longrightarrow> tq (twk {5} ?Y)");
fun in_proof ctxt = at_five ctxt (#entries (Concept_Reasoner.contextual_contents ctxt));
val _ =
  let val entries = Concept_Reasoner.theory_propositions \<^theory> in
    ITest.check "tl_fixed: both named, only the rule keeping Y is registered"
      (Concept_Reasoner.leaves_variable_without_value \<^theory> @{thm tl_fixed.tlose} andalso
       not (Concept_Reasoner.leaves_variable_without_value \<^theory> @{thm tl_fixed.tkeep}) andalso
       not (exact \<^context> entries "tm (?Y :: int tm) \<Longrightarrow> tq (twp {7::int})") andalso
       exact \<^context> entries "tm (?Y :: int tm) \<Longrightarrow> tq (twk {7} ?Y)");
    ITest.check "tl_varying: no concrete theory entry at 5"
      (at_five \<^context> entries = (false, false))
  end;
\<close>

lemma True
proof -
  ML_val \<open>ITest.check "before use_concept: neither concrete entry in the proof"
    (in_proof \<^context> = (false, false))\<close>
  use_concept K: "tm (tl_varying 5)" by concept_fact
  ML_val \<open>ITest.check "use_concept: both marked copies registered in the proof"
    (Concept_Reasoner.leaves_variable_without_value \<^theory> @{thm K.tlose} andalso
     not (Concept_Reasoner.leaves_variable_without_value \<^theory> @{thm K.tkeep}) andalso
     in_proof \<^context> = (true, true))\<close>
  show ?thesis ..
qed

ML_val \<open>ITest.finish ()\<close>

end
