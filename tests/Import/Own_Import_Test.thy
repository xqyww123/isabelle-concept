(*test of the block importing into its own structure variable (5.3 of CONCEPT_E_IMPORT_PLAN.md,
  "the block imports into its own structure variable"; completion plan D7; concept E,
  2026-12-12; the cases follow T_B1-T_B7 of concept B1's prototype)*)
theory Own_Import_Test
  imports Concept.Concept
begin

ML \<open>
structure OTest =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "own_import_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);

fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

(*printed with the uncheck phase of Isabelle alone, which contracts abbreviations, so that the
  notation of a library does not change what a check reads*)
fun shown_term ctxt t =
  Syntax.unparse_term (Config.put show_types false ctxt)
    (singleton (Proof_Context.standard_term_uncheck ctxt) t)
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of;

fun shown ctxt th = shown_term ctxt (Thm.prop_of th);

fun prop ctxt s = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s;

(*what the concept's own structure variable holds, each copy with the attributes it got*)
fun own ctxt concept =
  let
    val thy = Proof_Context.theory_of ctxt;
    val cs =
      Concept_Import.copies_at_own thy (Sign.intern_type thy concept)
      |> map (fn {copy, sources, ...} =>
          shown ctxt copy ^ "   [" ^
            commas (map (Long_Name.base_name o #1 o Token.name_of_src) sources) ^ "]");
    val _ = out ("  at " ^ concept ^ " itself: " ^ commas cs);
  in cs end;

fun own_has ctxt concept part = exists (String.isSubstring part) (own ctxt concept);

(*the simp rules, the classical rules of the context with this text in them*)
fun simp_rules ctxt part =
  let
    val found =
      Simplifier.dest_simps (Simplifier.simpset_of ctxt)
      |> map (shown_term ctxt o Term_Subst.zero_var_indexes o Thm.prop_of o #2)
      |> filter (String.isSubstring part);
    val _ = out ("  simp rules with " ^ part ^ ": " ^ commas found);
  in found end;

fun classical_rules ctxt part =
  let
    val found =
      Classical.dest_decls ctxt (K true)
      |> map (shown_term ctxt o Term_Subst.zero_var_indexes o Thm.prop_of o #1)
      |> filter (String.isSubstring part);
    val _ = out ("  classical rules with " ^ part ^ ": " ^ commas found);
  in found end;

(*whether the tactic proves the goal, in at most 20 seconds*)
fun proves tac ctxt s =
  (case
    Timeout.apply (Time.fromSeconds 20)
      (fn () => Seq.pull (tac ctxt (Goal.init (Thm.cterm_of ctxt (prop ctxt s))))) ()
   of
    SOME (st, _) => Thm.nprems_of st = 0
  | NONE => false)
  handle ERROR _ => false | Timeout.TIMEOUT _ => false;

(*whether the tactic applies to the goal*)
fun applies tac ctxt s =
  is_some (Seq.pull (tac ctxt (Goal.init (Thm.cterm_of ctxt (prop ctxt s)))))
  handle ERROR _ => false;

val by_auto = proves auto_tac;
val by_blast = proves (fn ctxt => blast_tac ctxt 1);
val by_fact = proves (fn ctxt =>
  Concept_Fact.concept_fact_tac
    {instantiate = false, conditions = true, max_distance = NONE, warn_goal_limit = false} ctxt 1);
val by_rule = applies (fn ctxt => Classical.rule_tac ctxt [] [] 1);

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("own_import_test: " ^ commas (rev (! failures))));

end
\<close>

concept 'a mon7 = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a grp7 = "'a mon7" + inv :: "'a \<Rightarrow> 'a"
concept ('a, 'b) mhom7 = MA: "'a mon7" + MB: "'b mon7" + f :: "'a \<Rightarrow> 'b"
concept ('a, 'b) ghom7 = "('a, 'b) mhom7" + GA: "'a grp7" where mon7 = MA
  + GB: "'b grp7" where mon7 = MB

axiomatization units7 :: "'a mon7 \<Rightarrow> 'a set"
  and subm7 :: "'a mon7 \<Rightarrow> 'a mon7"
  and tag_i tag_dd tag_ee tag_v tag_r tag_r2 tag_t tag_t2 tag_n tag_k tag_q tag_0 tag_h tag_a8 ::
    "'a set \<Rightarrow> bool"
  and tag_g tag_kg tag_z :: "'a set \<Rightarrow> int set \<Rightarrow> bool"
  and tag_br :: "'a mon7 \<Rightarrow> bool"
  and Q0 Q1 P0 P1 :: bool


section \<open>intro, dest, elim (T_B1)\<close>

lemma (in ghom7) b1 [intro]: "tag_i (units7 (grp7.mon7 (ghom7.GA \<S>)))" sorry
lemma (in ghom7) b1d [dest]: "tag_dd (units7 (grp7.mon7 (ghom7.GA \<S>))) \<Longrightarrow> Q0" sorry
lemma (in ghom7) b1e [elim]: "tag_ee (units7 (grp7.mon7 (ghom7.GA \<S>))) \<Longrightarrow> (Q1 \<Longrightarrow> R) \<Longrightarrow> R"
  sorry

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "the intro rule has its copy at ghom7 itself, in the lower form"
    (OTest.own_has ctxt "ghom7" "tag_i (units7 (mhom7.MA (ghom7.mhom7 ?");
  val _ = OTest.check "auto with the intro rule on the upper form"
    (OTest.by_auto ctxt "ghom7 h \<Longrightarrow> tag_i (units7 (grp7.mon7 (ghom7.GA h)))");
  val _ = OTest.check "auto with the dest rule on the upper form"
    (OTest.by_auto ctxt "ghom7 h \<Longrightarrow> tag_dd (units7 (grp7.mon7 (ghom7.GA h))) \<Longrightarrow> Q0");
  val _ = OTest.check "auto with the elim rule on the upper form"
    (OTest.by_auto ctxt "ghom7 h \<Longrightarrow> tag_ee (units7 (grp7.mon7 (ghom7.GA h))) \<Longrightarrow> Q1");
  val _ = OTest.check "blast with the intro rule on the lower form"
    (OTest.by_blast ctxt "ghom7 h \<Longrightarrow> tag_i (units7 (mhom7.MA (ghom7.mhom7 h)))");
  val _ = OTest.check "blast with the dest rule on the lower form"
    (OTest.by_blast ctxt "ghom7 h \<Longrightarrow> tag_dd (units7 (mhom7.MA (ghom7.mhom7 h))) \<Longrightarrow> Q0");
  val _ = OTest.check "blast with the elim rule on the lower form"
    (OTest.by_blast ctxt "ghom7 h \<Longrightarrow> tag_ee (units7 (mhom7.MA (ghom7.mhom7 h))) \<Longrightarrow> Q1");
\<close>

context ghom7
begin
ML_val \<open>
  val _ = OTest.check "in the block: blast with the intro rule on the lower form"
    (OTest.by_blast \<^context> "tag_i (units7 (mhom7.MA (ghom7.mhom7 \<S>)))");
\<close>
end

text \<open>no copy where no equation of the concept may rewrite the rule\<close>

lemma (in ghom7) b0 [intro]: "tag_0 (units7 (subm7 (mhom7.MA (ghom7.mhom7 \<S>))))" sorry

ML_val \<open>
  val _ = OTest.check "a rule without a redex of a concept equation has no copy at ghom7 itself"
    (not (OTest.own_has \<^context> "ghom7" "tag_0"));
\<close>


section \<open>simp: nothing at the concept's own structure variable (T_B2)\<close>

lemma (in ghom7) b2 [simp]: "tag_v (units7 (grp7.mon7 (ghom7.GA \<S>)))" sorry

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "no simp copy at ghom7 itself" (not (OTest.own_has ctxt "ghom7" "tag_v"));
  val _ = OTest.check "one simp rule on the lower form"
    (length (OTest.simp_rules ctxt "tag_v (units7 (mhom7.MA") = 1);
\<close>

text \<open>A simp rule with a redex of a projection equation and a field of a global instance: the copy function would
  give the value of the field as well, simp's writing of the rule (D6) does not.  No copy, so no
  second simp rule\<close>

concept_instance zmon7: mon7 where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent) by -

lemma (in ghom7) b2g [simp]: "tag_g (units7 (grp7.mon7 (ghom7.GA \<S>))) (mon7.carrier zmon7)"
  sorry

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "a simp rule with a field of a global instance: no copy at ghom7 itself"
    (not (OTest.own_has ctxt "ghom7" "tag_g"));
  val _ = OTest.check "a simp rule with a field of a global instance: one simp rule"
    (length (OTest.simp_rules ctxt "tag_g") = 1);
\<close>

text \<open>Only projection equations and mapped fields on views start the step: a rule whose only part
  that the copy function rewrites is a field of a global instance has no copy at ghom7 itself,
  though its copy would differ\<close>

lemma (in ghom7) bz [intro]: "tag_z (units7 (mhom7.MA (ghom7.mhom7 \<S>))) (mon7.carrier zmon7)"
  sorry

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "a field of a global instance alone: no copy at ghom7 itself"
    (not (OTest.own_has ctxt "ghom7" "tag_z"));
  val _ = OTest.check "a field of a global instance alone: no classical rule with its value"
    (not (exists (String.isSubstring "UNIV") (OTest.classical_rules ctxt "tag_z")));
\<close>


section \<open>Deletions (T_B3)\<close>

lemma (in ghom7) b3 [intro]: "tag_r (units7 (grp7.mon7 (ghom7.GA \<S>)))" sorry
lemma (in ghom7) b3b [intro]: "tag_r2 (units7 (grp7.mon7 (ghom7.GA \<S>)))" sorry

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "before: auto proves with b3"
    (OTest.by_auto ctxt "ghom7 h \<Longrightarrow> tag_r (units7 (grp7.mon7 (ghom7.GA h)))");
  val _ = OTest.check "before: auto proves with b3b"
    (OTest.by_auto ctxt "ghom7 h \<Longrightarrow> tag_r2 (units7 (grp7.mon7 (ghom7.GA h)))");
\<close>

declare (in ghom7) b3 [rule del]

context ghom7
begin
declare b3b [rule del]
ML_val \<open>
  val _ = OTest.check "a deletion in the block: blast in the block no longer proves"
    (not (OTest.by_blast \<^context> "tag_r2 (units7 (mhom7.MA (ghom7.mhom7 \<S>)))"));
\<close>
end

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "declare (in ghom7) [rule del] reaches the copy"
    (null (OTest.classical_rules ctxt "tag_r ("));
  val _ = OTest.check "a deletion in the block reaches the copy in the theory"
    (null (OTest.classical_rules ctxt "tag_r2 ("));
  val _ = OTest.check "after the deletions: auto does not prove with b3"
    (not (OTest.by_auto ctxt "ghom7 h \<Longrightarrow> tag_r (units7 (grp7.mon7 (ghom7.GA h)))"));
\<close>

text \<open>a deletion written in the theory reaches the copy (D9)\<close>

lemma (in ghom7) b3t [intro]: "tag_t (units7 (grp7.mon7 (ghom7.GA \<S>)))" sorry
lemma (in ghom7) b3t2 [intro]: "tag_t2 (units7 (grp7.mon7 (ghom7.GA \<S>)))" sorry

ML_val \<open>
  val _ = OTest.check "before: the copy of b3t is a classical rule"
    (not (null (OTest.classical_rules \<^context> "tag_t (units7 (mhom7.MA")));
\<close>

declare ghom7.b3t [rule del]

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "a theory-level [rule del] reaches the copy"
    (null (OTest.classical_rules ctxt "tag_t ("));
  val _ = OTest.check "after it auto does not prove on the upper form"
    (not (OTest.by_auto ctxt "ghom7 h \<Longrightarrow> tag_t (units7 (grp7.mon7 (ghom7.GA h)))"));
  val del_ctxt =
    Context.proof_map (Thm.attribute_declaration Classical.rule_del @{thm ghom7.b3t2}) ctxt;
  val _ = OTest.check "auto del: does not reach the copy (a signed cost): auto still proves"
    (OTest.by_auto del_ctxt "ghom7 h \<Longrightarrow> tag_t2 (units7 (grp7.mon7 (ghom7.GA h)))");
\<close>

text \<open>declared again in the theory after its deletion there: the copy comes back\<close>

declare ghom7.b3t [intro]

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "intro again after a theory-level rule del: the copy is a classical rule"
    (not (null (OTest.classical_rules ctxt "tag_t (units7 (mhom7.MA")));
  val _ = OTest.check "intro again after a theory-level rule del: auto proves the upper form"
    (OTest.by_auto ctxt "ghom7 h \<Longrightarrow> tag_t (units7 (grp7.mon7 (ghom7.GA h)))");
\<close>


section \<open>No notes (T_B4)\<close>

lemma (in ghom7) b4 [intro]: "tag_n (units7 (grp7.mon7 (ghom7.GA \<S>)))" sorry

ML_val \<open>
  val thy = \<^theory>;
  val notes =
    Concept_Import.notes_of thy (Sign.intern_type thy "ghom7")
    |> filter (String.isSubstring "tag_n" o OTest.shown \<^context> o #rule);
  val _ = OTest.check "no note is made at ghom7 itself: the rule has its own note only"
    (case notes of [{id = Concept_Import.Own _, ...}] => true | _ => false);
  val _ = OTest.check "the copy is declared"
    (OTest.by_blast \<^context> "ghom7 h \<Longrightarrow> tag_n (units7 (mhom7.MA (ghom7.mhom7 h)))");
\<close>


section \<open>concept_intro: nothing at the concept's own structure variable (T_B5)\<close>

lemma (in ghom7) b5 [concept_intro]: "mon7 (subm7 (grp7.mon7 (ghom7.GA \<S>)))" sorry

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "no copy of a concept_intro rule at ghom7 itself"
    (not (OTest.own_has ctxt "ghom7" "mon7 (subm7"));
  val _ = OTest.check "the entry of the rule is in form: concept_fact on the lower form"
    (OTest.by_fact ctxt "ghom7 h \<Longrightarrow> mon7 (subm7 (mhom7.MA (ghom7.mhom7 h)))");
\<close>


section \<open>iff: its classical half (T_B6)\<close>

lemma (in ghom7) b6 [iff]: "tag_k (units7 (grp7.mon7 (ghom7.GA \<S>))) \<longleftrightarrow> P0" sorry

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "the copy at ghom7 itself got iff"
    (OTest.own_has ctxt "ghom7" "tag_k (units7 (mhom7.MA");
  val _ = OTest.check "blast on the lower form, by the classical half of iff"
    (OTest.by_blast ctxt "ghom7 h \<Longrightarrow> P0 \<Longrightarrow> tag_k (units7 (mhom7.MA (ghom7.mhom7 h)))");
  val _ = OTest.check "one simp rule on the lower form: the copy gives none"
    (length (OTest.simp_rules ctxt "tag_k (units7 (mhom7.MA") = 1);
  val _ = OTest.check "auto on the upper form"
    (OTest.by_auto ctxt "ghom7 h \<Longrightarrow> P0 \<Longrightarrow> tag_k (units7 (grp7.mon7 (ghom7.GA h)))");
\<close>

text \<open>with a field of a global instance: the copy gives no second simp rule, its classical half
  has the value of the field\<close>

lemma (in ghom7) b6g [iff]:
  "tag_kg (units7 (grp7.mon7 (ghom7.GA \<S>))) (mon7.carrier zmon7) \<longleftrightarrow> P0" sorry

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "iff with a field of a global instance: one simp rule"
    (length (OTest.simp_rules ctxt "tag_kg") = 1);
  val _ = OTest.check "iff with a field of a global instance: blast with its classical half"
    (OTest.by_blast ctxt "ghom7 h \<Longrightarrow> P0 \<Longrightarrow> tag_kg (units7 (mhom7.MA (ghom7.mhom7 h))) UNIV");
\<close>

text \<open>a bridge between the upper and the lower writing: its copy states X = X, which would
  give classical rules that hand the goal back; it has none\<close>

lemma (in ghom7) bridge [iff]:
  "tag_br (grp7.mon7 (ghom7.GA \<S>)) \<longleftrightarrow> tag_br (mhom7.MA (ghom7.mhom7 \<S>))" sorry

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "a bridge: no copy at ghom7 itself"
    (not (OTest.own_has ctxt "ghom7" "tag_br"));
  val _ = OTest.check "a bridge: only the two classical rules of the bridge itself"
    (length (OTest.classical_rules ctxt "tag_br") = 2);
\<close>

text \<open>iff? gives rules of the method rule only, at ghom7 itself too\<close>

lemma (in ghom7) b8 [iff?]: "tag_q (units7 (grp7.mon7 (ghom7.GA \<S>))) \<longleftrightarrow> P1" sorry

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "iff?: no classical rule" (null (OTest.classical_rules ctxt "tag_q"));
  val _ = OTest.check "iff?: blast does not prove on the lower form"
    (not (OTest.by_blast ctxt "ghom7 h \<Longrightarrow> P1 \<Longrightarrow> tag_q (units7 (mhom7.MA (ghom7.mhom7 h)))"));
  val _ = OTest.check "iff?: the method rule applies on the lower form"
    (OTest.by_rule ctxt "tag_q (units7 (mhom7.MA (ghom7.mhom7 h)))");
\<close>

declare (in ghom7) b8 [iff del]

ML_val \<open>
  val _ = OTest.check "iff del: the method rule no longer applies on the lower form"
    (not (OTest.by_rule \<^context> "tag_q (units7 (mhom7.MA (ghom7.mhom7 h)))"));
\<close>


section \<open>An extended cong rule (T_B7)\<close>

definition ueqx7 :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where "ueqx7 x y \<longleftrightarrow> x = y"

lemma ueqx7_refl: "ueqx7 x x"
  and ueqx7_trans [trans]: "ueqx7 x y \<Longrightarrow> ueqx7 y z \<Longrightarrow> ueqx7 x z"
  by (simp_all add: ueqx7_def)

declare ueqx7_refl [cong "ueqx7"]

axiomatization opg7 :: "'a mon7 \<Rightarrow> 'a \<Rightarrow> 'a"

lemma (in ghom7) b7 [cong "ueqx7"]:
  "ueqx7 x x' \<Longrightarrow> ueqx7 (opg7 (grp7.mon7 (ghom7.GA \<S>)) x) (opg7 (grp7.mon7 (ghom7.GA \<S>)) x')"
  sorry

ML_val \<open>
  val ctxt = \<^context>;
  val congs =
    maps #2 (#extended_congs (Raw_Simplifier.dest_extended (Simplifier.simpset_of ctxt)))
    |> map (OTest.shown ctxt o Thm.transfer' ctxt);
  val _ = OTest.out ("  extended cong rules: " ^ commas congs);
  val _ = OTest.check "an extended cong rule on the lower form"
    (exists (String.isSubstring "opg7 (mhom7.MA") congs);
\<close>


section \<open>An assumption of a header\<close>

concept ('a, 'b) ghom8 = "('a, 'b) mhom7" + GA: "'a grp7" where mon7 = MA
  + assumes ga8 [intro]: "tag_a8 (units7 (grp7.mon7 (ghom8.GA \<S>)))"

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "an assumption of a header has its copy at its concept itself"
    (OTest.own_has ctxt "ghom8" "tag_a8 (units7 (mhom7.MA (ghom8.mhom7");
  val _ = OTest.check "blast with it on the lower form"
    (OTest.by_blast ctxt "ghom8 h \<Longrightarrow> tag_a8 (units7 (mhom7.MA (ghom8.mhom7 h)))");
\<close>


section \<open>Rules written in a theory (D9)\<close>

lemma h7 [intro]: "ghom7 g \<Longrightarrow> tag_h (units7 (grp7.mon7 (ghom7.GA g)))" sorry

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "a rule written in the theory has its copy at ghom7 itself"
    (OTest.own_has ctxt "ghom7" "tag_h (units7 (mhom7.MA");
  val _ = OTest.check "blast with it on the lower form"
    (OTest.by_blast ctxt "ghom7 h \<Longrightarrow> tag_h (units7 (mhom7.MA (ghom7.mhom7 h)))");
\<close>

declare h7 [rule del]

ML_val \<open>
  val _ = OTest.check "its deletion in the theory reaches the copy"
    (null (OTest.classical_rules \<^context> "tag_h ("));
\<close>

section \<open>Copies that a site would withhold as too general\<close>

text \<open>neither test of 5 of CONCEPT_DESIGN_E_IMPORT.md is asked at the concept's own structure
  variable (3.9): the copy is the author's own declaration in the other writing of the structure.
  The pattern test would withhold the first, about an arbitrary set of a concept premise of the
  rule; the direction check the second, whose copy has the bare structure\<close>

axiomatization subk7 :: "'a mon7 \<Rightarrow> 'a set \<Rightarrow> 'a mon7"

lemma (in ghom7) own_closed [intro]:
  "mon7 (subk7 (grp7.mon7 (ghom7.GA \<S>)) K) \<Longrightarrow> x \<in> K \<Longrightarrow> y \<in> K \<Longrightarrow>
    mon7.mult (grp7.mon7 (ghom7.GA \<S>)) x y \<in> K" sorry

concept 'a dm7 = carrier :: "'a set" + one :: 'a
concept 'a dg7 = "'a dm7" + inv :: "'a \<Rightarrow> 'a"
concept 'a dh7 = "'a dm7" + v: "'a dg7" where carrier = carrier one = one inv = "\<lambda>x. x"

axiomatization tag_d :: "'a set \<Rightarrow> bool"

lemma (in dh7) own_view [intro]: "tag_d (dm7.carrier (dg7.dm7 (dh7.v \<S>)))" sorry

ML_val \<open>
  val ctxt = \<^context>;
  val _ = OTest.check "a rule about an arbitrary set of its own concept premise has its copy"
    (OTest.own_has ctxt "ghom7" "mon7.mult (mhom7.MA (ghom7.mhom7");
  val _ = OTest.check "blast with it on the lower form"
    (OTest.by_blast ctxt
      ("ghom7 h \<Longrightarrow> mon7 (subk7 (mhom7.MA (ghom7.mhom7 h)) K) \<Longrightarrow> x \<in> K \<Longrightarrow> y \<in> K \<Longrightarrow> " ^
        "mon7.mult (mhom7.MA (ghom7.mhom7 h)) x y \<in> K"));
  val _ = OTest.check "a rule on a view that has the type of the concept has its copy"
    (OTest.own_has ctxt "dh7" "tag_d (dm7.carrier ?");
  val _ = OTest.check "blast with it on the structure itself"
    (OTest.by_blast ctxt "dh7 M \<Longrightarrow> tag_d (dm7.carrier M)");
\<close>

ML_val \<open>OTest.finish ()\<close>

end
