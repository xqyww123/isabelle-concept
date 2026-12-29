(*test of the rules written in a theory that are notes of a concept (5.3 of
  CONCEPT_E_IMPORT_PLAN.md, "the rules written in a theory"; completion plan D9; concept E,
  2026-12-12)*)
theory Theory_Notes_Test
  imports Concept.Concept
begin

ML \<open>
structure TTest =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "theory_notes_test.out");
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

fun source_text src =
  space_implode " "
    (Long_Name.base_name (#1 (Token.name_of_src src)) ::
      map Token.content_of (Token.args_of_src src));

(*the notes of a concept, written out*)
fun notes ctxt concept =
  let
    val thy = Proof_Context.theory_of ctxt;
    val rs = Concept_Import.notes_of thy (Sign.intern_const thy concept);
    val _ = out ("  notes of " ^ concept ^ ": " ^ string_of_int (length rs));
    val _ =
      rs |> List.app (fn {rule, sources, ...} =>
        out ("    " ^ shown ctxt rule ^ "   [" ^ commas (map source_text sources) ^ "]" ^
          (case Rule_Cases.get_consumes rule of
            0 => ""
          | n => "   consumes " ^ string_of_int n)));
  in rs end;

fun note_count ctxt concept =
  let val thy = Proof_Context.theory_of ctxt
  in length (Concept_Import.notes_of thy (Sign.intern_const thy concept)) end;

(*the last note of a concept*)
fun last_note ctxt concept = List.last (notes ctxt concept);

(*a site by its name without the theory and the constants that its path names, the oldest
  first*)
fun site ctxt name =
  find_first (fn full =>
      let val base = hd (space_explode " " full)
      in Long_Name.implode (tl (Long_Name.explode base)) = name orelse base = name end)
    (Concept_Import.site_names (Proof_Context.theory_of ctxt));

fun copies ctxt name =
  (case site ctxt name of
    SOME full =>
      map (shown ctxt o #copy) (Concept_Import.copies_at (Proof_Context.theory_of ctxt) full)
  | NONE => []);

(*the site has a copy with this text in it*)
fun has ctxt name part =
  let val cs = copies ctxt name
  in out ("  copies at " ^ name ^ ": " ^ commas cs); exists (String.isSubstring part) cs end;

(*the simp rules of the context with this text in them, their variables without indexes*)
fun simp_rules ctxt part =
  let
    val found =
      Simplifier.dest_simps (Simplifier.simpset_of ctxt)
      |> map (shown_term ctxt o Term_Subst.zero_var_indexes o Thm.prop_of o #2)
      |> filter (String.isSubstring part);
    val _ = out ("  simp rules with " ^ part ^ ": " ^ commas found);
  in found end;

(*the classical rules of the context with this text in them*)
fun classical_rules ctxt part =
  let
    val found =
      Classical.dest_decls ctxt (K true)
      |> map (shown_term ctxt o Term_Subst.zero_var_indexes o Thm.prop_of o #1)
      |> filter (String.isSubstring part);
    val _ = out ("  classical rules with " ^ part ^ ": " ^ commas found);
  in found end;

fun by_simp ctxt text =
  let val prop = Syntax.read_prop ctxt text in
    can (fn () =>
      Goal.prove ctxt [] [] prop (fn {context, ...} => asm_full_simp_tac context 1)) ()
  end;

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("theory_notes_test: " ^ commas (rev (! failures))));

end
\<close>

consts neg9 :: "int \<Rightarrow> int"
consts neg9' :: "nat \<Rightarrow> nat"
consts q9 :: "'a \<Rightarrow> bool"

concept 'a g9 = carrier :: "'a set" + flip :: "'a \<Rightarrow> 'a" + e :: 'a

concept_instance zg9: g9 where carrier = "UNIV :: int set" (transparent)  flip = "neg9" (transparent)  e = "0" (transparent) by -

ML_val \<open>
  val _ = TTest.check "before the rules: simp does not prove the rule on the writing of zg9"
    (not (TTest.by_simp \<^context> "neg9 (neg9 (y::int)) = y"));
  val _ = TTest.check "before the rules: no notes of g9" (TTest.note_count \<^context> "g9" = 0);
\<close>

section \<open>The shape\<close>

text \<open>a simp rule written in a theory, its concept premise first: a note, and the copy at zg9\<close>

lemma flip_flip9 [simp]: "g9 G \<Longrightarrow> x \<in> g9.carrier G \<Longrightarrow> g9.flip G (g9.flip G x) = x"
  sorry

ML_val \<open>
  val rs = TTest.notes \<^context> "g9";
  val _ = TTest.check "a simp rule of the shape is a note of g9"
    (length rs = 1 andalso map TTest.source_text (#sources (hd rs)) = ["simp"]);
  val _ = TTest.check "zg9 has the copy" (TTest.has \<^context> "zg9" "neg9 (neg9");
  val _ = TTest.check "simp proves the rule on the writing of zg9"
    (TTest.by_simp \<^context> "neg9 (neg9 (y::int)) = y");
\<close>

text \<open>the concept premise elsewhere: moved to the front\<close>

lemma flip3_9 [simp]:
  "x \<in> g9.carrier G \<Longrightarrow> g9 G \<Longrightarrow> g9.flip G (g9.flip G (g9.flip G x)) = g9.flip G x"
  sorry

ML_val \<open>
  val {rule, ...} = TTest.last_note \<^context> "g9";
  val _ = TTest.check "the note has the concept premise in front"
    (TTest.note_count \<^context> "g9" = 2 andalso
      Concept_Reasoner.is_concept_premise \<^theory> (Thm.major_prem_of rule) andalso
      String.isSubstring "g9 ?G" (TTest.shown_term \<^context> (Thm.major_prem_of rule)));
  val _ = TTest.check "its copy at zg9 is a simp rule"
    (not (null (TTest.simp_rules \<^context> "neg9 (neg9 (neg9 ?x)) \<equiv> neg9 ?x")));
\<close>

text \<open>what a rule consumes: the attribute consumes counts the premises that are not concept
  premises and stores the number of premises before the next such premise.  A premise put in
  front adds one where the moved premise was not counted; where it was counted, or no count is
  stored, the number stays.  flipE9 stores 2, its concept premise counted; flipE9' stores 1,
  its concept premise after the second premise that is not one\<close>

lemma flipE9 [consumes 1, elim]:
  "x \<in> g9.carrier G \<Longrightarrow> g9 G \<Longrightarrow> (g9.flip G x = g9.e G \<Longrightarrow> P) \<Longrightarrow> P"
  sorry

lemma flipE9' [consumes 1, elim]:
  "g9.flip G x \<in> g9.carrier G \<Longrightarrow> x \<in> g9.carrier G \<Longrightarrow> g9 G \<Longrightarrow>
    (x = g9.e G \<Longrightarrow> P) \<Longrightarrow> P"
  sorry

lemma flipE9'' [elim]:
  "g9.e G \<in> g9.carrier G \<Longrightarrow> g9 G \<Longrightarrow> (g9.flip G (g9.e G) = g9.e G \<Longrightarrow> P) \<Longrightarrow> P"
  sorry

ML_val \<open>
  val rs = TTest.notes \<^context> "g9";
  val consumes = map (Rule_Cases.get_consumes o #rule) (drop 2 rs);
  val _ = TTest.out ("  consumes: " ^ commas (map string_of_int consumes));
  val _ = TTest.check ("consumes: 2 stays 2 where the concept premise was counted; " ^
    "1 becomes 2 where it was not; none stays none") (consumes = [2, 2, 0]);
  val prems = Thm.prems_of (#rule (nth rs 2));
  val _ = TTest.out ("  premises of the note of flipE9: " ^ commas (map (TTest.shown_term \<^context>) prems));
  val _ = TTest.check "the note of flipE9: the concept premise, then the others in their order"
    (case prems of
      [p0, \<^Const_>\<open>Trueprop for \<^Const_>\<open>Set.member _ for _ _\<close>\<close>,
        \<^Const_>\<open>Pure.imp for _ _\<close>] => Concept_Reasoner.is_concept_premise \<^theory> p0
    | _ => false);
  val _ = TTest.check
    "zg9: the copy of flipE9 has lost its major premise, which is True there: no elimination rule, not held"
    (null (TTest.classical_rules \<^context> "neg9 ?x = 0") andalso
      not (TTest.has \<^context> "zg9" "(neg9 ?x = 0 \<Longrightarrow> ?P) \<Longrightarrow> ?P") andalso
      TTest.shown \<^context> @{thm flipE9[of_concept "g9 zg9"]} = "(neg9 ?x = 0 \<Longrightarrow> ?P) \<Longrightarrow> ?P");
\<close>

text \<open>not of the shape: two concept premises; none; the premise on a term that is no variable;
  the variable not in the part that the tool matches\<close>

consts mk9 :: "'a \<Rightarrow> 'a g9"
consts neg9k :: "int \<Rightarrow> int"  k9 :: int

lemma two9 [simp]: "g9 G \<Longrightarrow> g9 H \<Longrightarrow> g9.flip G (g9.e H) = g9.e G"
  sorry
lemma none9 [simp]: "g9.flip G (g9.flip G (g9.e G)) = g9.e G"
  sorry
lemma made9 [simp]: "g9 (mk9 a) \<Longrightarrow> g9.flip (mk9 a) (g9.e (mk9 a)) = a"
  sorry
lemma outside9 [simp]: "g9 G \<Longrightarrow> neg9k k9 = k9"
  sorry
lemma outside9' [intro]: "g9 G \<Longrightarrow> g9.e G = y \<Longrightarrow> q9 y"
  sorry

ML_val \<open>
  val _ = TTest.check "none of these is a note" (TTest.note_count \<^context> "g9" = 5);
\<close>

text \<open>of two declarations only the one whose tool matches a part with the variable: dest
  matches the first premise of its own\<close>

lemma both9 [simp, dest]: "g9 G \<Longrightarrow> q9 y \<Longrightarrow> g9.flip G (g9.e G) = g9.e G"
  sorry

ML_val \<open>
  val {sources, ...} = TTest.last_note \<^context> "g9";
  val _ = TTest.check "the note has simp, not dest"
    (TTest.note_count \<^context> "g9" = 6 andalso map TTest.source_text sources = ["simp"]);
\<close>

text \<open>iff\<close>

lemma flip_eq9 [iff]: "g9 G \<Longrightarrow> (g9.flip G x = g9.flip G y) = (x = y)"
  sorry

ML_val \<open>
  val {sources, ...} = TTest.last_note \<^context> "g9";
  val _ = TTest.check "an iff rule is a note with iff"
    (TTest.note_count \<^context> "g9" = 7 andalso map TTest.source_text sources = ["iff"]);
  val _ = TTest.check "simp proves it on the writing of zg9"
    (TTest.by_simp \<^context> "(neg9 a = neg9 b) = (a = b)");
\<close>


section \<open>Where it is seen\<close>

text \<open>an instance declared after the rules gets the copies\<close>

concept_instance zg9': g9 where carrier = "UNIV :: nat set" (transparent)  flip = "neg9'" (transparent)  e = "0" (transparent) by -

ML_val \<open>
  val _ = TTest.check "a later instance gets the copy"
    (TTest.by_simp \<^context> "neg9' (neg9' (y::nat)) = y");
  val _ = TTest.check "declaring the instance makes no note" (TTest.note_count \<^context> "g9" = 7);
\<close>

text \<open>an unnamed context: the rule in its global form, and the copy at the level as well\<close>

consts neg9c :: "int \<Rightarrow> int"

context
  fixes G :: "int g9"
  assumes g: "g9 G"
begin

lemma ctx9 [simp]: "g9.flip G (g9.flip G (g9.flip G (g9.flip G x))) = x"
  sorry

ML_val \<open>
  val {rule, ...} = TTest.last_note \<^context> "g9";
  val _ = TTest.check "a rule of an unnamed context is a note in its global form"
    (TTest.note_count \<^context> "g9" = 8 andalso
      String.isPrefix "g9 ?G \<Longrightarrow>" (TTest.shown \<^context> rule));
  val _ = TTest.check "at the level: its copy at zg9 is a simp rule"
    (not (null (TTest.simp_rules \<^context> "neg9 (neg9 (neg9 (neg9 ?")));
\<close>

end

ML_val \<open>
  val _ = TTest.check "after the context: its copy at zg9 is a simp rule"
    (not (null (TTest.simp_rules \<^context> "neg9 (neg9 (neg9 (neg9 ?")));
\<close>

text \<open>a lemma of a locale and its interpretation make no note, though the rule has the shape\<close>

locale l9 = fixes G :: "int g9" assumes g: "g9 G"

lemma (in l9) loc9 [simp]: "g9 H \<Longrightarrow> g9.flip H (g9.flip H (g9.e H)) = g9.e H"
  sorry

interpretation l9 zg9 sorry

ML_val \<open>
  val _ = TTest.check "a locale's lemma and its interpretation: no note"
    (TTest.note_count \<^context> "g9" = 8);
\<close>


section \<open>Deletions and declarations again\<close>

text \<open>a declaration that the concept has already makes no note\<close>

declare flip3_9 [simp]

ML_val \<open>
  val _ = TTest.check "the same declaration again: no note" (TTest.note_count \<^context> "g9" = 8);
\<close>

text \<open>a deletion in the theory is a note of the rule that it takes back, and reaches the
  copies; an instance declared after it has none\<close>

declare flip_flip9 [simp del]

ML_val \<open>
  val {rule, sources, ...} = TTest.last_note \<^context> "g9";
  val _ = TTest.check "the deletion is a note of the rule"
    (TTest.note_count \<^context> "g9" = 9 andalso map TTest.source_text sources = ["simp del"] andalso
      Thm.eq_thm_prop (rule, #rule (hd (TTest.notes \<^context> "g9"))));
  val _ = TTest.check "the copies are no simp rules"
    (not (TTest.by_simp \<^context> "neg9 (neg9 (y::int)) = y") andalso
      not (TTest.by_simp \<^context> "neg9' (neg9' (y::nat)) = y"));
\<close>

consts neg9b :: "int \<Rightarrow> int"
concept_instance zg9b: g9 where carrier = "UNIV :: int set" (transparent)  flip = "neg9b" (transparent)  e = "1" (transparent) by -

ML_val \<open>
  val _ = TTest.check "an instance after the deletion has no simp copy of the rule"
    (not (TTest.by_simp \<^context> "neg9b (neg9b (y::int)) = y") andalso
      TTest.by_simp \<^context> "neg9b (neg9b (neg9b (y::int))) = neg9b y");
\<close>

text \<open>declared again after the deletion: a note again\<close>

declare flip_flip9 [simp]

ML_val \<open>
  val _ = TTest.check "declared again after the deletion: a note, and the copies come back"
    (TTest.note_count \<^context> "g9" = 10 andalso
      TTest.by_simp \<^context> "neg9 (neg9 (y::int)) = y" andalso
      TTest.by_simp \<^context> "neg9b (neg9b (y::int)) = y");
\<close>

text \<open>a deletion compares as its tool compares: the same statement with other names of
  variables is another rule for simp, so its deletion takes back no note, and the general rule
  and the copies stay\<close>

lemma flip3_9_again: "x \<in> g9.carrier H \<Longrightarrow> g9 H \<Longrightarrow>
    g9.flip H (g9.flip H (g9.flip H x)) = g9.flip H x"
  sorry

ML_val \<open>
  val _ = TTest.check "before: the copies of flip3_9 at zg9 and zg9b are simp rules"
    (not (null (TTest.simp_rules \<^context> "neg9 (neg9 (neg9 ?x)) \<equiv> neg9 ?x")) andalso
      not (null (TTest.simp_rules \<^context> "neg9b (neg9b (neg9b ?x)) \<equiv> neg9b ?x")));
\<close>

declare flip3_9_again [simp del]

ML_val \<open>
  val _ = TTest.check "the deletion of a restatement with other names: no note, the copies stay"
    (TTest.note_count \<^context> "g9" = 10 andalso
      not (null (TTest.simp_rules \<^context> "g9.flip ?G (g9.flip ?G (g9.flip ?G ?x))")) andalso
      not (null (TTest.simp_rules \<^context> "neg9 (neg9 (neg9 ?x)) \<equiv> neg9 ?x")) andalso
      not (null (TTest.simp_rules \<^context> "neg9b (neg9b (neg9b ?x)) \<equiv> neg9b ?x")));
\<close>

text \<open>a deletion of the rule itself, its concept premise second, finds the note with it in front\<close>

declare flip3_9 [simp del]

ML_val \<open>
  val _ = TTest.check "the deletion of flip3_9 reaches its copies, and the general rule goes"
    (TTest.note_count \<^context> "g9" = 11 andalso
      null (TTest.simp_rules \<^context> "g9.flip ?G (g9.flip ?G (g9.flip ?G ?x))") andalso
      null (TTest.simp_rules \<^context> "neg9 (neg9 (neg9 ?x)) \<equiv> neg9 ?x") andalso
      null (TTest.simp_rules \<^context> "neg9b (neg9b (neg9b ?x)) \<equiv> neg9b ?x"));
\<close>

text \<open>a rule of the block: declared again in the theory, no note; deleted in the theory, the
  copies go\<close>

lemma (in g9) blk9 [simp]: "g9.flip \<S> (g9.flip \<S> (g9.e \<S>)) = g9.flip \<S> (g9.e \<S>)"
  sorry

ML \<open>val blk_notes = TTest.note_count \<^context> "g9"\<close>

declare g9.blk9 [simp]

ML_val \<open>
  val _ = TTest.check "a rule of the block declared again in the theory: no note"
    (TTest.note_count \<^context> "g9" = blk_notes);
  val _ = TTest.check "before its deletion: the copy of the rule of the block at zg9 is a simp rule"
    (not (null (TTest.simp_rules \<^context> "neg9 (neg9 0) \<equiv> neg9 0")));
\<close>

declare g9.blk9 [simp del]

ML_val \<open>
  val _ = TTest.check "a deletion in the theory of a rule of the block: a note, and the copy goes"
    (TTest.note_count \<^context> "g9" = blk_notes + 1 andalso
      null (TTest.simp_rules \<^context> "neg9 (neg9 0) \<equiv> neg9 0"));
\<close>

text \<open>an assumption of a header deleted in the theory: the rule that the package adds for it,
  and its copies\<close>

consts good9 :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a p9 = carrier :: "'a set" + point :: 'a
  + assumes ok9: "good9 carrier point"

concept_instance zp9: p9 where carrier = "{0::nat..5}" (transparent)  point = "0" (transparent) sorry

ML_val \<open>
  val _ = TTest.check "before: simp proves the assumption on the writing of zp9"
    (TTest.by_simp \<^context> "good9 {0..5} (0::nat)");
\<close>

declare p9.ok9 [simp del]

ML_val \<open>
  val _ = TTest.check "a deletion in the theory of the assumption of the header reaches its copy"
    (not (TTest.by_simp \<^context> "good9 {0..5} (0::nat)"));
\<close>

section \<open>Deletions by other attributes, and declarations again\<close>

text \<open>an elimination rule deleted by rule del: its copy goes, and an instance declared after it
  has none; declared again, the copies come back.  Its major premise stays at zg9, unlike that
  of flipE9\<close>

lemma flipE9q [elim]: "q9 (g9.flip G x) \<Longrightarrow> g9 G \<Longrightarrow> (g9.flip G x = g9.e G \<Longrightarrow> P) \<Longrightarrow> P"
  sorry

ML_val \<open>
  val _ = TTest.check "before: the copy of flipE9q at zg9 is a classical rule"
    (not (null (TTest.classical_rules \<^context> "neg9 ?x = 0")));
\<close>

declare flipE9q [rule del]

consts neg9e :: "int \<Rightarrow> int"
concept_instance zg9e: g9 where carrier = "UNIV :: int set" (transparent)  flip = "neg9e" (transparent)  e = "2" (transparent) by -

ML_val \<open>
  val ctxt = \<^context>;
  val _ = TTest.check "rule del: the copy at zg9 goes"
    (null (TTest.classical_rules ctxt "neg9 ?x = 0"));
  val _ = TTest.check "rule del: an instance declared after it has no copy"
    (null (TTest.classical_rules ctxt "neg9e ?x = 2"));
\<close>

declare flipE9q [elim]

ML_val \<open>
  val ctxt = \<^context>;
  val _ = TTest.check "elim again after rule del: the copies come back at zg9 and zg9e"
    (not (null (TTest.classical_rules ctxt "neg9 ?x = 0")) andalso
      not (null (TTest.classical_rules ctxt "neg9e ?x = 2")));
\<close>

text \<open>rule del and elim in one command: the rule stays an elimination rule, and so do its
  copies\<close>

declare flipE9q [rule del, elim]

ML_val \<open>
  val _ = TTest.check "rule del, elim in one command: the copy at zg9 stays"
    (not (null (TTest.classical_rules \<^context> "neg9 ?x = 0")));
\<close>

text \<open>iff del takes both halves of the copy; simp after it brings the simp rule back\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val _ = TTest.check "before: the copy of flip_eq9 at zg9 is a simp rule and a classical rule"
    (not (null (TTest.simp_rules ctxt "neg9 ?x = neg9 ?y")) andalso
      not (null (TTest.classical_rules ctxt "neg9 ?x = neg9 ?y")));
\<close>

declare flip_eq9 [iff del]

ML_val \<open>
  val ctxt = \<^context>;
  val _ = TTest.check "iff del: the copy at zg9 is neither a simp rule nor a classical rule"
    (null (TTest.simp_rules ctxt "neg9 ?x = neg9 ?y") andalso
      null (TTest.classical_rules ctxt "neg9 ?x = neg9 ?y"));
\<close>

text \<open>iff del after simp: the latest note of flip_flip9 is simp; iff del takes its copies,
  simp again brings them back, at zg9 and at zg9e, which was declared after all its notes (the
  copies are known by their beginning, without the name of their variable, which is named as
  the last note has it)\<close>

ML \<open>
(*the simp rules that begin with a variable under f twice, as the copies of flip_flip9*)
fun flip_flip ctxt f =
  let val front = f ^ " (" ^ f ^ " ?"
  in filter (String.isPrefix front) (TTest.simp_rules ctxt front) end;
\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val _ = TTest.check "before: the copies of flip_flip9 at zg9 and zg9e are simp rules"
    (not (null (flip_flip ctxt "neg9")) andalso
      not (null (flip_flip ctxt "neg9e")));
\<close>

declare flip_flip9 [iff del]

ML_val \<open>
  val ctxt = \<^context>;
  val _ = TTest.check "iff del after simp: the copies of flip_flip9 go"
    (null (flip_flip ctxt "neg9") andalso
      null (flip_flip ctxt "neg9e"));
\<close>

declare flip_flip9 [simp]

ML_val \<open>
  val ctxt = \<^context>;
  val _ = TTest.check "simp again after iff del: the copies of flip_flip9 come back"
    (not (null (flip_flip ctxt "neg9")) andalso
      not (null (flip_flip ctxt "neg9e")));
\<close>

text \<open>a deletion in the theory of a rule of the block that does not have the shape of a rule
  written in a theory (two concept premises): no shape is asked, its copy goes\<close>

lemma (in g9) two_blk9 [simp]: "g9 H \<Longrightarrow> g9.flip \<S> (g9.flip \<S> (g9.e H)) = g9.e H"
  sorry

ML_val \<open>
  val _ = TTest.check "before: the copy of two_blk9 at zg9 is a simp rule"
    (not (null (TTest.simp_rules \<^context> "neg9 (neg9 (g9.e ?H))")));
\<close>

declare g9.two_blk9 [simp del]

ML_val \<open>
  val _ = TTest.check "its deletion in the theory reaches the copy"
    (null (TTest.simp_rules \<^context> "neg9 (neg9 (g9.e ?H))"));
\<close>

text \<open>added again in the theory: it is a note of g9 already, so it is recorded as it is, and the
  copy comes back; a repetition is no note\<close>

ML \<open>val g9_notes_before_two_blk9 = TTest.note_count \<^context> "g9"\<close>

declare g9.two_blk9 [simp]

ML_val \<open>
  val _ = TTest.check "added again in the theory: one note more, and the copy is back"
    (TTest.note_count \<^context> "g9" = g9_notes_before_two_blk9 + 1 andalso
      not (null (TTest.simp_rules \<^context> "neg9 (neg9 (g9.e ?H))")));
\<close>

declare g9.two_blk9 [simp]

ML_val \<open>
  val _ = TTest.check "the same addition again: no note"
    (TTest.note_count \<^context> "g9" = g9_notes_before_two_blk9 + 1);
\<close>

text \<open>a lemma of the block with two concept premises and no declaration is no note: declared in
  the theory, it gives none, and no copy (3.7)\<close>

lemma (in g9) two_plain9:
  "g9 H \<Longrightarrow> g9.flip \<S> (g9.flip \<S> (g9.flip \<S> (g9.e H))) = g9.flip \<S> (g9.e H)"
  sorry

ML \<open>val g9_notes_before_two_plain9 = TTest.note_count \<^context> "g9"\<close>

declare g9.two_plain9 [simp]

ML_val \<open>
  val _ = TTest.check "a lemma of the block with no declaration, declared in the theory: no note"
    (TTest.note_count \<^context> "g9" = g9_notes_before_two_plain9 andalso
      null (TTest.simp_rules \<^context> "neg9 (neg9 (neg9 (g9.e ?H)))"));
\<close>

text \<open>an extended cong rule written in the theory, its concept premise second\<close>

definition ueq9 :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where "ueq9 x y \<longleftrightarrow> x = y"

lemma ueq9_refl: "ueq9 x x"
  and ueq9_trans [trans]: "ueq9 x y \<Longrightarrow> ueq9 y z \<Longrightarrow> ueq9 x z"
  by (simp_all add: ueq9_def)

declare ueq9_refl [cong "ueq9"]

lemma cong9 [cong "ueq9"]: "ueq9 x x' \<Longrightarrow> g9 G \<Longrightarrow> ueq9 (g9.flip G x) (g9.flip G x')"
  sorry

ML_val \<open>
  val ctxt = \<^context>;
  val {rule, sources, ...} = TTest.last_note ctxt "g9";
  val _ = TTest.check "an extended cong rule of the shape is a note with cong, its concept premise first"
    (map TTest.source_text sources = ["cong ueq9"] andalso
      Concept_Reasoner.is_concept_premise \<^theory> (Thm.major_prem_of rule));
  val congs =
    maps #2 (#extended_congs (Raw_Simplifier.dest_extended (Simplifier.simpset_of ctxt)))
    |> map (TTest.shown ctxt o Thm.transfer' ctxt);
  val _ = TTest.out ("  extended cong rules: " ^ commas congs);
  val _ = TTest.check "its copy at zg9 is an extended cong rule"
    (exists (String.isSubstring "ueq9 (neg9 ?x) (neg9 ?x')") congs);
\<close>

text \<open>an assumption of a header marked simp: a deletion in the theory takes back the note of the
  assumption and the note of the rule that the package adds for it, so the copy at an instance
  under a condition goes; simp again brings it back\<close>

consts goodq9 :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a pq9 = carrier :: "'a set" + point :: 'a
  + assumes okq9 [simp]: "goodq9 carrier point"

concept_instance pqc9: pq9 where carrier = "{0..5::nat}" (transparent)  point = "0" (transparent)
  if c: "(2::nat) < 3"
  sorry

ML_val \<open>
  val _ = TTest.check "before: the copy of okq9 at pqc9 is a simp rule"
    (not (null (TTest.simp_rules \<^context> "goodq9 {0..")));
\<close>

declare pq9.okq9 [simp del]

ML_val \<open>
  val _ = TTest.check "its deletion in the theory reaches the copy at pqc9"
    (null (TTest.simp_rules \<^context> "goodq9 {0.."));
\<close>

declare pq9.okq9 [simp]

ML_val \<open>
  val _ = TTest.check "simp again: the copy at pqc9 comes back"
    (not (null (TTest.simp_rules \<^context> "goodq9 {0..")));
\<close>

section \<open>The mark concept_export written in a theory\<close>

text \<open>a lemma of the shape marked in a theory: a note with the mark, and a copy bound under the
  name at every site, as for a mark in the block\<close>

lemma ex9 [concept_export]: "g9 G \<Longrightarrow> g9.flip G (g9.e G) = g9.e G"
  sorry

ML \<open>
  val _ = TTest.check "a marked lemma of the shape in a theory is a note of g9 with the mark"
    (case TTest.last_note \<^context> "g9" of
      {marked = true, sources = [], rule, ...} =>
        String.isSubstring "g9.flip ?G (g9.e ?G)" (TTest.shown \<^context> rule)
    | _ => false);
  val _ = TTest.check "zg9 has the copy under the name"
    (case try (Proof_Context.get_thms \<^context>) "zg9.ex9" of
      SOME [th] => String.isSubstring "neg9 0 = 0" (TTest.shown \<^context> th)
    | _ => false);
\<close>

text \<open>marked again in a theory: the name is bound once at a site (the later site below has
  one theorem under it)\<close>

declare ex9 [concept_export]

text \<open>a site opened after the marks binds the name too, once\<close>

consts neg9x :: "int \<Rightarrow> int"
concept_instance zg9x: g9 where carrier = "UNIV :: int set" (transparent)  flip = "neg9x" (transparent)  e = "1" (transparent) by -

ML_val \<open>
  val _ = TTest.check "a later instance has the copy under the name, one theorem"
    (case try (Proof_Context.get_thms \<^context>) "zg9x.ex9" of
      SOME [th] => String.isSubstring "neg9x 1 = 1" (TTest.shown \<^context> th)
    | _ => false);
\<close>

text \<open>a lemma of the block marked in a theory: the name of the lemma, its last segment\<close>

lemma (in g9) ex9b: "q9 (g9.flip \<S> (g9.e \<S>))"
  sorry

declare g9.ex9b [concept_export]

ML_val \<open>
  val _ = TTest.check "a lemma of the block marked in a theory: zg9 has the copy under its name"
    (case try (Proof_Context.get_thms \<^context>) "zg9.ex9b" of
      SOME [th] => String.isSubstring "q9 (neg9 0)" (TTest.shown \<^context> th)
    | _ => false);
\<close>

text \<open>a marked rule gets the declarations written with the mark at every site whatever the
  criterion says, as in the block: here the left-hand side of the simp rule has no part of the
  structure\<close>

consts k9d :: "int \<Rightarrow> int"

lemma ex9d [simp, concept_export]: "g9 G \<Longrightarrow> k9d 0 = g9.e G"
  sorry

ML_val \<open>
  val _ = TTest.check "a marked simp rule whose left-hand side has no part of the structure: the copy at zg9 is a simp rule"
    (case try (Proof_Context.get_thms \<^context>) "zg9.ex9d" of
      SOME [_] => member (op =) (TTest.simp_rules \<^context> "k9d") "k9d 0 \<equiv> 0"
    | _ => false);
\<close>

text \<open>a marked rule marked again under another name, and in a fact of two: every name is
  bound, with every theorem, as in the block\<close>

lemmas ex9f [concept_export] = ex9
lemmas ex9fs [concept_export] = ex9 ex9d

ML_val \<open>
  val _ = TTest.check "a marked rule marked again under another name: zg9 has it under that name"
    (case try (Proof_Context.get_thms \<^context>) "zg9.ex9f" of
      SOME [th] => String.isSubstring "neg9 0 = 0" (TTest.shown \<^context> th)
    | _ => false);
  val _ = TTest.check "a marked fact of two, both marked before: zg9 has both, in order"
    (case try (Proof_Context.get_thms \<^context>) "zg9.ex9fs" of
      SOME [th1, th2] =>
        String.isSubstring "neg9 0 = 0" (TTest.shown \<^context> th1) andalso
        String.isSubstring "k9d 0 = 0" (TTest.shown \<^context> th2)
    | _ => false);
\<close>

text \<open>marked again with an addition: the addition is given whatever the criterion says\<close>

consts k9e :: "int \<Rightarrow> int"

lemma ex9e [concept_export]: "g9 G \<Longrightarrow> k9e 0 = g9.e G"
  sorry

declare ex9e [simp, concept_export]

ML_val \<open>
  val _ = TTest.check "marked again with simp: the copy at zg9 is a simp rule, and one theorem"
    (member (op =) (TTest.simp_rules \<^context> "k9e") "k9e 0 \<equiv> 0" andalso
      (case try (Proof_Context.get_thms \<^context>) "zg9.ex9e" of SOME [_] => true | _ => false));
\<close>

text \<open>a rule of the block with an unmarked note, marked in a theory with the declaration again: the
  declaration is given at the site, where the criterion did not give it before\<close>

consts k9h :: 'a

lemma (in g9) ex9h [simp]: "k9h = g9.e \<S>"
  sorry

ML_val \<open>
  val _ = TTest.check "an unmarked rule whose left-hand side has no part of the structure: no simp copy at zg9"
    (not (member (op =) (TTest.simp_rules \<^context> "k9h") "k9h \<equiv> 0"));
\<close>

declare g9.ex9h [simp, concept_export]

ML_val \<open>
  val _ = TTest.check "marked in a theory with simp: zg9 has the copy under the name, a simp rule"
    (member (op =) (TTest.simp_rules \<^context> "k9h") "k9h \<equiv> 0" andalso
      (case try (Proof_Context.get_thms \<^context>) "zg9.ex9h" of SOME [_] => true | _ => false));
\<close>

text \<open>not of the shape, two concept premises: no note, no name\<close>

ML \<open>val g9_notes_before_ex9c = TTest.note_count \<^context> "g9"\<close>

lemma ex9c [concept_export]: "g9 G \<Longrightarrow> g9 H \<Longrightarrow> q9 (g9.e G) \<and> q9 (g9.e H)"
  sorry

ML_val \<open>
  val _ = TTest.check "a marked lemma with two concept premises: no note, no name"
    (TTest.note_count \<^context> "g9" = g9_notes_before_ex9c andalso
      is_none (try (Proof_Context.get_thms \<^context>) "zg9.ex9c"));
\<close>

section \<open>Deletions and declarations again, written in a block\<close>

text \<open>a rule of the theory with its concept premise second is stored as it is when declared in
  a block, where it is no note of the block: its declarations there give the notes that they give
  in the theory (3.3)\<close>

lemma flip4_9 [simp]: "x \<in> g9.carrier G \<Longrightarrow> g9 G \<Longrightarrow>
    g9.flip G (g9.flip G (g9.flip G (g9.flip G x))) = g9.flip G x"
  sorry

ML \<open>
val g9_notes_before_del = TTest.note_count \<^context> "g9";
fun flip4_9_copy ctxt =
  not (null (TTest.simp_rules ctxt "neg9 (neg9 (neg9 (neg9 ?x))) \<equiv> neg9 ?x"));
\<close>

ML_val \<open>
  val _ = TTest.check "before: the copy of flip4_9 at zg9 is a simp rule"
    (flip4_9_copy \<^context>);
\<close>

declare (in g9) flip4_9 [simp del]

ML_val \<open>
  val _ = TTest.check "deleted in the block of g9: one deletion note, and the copy at zg9 goes"
    (TTest.note_count \<^context> "g9" = g9_notes_before_del + 1 andalso
      not (flip4_9_copy \<^context>));
\<close>

declare (in g9) flip4_9 [simp]

ML_val \<open>
  val _ = TTest.check "declared again in the block of g9: one note more, and the copy is back"
    (TTest.note_count \<^context> "g9" = g9_notes_before_del + 2 andalso flip4_9_copy \<^context>);
\<close>

declare (in g9) flip4_9 [simp del, simp]

ML_val \<open>
  val _ = TTest.check "simp del, simp in the block: a deletion note and a note, the copy stays"
    (TTest.note_count \<^context> "g9" = g9_notes_before_del + 4 andalso flip4_9_copy \<^context>);
\<close>

text \<open>an addition with no handler: no note, as in the theory; on a note the mark names, it goes to
  the copies, as on the notes of the block (3.3)\<close>

named_theorems n9

declare (in g9) flip4_9 [n9]

ML_val \<open>
  val _ = TTest.check "an addition with no handler in the block, unmarked: no note"
    (TTest.note_count \<^context> "g9" = g9_notes_before_del + 4);
\<close>

declare (in g9) flip4_9 [concept_export, n9]

ML_val \<open>
  val _ = TTest.check "marked in the block of g9 with n9: zg9 has the copy under the name, in n9"
    (case try (Proof_Context.get_thms \<^context>) "zg9.flip4_9" of
      SOME [th] =>
        exists (fn th' => Thm.eq_thm_prop (th, th'))
          (Named_Theorems.get \<^context> \<^named_theorems>\<open>n9\<close>)
    | _ => false);
\<close>

ML_val \<open>TTest.finish ()\<close>

end
