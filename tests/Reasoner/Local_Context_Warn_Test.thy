theory Local_Context_Warn_Test
  imports Concept.Concept "HOL-Eisbach.Eisbach"
begin

text \<open>A registration that takes no effect in its context does not pass silently: written by the
  user in a proof it is an error, elsewhere a warning (CONCEPT_LOCAL_CONTEXT_WARNING_PLAN.md,
  sections 3, 5 and 6).  Each section is one place where a registration can stand.  The warnings
  are copied to local_context_warn_test.out and counted by section and by text; the errors are
  checked where they come.\<close>

ML \<open>
  val warn_file = Path.append (Resources.master_directory \<^theory>) (Path.basic "local_context_warn_test.out");
  val _ = File.write warn_file "";
  fun section s = File.append warn_file ("== " ^ s ^ "\n");
  (*every warning that names this file goes to the file too, until the count below; the hook
    sees the warnings of the whole session, and those of theories that run beside this one name
    theirs.  The hook is not put back after it: another theory of the session may have replaced
    it since*)
  val counting = Synchronized.var "Local_Context_Warn_Test.counting" true;
  val _ =
    let val pass = ! Private_Output.warning_fn in
      Private_Output.warning_fn := (fn ss =>
        let val text = Protocol_Message.clean_output (implode ss) in
          if Synchronized.value counting andalso
            String.isSubstring "Local_Context_Warn_Test.thy" text
          then File.append warn_file (text ^ "\n")
          else ();
          pass ss
        end)
    end;
  (*the commands of a text on a theory: the messages of the command that fails, if one does*)
  fun isar thy text =
    let
      val trs = Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text;
      fun run [] _ = []
        | run (tr :: trs) st =
            (case Toplevel.command_errors tr st of
              ([], SOME st') => run trs st'
            | (errs, _) => map (Protocol_Message.clean_output o #2 o #1) errs);
    in run trs (Toplevel.make_state (SOME (Context.Theory thy))) end;
  (*a text that fails with the error msg among its messages; they go to the file*)
  fun fails thy name text msg =
    let val errs = isar thy text in
      List.app (fn e => File.append warn_file ("  error of " ^ name ^ ": " ^ e ^ "\n")) errs;
      if member (op =) errs msg then ()
      else error ("local context warning test, " ^ name ^ ": not the error " ^ quote msg)
    end;
\<close>

concept 'a mon = carrier :: "'a set" + one :: 'a + assumes unit: "one \<in> carrier"
axiomatization kc :: "'a \<Rightarrow> 'a mon" and nm :: "'a set \<Rightarrow> 'a mon \<Rightarrow> bool"
  where kc_mon: "mon (kc x)" and nm_mon: "nm N M \<Longrightarrow> mon M"

ML \<open>section "s01" (*theory, block, block assumption: 0*)\<close>
declare kc_mon [concept_intro]
context
begin
declare kc_mon [concept_intro]
end
context fixes x :: nat assumes A [concept_intro]: "mon (kc x)"
begin
end

ML \<open>section "s02" (*bundles defined: 0*)\<close>
bundle bi = kc_mon [concept_intro]
bundle be = nm_mon [concept_extraction]
bundle bd = kc_mon [concept_intro del]

ML \<open>section "s03" (*context includes: 1*)\<close>
context includes bi
begin
end

ML \<open>section "s04" (*lemma includes: 1*)\<close>
lemma includes be shows "True" by simp

ML \<open>section "s05" (*including be, including bd, include be: 3, and no error*)\<close>
lemma "True" including be by simp
lemma "True" including bd by simp
lemma "True" including bi by simp
notepad
begin
  include be
end

ML \<open>section "s06" (*unbundle, open_bundle in the theory: 0*)\<close>
unbundle bi
open_bundle bo = kc_mon [concept_intro]

ML \<open>section "s07" (*declaration in a locale: 1*)\<close>
locale L1 = fixes c :: nat
begin
declare kc_mon [concept_intro]
end

ML \<open>section "s08" (*nested block in the locale: 1*)\<close>
context L1
begin
context
begin
declare kc_mon [concept_intro]
end
end

ML \<open>section "s09" (*reopened, interpreted, interpreted in a proof: 0*)\<close>
context L1
begin
end
interpretation L1 0 .
notepad
begin
  interpret L1 1 .
end

ML \<open>section "s10" (*declaration after the interpretation: 1*)\<close>
context L1
begin
declare kc_mon [concept_intro]
end

ML \<open>section "s11" (*local interpretation, sublocale, interpretation in a locale: 0*)\<close>
context
begin
interpretation L1 2 .
end
locale M1 = fixes d :: nat
sublocale M1 \<subseteq> L1 d .
locale M2 = fixes d :: nat
context M2
begin
interpretation L1 d .
end

ML \<open>section "s12" (*class, class reopened: 2*)\<close>
class cl = fixes cc :: 'a
begin
declare kc_mon [concept_intro]
end
context cl
begin
declare kc_mon [concept_intro]
end

ML \<open>section "s13" (*locale assumptions: 2; A2 needs the level-0 line of on_theory*)\<close>
locale A1 = fixes M :: "nat mon" assumes a1 [concept_intro]: "mon M"
locale A2 = fixes N :: "nat set" and M :: "nat mon" assumes a2 [concept_extraction]: "nm N M \<Longrightarrow> mon M"

ML \<open>section "s14" (*context opening: 1*)\<close>
context L1 opening bi
begin
end

ML \<open>section "s15" (*locale opening: 2*)\<close>
locale N1 = opening bi + fixes w :: nat

ML \<open>section "s16" (*class opening: 4*)\<close>
class cl2 = opening bi + fixes d2 :: 'a

ML \<open>section "s17" (*unbundle inside a locale: 1*)\<close>
context L1
begin
unbundle bi
end

ML \<open>section "s18" (*context includes inside a locale: 1*)\<close>
context L1
begin
context includes bi
begin
end
end

ML \<open>section "s19" (*experiment: 1*)\<close>
experiment
begin
declare kc_mon [concept_intro]
end

ML \<open>section "s20" (*deletion in a locale: 1*)\<close>
locale L9 = fixes c :: nat
begin
declare kc_mon [concept_intro del]
end

ML \<open>section "s21" (*thm with the attribute in a locale: 1*)\<close>
context L9
begin
thm kc_mon [concept_intro]
end

ML \<open>section "s22" (*concept_extraction declared in a locale: 1*)\<close>
locale L10 = fixes c :: nat
begin
declare nm_mon [concept_extraction]
end

ML \<open>section "s23" (*concept_extraction deleted in a locale: 1*)\<close>
context L10
begin
declare nm_mon [concept_extraction del]
end

ML \<open>section "s24" (*class assumption: 1; the reading of a class is outside a proof*)\<close>
class cl3 = fixes f3 :: "'a mon" assumes a3 [concept_extraction]: "nm N f3 \<Longrightarrow> mon f3"

ML \<open>section "s25" (*unbundle in a nested block of a locale: 1*)\<close>
context L1
begin
context
begin
unbundle bi
end
end

ML \<open>section "s26" (*open_bundle in a locale: 1*)\<close>
context L1
begin
open_bundle bo2 = kc_mon [concept_intro]
end

ML \<open>section "s27" (*unbundle in a class: 1*)\<close>
context cl
begin
unbundle bi
end

ML \<open>section "s28" (*interpret in a notepad, of L10 that stores the declaration and the deletion: 2, no error*)\<close>
notepad
begin
  interpret L10 1 .
end

ML \<open>section "s29" (*thm with the attribute in the theory: 0*)\<close>
thm kc_mon [concept_intro]

ML \<open>section "s30" (*including in a lemma inside a locale: 1*)\<close>
context L1
begin
lemma "True" including be by simp
end

ML \<open>section "s31" (*global_interpretation in a block: 0*)\<close>
context
begin
global_interpretation g3: L1 3 .
end

ML \<open>section "s32" (*classes for subclass; the declaration in cq: 1*)\<close>
class cp = fixes cpc :: 'a
class cq = cp + assumes cqa: "cpc = cpc"
begin
declare kc_mon [concept_intro]
end
class cr = cp + assumes cra: "cpc = cpc"

ML \<open>section "s33" (*subclass: 0*)\<close>
subclass (in cr) cq proof qed (fact cra)

ML \<open>section "s34" (*in an instantiation: a declaration, global_interpretation, interpretation: 0*)\<close>
instantiation nat :: cp
begin
definition cpc_nat :: nat where "cpc_nat = 0"
declare kc_mon [concept_intro]
global_interpretation g6: L1 6 .
interpretation i5: L1 5 .
instance ..
end

ML \<open>section "s35" (*interpretation in the block of a concept: 0*)\<close>
context mon
begin
interpretation i7: L1 7 .
end

ML \<open>section "s36" (*the import of a locale that stores declarations: 0*)\<close>
locale M3 = L1 + fixes e :: nat

ML \<open>section "s37" (*the import of a class that stores declarations: 0*)\<close>
class cl6 = cl + fixes f6 :: 'a

ML \<open>section "s38" (*interpret L10 in a theory-level instance proof: 2*)\<close>
class cz = assumes cza: "(undefined :: 'a) = undefined"
instance nat :: cz
proof
  interpret L10 1 .
  show "(undefined :: nat) = undefined" by (rule refl)
qed

ML \<open>section "s39" (*an Eisbach method with a theory-only attribute: 0 where defined, the error where used*)\<close>
method m_ex = (rule nm_mon [concept_extraction])
ML \<open>
  val _ = fails \<^theory> "s39" "lemma \"nm N (M :: nat mon) \<Longrightarrow> mon M\" by m_ex"
    "Cannot declare a concept_extraction rule inside a proof context";
\<close>

ML \<open>section "s40" (*extract_concepts in a locale: 1*)\<close>
locale L11 = fixes c :: nat
begin
declare kc_mon [extract_concepts]
end

ML \<open>section "s41" (*concept_import_simp in a locale: 1*)\<close>
context L11
begin
declare add_0 [concept_import_simp]
end

ML \<open>section "s42" (*extract_concepts through context includes: 1*)\<close>
bundle bx = kc_mon [extract_concepts]
context includes bx
begin
end

ML \<open>section "s43" (*concept_import_simp through context includes: 1*)\<close>
bundle bs = add_0 [concept_import_simp]
context includes bs
begin
end

ML \<open>section "s44" (*extract_concepts in a proof: registers, 0, no error*)\<close>
lemma "mon (kc (0::nat))"
proof -
  have h [extract_concepts]: "mon (kc (0::nat))" by (rule kc_mon)
  show ?thesis by (rule h)
qed

ML \<open>section "s45" (*concept_import_simp in a proof: the errors, 0*)\<close>
ML \<open>
  val _ = fails \<^theory> "s45, added" "lemma True proof - note add_0 [concept_import_simp] show True .. qed"
    "Cannot declare a concept_import_simp rule inside a proof context";
  val _ = fails \<^theory> "s45, deleted" "lemma True proof - note add_0 [concept_import_simp del] show True .. qed"
    "Cannot delete a concept_import_simp rule inside a proof context";
\<close>

ML \<open>section "s46" (*concept_import_simp deleted in a locale: 1 (beyond the plan's list: the deletion text)*)\<close>
context L11
begin
declare add_0 [concept_import_simp del]
end

ML \<open>section "s47" (*a deletion in the block of the concept, and the import's replay in a proof
  (plan 5.4): 0*)\<close>
text \<open>As the tests of pn7 and of use_concept in Import_Test.thy.  The deletion of a rule of the
  concept, in the block of the concept, takes back what the completion made of it at the
  instance mq7, where the import makes no copy; use_concept replays the rules of the concept in
  a proof, where the deletion takes no effect.  The checks after the deletion and after
  use_concept show that each ran.  At mq7 and mqn the completion with their values proves what
  a copy would, with the rule's premise on it: a copy is told by having no premise.\<close>
ML \<open>
  (*concept_fact proves the proposition (as Import_Test.thy's Test.provable)*)
  fun provable ctxt s =
    can (Goal.prove ctxt [] [] (Syntax.read_prop ctxt s)) (fn {context, ...} =>
      Concept_Fact.concept_fact_tac
        {instantiate = false, conditions = false, max_distance = NONE, warn_goal_limit = false}
        context 1);
  fun check name b = if b then () else error ("local context warning test, " ^ name);
  (*the table has the proposition as an entry without premises, as a copy is*)
  fun copied ctxt s =
    let val p = Syntax.read_prop ctxt s in
      Concept_Reasoner.entries_without_premises ctxt
        (#3 (the (Concept_Reasoner.dest_fact (Proof_Context.theory_of ctxt) p)))
      |> exists (fn {rule, ...} => Thm.prop_of rule aconv p)
    end;
\<close>
axiomatization kq :: "'a set \<Rightarrow> 'a mon" where kq_mon: "mon (kq N)"
lemma (in mon) mq_a [concept_intro]: "mon (kq (mon.carrier \<S>))"
  by (rule kq_mon)
lemma (in mon) mq_b [concept_intro]: "mon (kq (insert (mon.one \<S>) (mon.carrier \<S>)))"
  by (rule kq_mon)
concept_instance mq7: mon where carrier = "{0::nat..7}" (transparent)  one = "3" (transparent) by auto
ML \<open>
  val _ = check "s47: no copy of mq_a on the instance mq7"
    (not (copied \<^context> "mon (kq {0::nat..7})"));
  val _ = check "s47: before the deletion, the completion of mq_a with the values of mq7 proves it"
    (provable \<^context> "mon (kq {0::nat..7})");
\<close>
declare (in mon) mq_a [concept_intro del]
ML \<open>
  val _ = check "s47: the deletion of mq_a takes back its completion on mq7"
    (not (provable \<^context> "mon (kq {0::nat..7})"));
\<close>
concept_instance mqn: mon where carrier = "{0::nat..n}" (transparent)  one = "n" (transparent) for n :: nat by auto
lemma True
proof -
  ML_val \<open>
    check "s47: before use_concept, the copy of mq_b is not in the proof"
      (not (copied \<^context> "mon (kq (insert 5 {0::nat..5}))"));
    check "s47: before use_concept, the completion with the values of mqn proves it"
      (provable \<^context> "mon (kq (insert 5 {0::nat..5}))")\<close>
  use_concept "mon (mqn 5)" by concept_fact
  ML_val \<open>
    check "s47: use_concept puts the copy of mq_b into the intro table of the proof"
      (copied \<^context> "mon (kq (insert 5 {0::nat..5}))")\<close>
  show ?thesis ..
qed

ML \<open>section "s48" (*lemma (in L1) with concept_intro: 1*)\<close>
lemma (in L1) kc_L1 [concept_intro]: "mon (kc c)"
  by (rule kc_mon)

ML \<open>section "s49" (*concept_extraction on an assumption of a block: the error, 0*)\<close>
ML \<open>
  val _ = fails \<^theory> "s49"
    ("context fixes N :: \"nat set\" and M :: \"nat mon\" " ^
      "assumes a [concept_extraction]: \"nm N M \<Longrightarrow> mon M\" begin end")
    "Cannot declare a concept_extraction rule inside a proof context";
\<close>

ML \<open>section "s50" (*declaration in an overloading block: 0*)\<close>
consts ovl :: "'a \<Rightarrow> 'a"
overloading ovl_nat \<equiv> "ovl :: nat \<Rightarrow> nat"
begin
definition ovl_nat :: "nat \<Rightarrow> nat" where "ovl_nat n = n"
declare kc_mon [concept_intro]
end

ML \<open>section "s51" (*declaration in the context of an instance: 0*)\<close>
context mq7
begin
declare kc_mon [concept_intro]
end

ML \<open>section "s52" (*interpretation in the theory of L10, which stores registrations that take
  effect only in the theory (s22, s23): 0*)\<close>
interpretation L10 0 .

ML \<open>section "s53" (*declaration in a block that fixes a variable, on the theory: 0*)\<close>
context
  fixes d :: nat
begin
declare kc_mon [concept_intro]
end

ML \<open>section "s54" (*a concept_intro rule about an arbitrary structure in a locale: 1, in
  the words of the registrations that take effect only in the theory
  (CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md 3.1)*)\<close>
concept 'a mon2 = "'a mon" + assumes nz: "carrier \<noteq> {}"
axiomatization q2 :: "'a mon \<Rightarrow> bool" where m2I: "mon M \<Longrightarrow> q2 M \<Longrightarrow> mon2 M"
locale L12 = fixes c :: nat
begin
declare m2I [concept_intro]
end

ML \<open>section "s55" (*the same rule as a concept_extraction rule in a locale: 1*)\<close>
context L12
begin
declare m2I [concept_extraction]
end

ML \<open>section "s56" (*the same rule through include in a proof: 1, no error*)\<close>
bundle bm = m2I [concept_intro]
notepad
begin
  include bm
end

ML \<open>section "s57" (*the same rule in a proof: the errors, 0*)\<close>
ML \<open>
  val _ = fails \<^theory> "s57, concept_intro" "lemma True proof - note m2I [concept_intro] show True .. qed"
    "Cannot declare a concept_intro rule about an arbitrary structure inside a proof context";
  val _ = fails \<^theory> "s57, concept_extraction" "lemma True proof - note m2I [concept_extraction] show True .. qed"
    "Cannot declare a concept_extraction rule inside a proof context";
\<close>

ML \<open>section "s58" (*the same rule in a block that fixes a variable, on the theory: 0*)\<close>
context
  fixes d :: nat
begin
declare m2I [concept_intro]
end

ML \<open>section "s59" (*an entailment that the user registers (30 of
  CONCEPT_DESIGN_B_REASONING.md) in a locale: 1, in the words of the introduction rules about an
  arbitrary structure*)\<close>
concept 'a mon3 = "'a mon" + assumes m3_one: "one \<in> carrier"
axiomatization where m23: "mon2 M \<Longrightarrow> mon3 M"
locale L13 = fixes c :: nat
begin
declare m23 [concept_intro]
end

ML \<open>section "s60" (*the same entailment as a concept_extraction rule in a locale: 1*)\<close>
context L13
begin
declare m23 [concept_extraction]
end

ML \<open>section "s61" (*the same entailment in a class: 1*)\<close>
class cl13 = fixes c13 :: 'a
begin
declare m23 [concept_intro]
end

ML \<open>section "s62" (*the same entailment through include in a proof: 1, no error*)\<close>
bundle bm23 = m23 [concept_intro]
notepad
begin
  include bm23
end

ML \<open>section "s63" (*the same entailment in a proof, and one that the definitions give: the
  errors, 0*)\<close>
ML \<open>
  val _ = fails \<^theory> "s63, concept_intro" "lemma True proof - note m23 [concept_intro] show True .. qed"
    "Cannot declare a concept_intro rule about an arbitrary structure inside a proof context";
  val _ = fails \<^theory> "s63, concept_intro !" "lemma True proof - note m23 [concept_intro !] show True .. qed"
    "Cannot declare a concept_intro rule about an arbitrary structure inside a proof context";
  val _ = fails \<^theory> "s63, concept_extraction" "lemma True proof - note m23 [concept_extraction] show True .. qed"
    "Cannot declare a concept_extraction rule inside a proof context";
\<close>

ML \<open>section "s64" (*a forward-use rule (28 of CONCEPT_DESIGN_B_REASONING.md) as a
  concept_extraction rule in a locale: 1*)\<close>
axiomatization mprod :: "'a mon \<Rightarrow> 'a mon \<Rightarrow> 'a mon"
  where pgm: "mon (mprod M N) \<Longrightarrow> mon M"
locale L14 = fixes c :: nat
begin
declare pgm [concept_extraction]
end

ML \<open>section "s65" (*the same rule as a concept_intro rule in a locale: 1, in the words of an
  ordinary concept_intro rule*)\<close>
context L14
begin
declare pgm [concept_intro]
end

ML \<open>section "s66" (*the same rule in a proof: the errors, the refusal of concept_intro in its
  own second sentence, 0*)\<close>
ML \<open>
  val _ =
    fails \<^theory> "s66, concept_extraction"
      "lemma True proof - note pgm [concept_extraction] show True .. qed"
      "Cannot declare a concept_extraction rule inside a proof context";
  val _ =
    fails \<^theory> "s66, concept_intro"
      "lemma True proof - note pgm [concept_intro] show True .. qed"
      ("A concept_intro rule cannot have a conclusion about an arbitrary \"mon\" structure. " ^
        "The ?M in your \"mon ?M\" must not be a variable");
\<close>

ML \<open>section "s67" (*concept_import_too_general in the theory, in a block, in the block of a
  concept: 0*)\<close>
declare [[concept_import_too_general "kc ?var_X"]]
context
begin
declare [[concept_import_too_general "mon.one (kc ?var_X)"]]
end
context mon
begin
declare [[concept_import_too_general "mon.carrier (kc ?var_X)"]]
end

ML \<open>section "s68" (*added and deleted in a locale: 2*)\<close>
locale L15 = fixes c :: nat
begin
declare [[concept_import_too_general "kc ?bare_var_X"]]
declare [[concept_import_too_general del "kc ?var_X"]]
end

ML \<open>section "s69" (*in a proof: the errors, 0*)\<close>
ML \<open>
  val _ =
    fails \<^theory> "s69, added"
      "lemma True proof - note [[concept_import_too_general \"kc ?var_X\"]] show True .. qed"
      "Cannot declare a concept_import_too_general pattern inside a proof context";
  val _ =
    fails \<^theory> "s69, deleted"
      "lemma True proof - note [[concept_import_too_general del \"kc ?var_X\"]] show True .. qed"
      "Cannot delete a concept_import_too_general pattern inside a proof context";
\<close>

ML \<open>section "s70" (*through context includes: 1 for each declaration that the bundle stores, 2*)\<close>
bundle bt =
  [[concept_import_too_general "kc ?bare_var_Y", concept_import_too_general del "kc ?var_Y"]]
context includes bt
begin
end

ML \<open>section "s71" (*in an Eisbach method: 0 where defined, the error where used*)\<close>
method m_tg = (rule TrueI [concept_import_too_general "kc ?var_X"])
ML \<open>
  val _ = fails \<^theory> "s71" "lemma True by m_tg"
    "Cannot declare a concept_import_too_general pattern inside a proof context";
\<close>

ML \<open>section "end"\<close>

ML \<open>
  val _ = Synchronized.change counting (K false);
  val lines = split_lines (File.read warn_file);
  val counts =
    fold (fn l => fn acc =>
        if String.isPrefix "== " l then (unprefix "== " l, 0) :: acc
        else if String.isSubstring "a local context" l then
          (case acc of (s, n) :: rest => (s, n + 1) :: rest | [] => acc)
        else acc)
      lines [];
  val expected =
    [("s01", 0), ("s02", 0), ("s03", 1), ("s04", 1), ("s05", 3), ("s06", 0), ("s07", 1),
     ("s08", 1), ("s09", 0), ("s10", 1), ("s11", 0), ("s12", 2), ("s13", 2), ("s14", 1),
     ("s15", 2), ("s16", 4), ("s17", 1), ("s18", 1), ("s19", 1), ("s20", 1), ("s21", 1),
     ("s22", 1), ("s23", 1), ("s24", 1),
     ("s25", 1), ("s26", 1), ("s27", 1), ("s28", 2), ("s29", 0), ("s30", 1),
     ("s31", 0), ("s32", 1), ("s33", 0), ("s34", 0), ("s35", 0), ("s36", 0), ("s37", 0),
     ("s38", 2), ("s39", 0), ("s40", 1), ("s41", 1), ("s42", 1), ("s43", 1), ("s44", 0),
     ("s45", 0), ("s46", 1), ("s47", 0), ("s48", 1), ("s49", 0), ("s50", 0), ("s51", 0),
     ("s52", 0), ("s53", 0), ("s54", 1), ("s55", 1), ("s56", 1), ("s57", 0), ("s58", 0),
     ("s59", 1), ("s60", 1), ("s61", 1), ("s62", 1), ("s63", 0), ("s64", 1), ("s65", 1),
     ("s66", 0), ("s67", 0), ("s68", 2), ("s69", 0), ("s70", 2), ("s71", 0)];
  val _ = expected |> List.app (fn (s, n) =>
    (case AList.lookup (op =) counts s of
      SOME m =>
        if m = n then ()
        else error ("local context warning test, " ^ s ^ ": " ^ string_of_int m ^
          " warnings, expected " ^ string_of_int n)
    | NONE => error ("local context warning test: no section " ^ s)));
  (*each warning is one of the four approved texts or one in their form (plan 5.3), with the
    position after "rule", "fact", "structure" or "pattern"*)
  val texts =
    [("A concept_intro rule (line ",
      ") cannot be added to a local context; it takes effect only in the theory and in proofs", 24),
     ("A concept_extraction rule (line ",
      ") cannot be added to a local context; it takes effect only in the theory", 12),
     ("A concept_intro rule about an arbitrary structure (line ",
      ") cannot be added to a local context; it takes effect only in the theory", 5),
     ("A concept_intro rule (line ",
      ") cannot be deleted in a local context; the deletion takes effect only in the theory", 2),
     ("A concept_extraction rule (line ",
      ") cannot be deleted in a local context; the deletion takes effect only in the theory", 3),
     ("An extract_concepts fact (line ",
      ") cannot be added to a local context; it takes effect only in the theory and in proofs", 2),
     ("A concept_import_simp rule (line ",
      ") cannot be added to a local context; it takes effect only in the theory", 2),
     ("A concept_import_simp rule (line ",
      ") cannot be deleted in a local context; the deletion takes effect only in the theory", 1),
     ("A concept_import_too_general pattern (line ",
      ") cannot be added to a local context; it takes effect only in the theory", 2),
     ("A concept_import_too_general pattern (line ",
      ") cannot be deleted in a local context; the deletion takes effect only in the theory", 2)];
  val warned = filter (String.isSubstring "a local context") lines;
  fun is_text (a, b, _) l = String.isPrefix a l andalso String.isSuffix b l;
  val _ = warned |> List.app (fn l =>
    if exists (fn t => is_text t l) texts then ()
    else error ("local context warning test: not an approved text: " ^ l));
  val _ = texts |> List.app (fn t as (a, b, n) =>
    let val m = length (filter (is_text t) warned) in
      if m = n then ()
      else error ("local context warning test: " ^ string_of_int m ^ " times " ^ quote (a ^ "\<dots>" ^ b) ^
        ", expected " ^ string_of_int n)
    end);
\<close>

end
