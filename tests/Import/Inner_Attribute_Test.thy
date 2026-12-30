(*test of the attributes written inside concept_export, which act at the copies
  (ai-artifacts/CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md, its tests 1 to 16; concept B2,
  2026-12-27), and where a copy is too general (ai-artifacts/CONCEPT_DESIGN_E_IMPORT.md, 5)*)
theory Inner_Attribute_Test
  imports Concept.Concept
begin

text \<open>Every case is written to inner_attribute_test.out in this directory; the check at the end
  fails the theory where a case is wrong.  zq exists before each command; zn is declared after
  all of them.  Each rule has a constant of its own, by which its copies are found\<close>

ML \<open>
structure ITest =
struct

val out_path =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "inner_attribute_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);

fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

(*printed with the uncheck phase of Isabelle alone, which contracts abbreviations*)
fun shown_term ctxt t =
  Syntax.unparse_term (Config.put show_types false ctxt)
    (singleton (Proof_Context.standard_term_uncheck ctxt) t)
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of;

fun shown ctxt th = shown_term ctxt (Thm.prop_of th);

fun tags_text th = commas (map (fn (a, b) => a ^ "=" ^ quote b) (Thm.get_tags th));

(*a site by its name without the theory and the constants that its path names*)
fun site ctxt name =
  find_first (fn full =>
      let val base = hd (space_explode " " full)
      in Long_Name.implode (tl (Long_Name.explode base)) = name orelse base = name end)
    (Concept_Import.site_names (Proof_Context.theory_of ctxt));

fun has_const c th = Term.exists_Const (fn (c', _) => Long_Name.base_name c' = c) (Thm.prop_of th);

(*what a site holds of the rule with the constant c in it*)
fun entries ctxt name c =
  (case site ctxt name of
    SOME full =>
      Concept_Import.copies_at (Proof_Context.theory_of ctxt) full |> filter (has_const c o #copy)
  | NONE => []);

(*the copy that a site holds of the rule with c, the only one*)
fun the_copy ctxt name c =
  (case entries ctxt name c of
    [{copy, ...}] => (out ("  the copy at " ^ name ^ ": " ^ shown ctxt copy); copy)
  | es => error ("the_copy " ^ name ^ " " ^ c ^ ": " ^ string_of_int (length es) ^ " entries"));

fun held_count ctxt name c = map (length o #held) (entries ctxt name c);

(*each rule that the simplifier makes of the theorem is a simp rule of the context, up to the
  names of schematic variables; the theorem transferred, as one that a theory has stored has
  only the name of its theory*)
fun is_simp ctxt th =
  let
    val thy = Proof_Context.theory_of ctxt;
    val simps = map (Thm.prop_of o #2) (Simplifier.dest_simps (Simplifier.simpset_of ctxt));
    val rules = Simplifier.mksimps ctxt (Thm.transfer thy th);
  in
    not (null rules) andalso
    forall (fn rule => exists (fn t => Pattern.equiv thy (t, Thm.prop_of rule)) simps) rules
  end;

(*the simp rules of the context with the constant c in them, as they are shown*)
fun simp_rules ctxt c =
  let
    val found =
      Simplifier.dest_simps (Simplifier.simpset_of ctxt) |> map #2 |> filter (has_const c)
      |> map (shown_term ctxt o Term_Subst.zero_var_indexes o Thm.prop_of);
    val _ = out ("  simp rules with " ^ c ^ ": " ^ commas found);
  in found end;

fun is_classical ctxt th =
  exists (fn (th', _) => Thm.eq_thm_prop (th, th')) (Classical.dest_decls ctxt (K true));

fun equiv ctxt (th, th') =
  Pattern.equiv (Proof_Context.theory_of ctxt) (Thm.prop_of th, Thm.prop_of th');

fun sym th = th RS @{thm sym};

(*a fact with attributes written after its name, as "[of_concept \"pm zq\"]"*)
fun get ctxt name text =
  let
    val srcs =
      if text = "" then []
      else
        Parse.read_embedded ctxt (Thy_Header.get_keywords' ctxt) Parse.attribs
          (Input.string text)
        |> map (Attrib.check_src ctxt);
  in the_single (Attrib.eval_thms ctxt [(Facts.named name, srcs)]) end;

fun copy_of ctxt name prop = get ctxt name ("[of_concept " ^ quote prop ^ "]");

(*the theorem of a name*)
fun named ctxt name =
  (case try (Proof_Context.get_thms ctxt) name of
    SOME [th] => (out ("  " ^ name ^ ": " ^ shown ctxt th); SOME th)
  | SOME ths => (out ("  " ^ name ^ ": " ^ string_of_int (length ths) ^ " theorems"); NONE)
  | NONE => (out ("  " ^ name ^ ": no such fact"); NONE));

(*the one theorem of the facts of the theory with this base name whose name begins with the
  segments part after the theory*)
fun named_under ctxt part base =
  Facts.dest_static false [] (Global_Theory.facts_of (Proof_Context.theory_of ctxt))
  |> filter (fn (name, _) =>
      Long_Name.base_name name = base andalso
        String.isPrefix (part ^ ".") (Long_Name.implode (tl (Long_Name.explode name))))
  |> (fn found =>
      (out ("  facts " ^ part ^ " ... " ^ base ^ ": " ^ commas (map #1 found));
       (case found of [(_, [th])] => (out ("    " ^ shown ctxt th); SOME th) | _ => NONE)));

fun case_names th =
  if AList.defined (op =) (Thm.get_tags th) "case_names"
  then (case try Rule_Cases.get th of SOME (cases, _) => map (#1 o #1) cases | NONE => ["?"])
  else [];

fun stored_consumes th = AList.lookup (op =) (Thm.get_tags th) "consumes";

(*the notes of a concept made at a site, of a rule with the constant c in it*)
fun made_notes ctxt concept c =
  let val thy = Proof_Context.theory_of ctxt in
    Concept_Import.notes_of thy (Sign.intern_const thy concept)
    |> filter (fn {rule, origin, ...} => is_some origin andalso has_const c rule)
  end;

fun source_names srcs = map (Long_Name.base_name o #1 o Token.name_of_src) srcs;

(*what the commands of a text say, run in the theory: the first error, without markup*)
fun error_of thy text =
  let
    fun run [] _ = "no error"
      | run (tr :: trs) st =
          (case Toplevel.command_errors tr st of
            ([], SOME st') => run trs st'
          | (errs, _) => cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs));
    val result =
      run (Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text)
        (Toplevel.make_state (SOME (Context.Theory thy)));
    val _ = out ("  " ^ text ^ "\n    " ^ space_implode "\n    " (split_lines result));
  in result end;

(*a theory of these commands on the parents*)
fun theory_of_text name parents text =
  let
    val thy = Theory.begin_theory (name, Position.none) parents;
    fun run [] st = st
      | run (tr :: trs) st =
          (case Toplevel.command_errors tr st of
            ([], SOME st') => run trs st'
          | (errs, _) => error (cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs)));
  in
    Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text
    |> (fn trs => run trs (Toplevel.make_state (SOME (Context.Theory thy))))
    |> Toplevel.theory_of |> Theory.end_theory
  end;

(*the names of the local facts of a context, not those of its theory*)
fun local_facts ctxt =
  Facts.dest_static false [Global_Theory.facts_of (Proof_Context.theory_of ctxt)]
    (Proof_Context.facts_of ctxt)
  |> map #1;

fun all_in label msg parts =
  check label (forall (fn part => String.isSubstring part msg) parts);

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("inner_attribute_test: " ^ commas (rev (! failures))));

end
\<close>

ML_file "../thread_messages.ML"


section \<open>Sites\<close>

concept 'a pm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

axiomatization pa pb pc :: "'a \<Rightarrow> bool"
  and g1 g2 g3 g3b g7 g11 g14 :: "'a \<Rightarrow> 'a"
  and h4 h4b h5 h9 h9r h9s h9e h9f h9v h10 :: "'a \<Rightarrow> bool"
  and u16a u16b u16c u16d u16e :: "'a \<Rightarrow> 'a"

text \<open>zq: its carrier not transparent, so that a premise x \<in> carrier stays x \<in> pm.carrier zq;
  zu: its carrier UNIV and transparent, so that such a premise is pruned\<close>

concept_instance zq: pm
  where carrier = "UNIV :: int set"  mult = "(+)" (transparent)  one = "0" (transparent)
  sorry

concept_instance zu: pm
  where carrier = "UNIV :: int set" (transparent)  mult = "(*)" (transparent)
    one = "1" (transparent)
  sorry

text \<open>a view, and an instance of the concept that has it\<close>

concept 'a pre = carrier :: "'a set" + rel :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + u :: 'a
  + a: "'a pm" where carrier = carrier  mult = rel  one = u

concept_instance zp: pre
  where carrier = "UNIV :: int set"  rel = "max" (transparent)  u = "0" (transparent)
  sorry

text \<open>an instance of pm in another concept, and an instance of that concept\<close>

concept 'a pmh = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

concept_instance (in pmh) sub: pm
  where carrier = H (transparent)  mult = "pmh.mult \<S>" (transparent)
    one = "pmh.one \<S>" (transparent)
  if one_h: "pmh.one \<S> \<in> H"
  for H :: "'a set"
  sorry

concept_instance zh: pmh
  where carrier = "UNIV :: int set"  mult = "min" (transparent)  one = "0" (transparent)
  sorry


section \<open>1, 12, 13: [concept_export [symmetric, simp]]\<close>

lemma (in pm) t1 [concept_export [symmetric, simp]]: "pm.mult \<S> x (pm.one \<S>) = g1 x"
  sorry

lemma (in pm) t1_twin: "pm.mult \<S> x (pm.one \<S>) = g1 x"
  sorry

ML \<open>
val ctxt = \<^context>;
(*at a place: the theorem of the name and the simp rule are the symmetric of the copy that the
  site holds, which is no simp rule; one copy held; the theorem of the name is marked imported*)
fun at_place label site part =
  ITest.check ("1. " ^ label ^ ": the name and the simp rule are the symmetric of the copy")
    (case (ITest.entries ctxt site "g1", ITest.named_under ctxt part "t1") of
      ([{copy, held, ...}], SOME th) =>
        let
          val results =
            [ITest.equiv ctxt (th, ITest.sym copy), ITest.is_simp ctxt th,
             not (ITest.is_simp ctxt copy), length held = 1, Concept_Import.is_imported th];
          val _ =
            ITest.out ("  the copy: " ^ ITest.shown ctxt copy ^
              "; symmetric, simp, copy no simp, one held, imported: " ^
              commas (map Bool.toString results));
        in forall I results end
    | (es, _) => (ITest.out ("  entries: " ^ string_of_int (length es)); false));
val _ = at_place "zq" "zq" "zq";
val _ = at_place "the view" "pre.a" "pre.a";
val _ = at_place "the host's instance" "zp" "zp";
val _ = at_place "the instance in a concept" "pmh.sub" "pmh.sub";
val copy1 = ITest.copy_of ctxt "pm.t1" "pm zq";
val _ = ITest.out ("  pm.t1[of_concept \"pm zq\"]: " ^ ITest.shown ctxt copy1 ^ "; tags " ^
  ITest.tags_text copy1 ^ "; pm.t1: tags " ^ ITest.tags_text @{thm pm.t1});
val _ = ITest.check "1. zq: of_concept gives the plain copy, the one held"
  (ITest.shown ctxt copy1 = "?x + 0 = g1 ?x" andalso
    ITest.equiv ctxt (ITest.the_copy ctxt "zq" "g1", copy1));
val _ = ITest.check "1. pm.t1 unchanged, and no simp rule"
  (Thm.eq_thm_prop (@{thm pm.t1}, @{thm pm.t1_twin}) andalso
    not (ITest.is_simp ctxt @{thm pm.t1}));
\<close>

lemma
  assumes [extract_concepts]: "pm (M :: int pm)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val at_M = ITest.copy_of ctxt "pm.t1" "pm M";
    val _ = ITest.out ("  pm.t1[of_concept \"pm M\"]: " ^ ITest.shown ctxt at_M ^ "; tags " ^
      ITest.tags_text at_M);
    val _ = ITest.check "1. of_concept at zq: the tags of the copy at an assumed pm M"
      (Thm.get_tags at_M = Thm.get_tags copy1);
  \<close>
  show ?thesis ..
qed

lemma True
proof -
  fix H :: "int set"
  use_concept K: "pm (pmh.sub zh H)" sorry
  ML_val \<open>
    val ctxt = \<^context>;
    val copy = ITest.copy_of ctxt "pm.t1" "pm (pmh.sub zh H)";
    val _ = ITest.check "1. use_concept K: K.t1 and the simp rule are the symmetric of the copy"
      (case ITest.named ctxt "K.t1" of
        SOME th =>
          ITest.equiv ctxt (th, ITest.sym copy) andalso ITest.is_simp ctxt th andalso
            not (ITest.is_simp ctxt copy)
      | NONE => false);
  \<close>
  show ?thesis ..
qed

ML \<open>
val ctxt = \<^context>;
val _ = ITest.check "12. the note of the host: the copy as made, the inner list, both flags"
  (case ITest.made_notes ctxt "pre" "g1" of
    [{rule, inner, marked, states, sources, ...}] =>
      (ITest.out ("  the note of pre: " ^ ITest.shown ctxt rule ^ "; inner " ^
         commas (ITest.source_names inner) ^ "; beside " ^ commas (ITest.source_names sources));
       ITest.source_names inner = ["symmetric", "simp"] andalso marked andalso states andalso
       (case try (HOLogic.dest_eq o HOLogic.dest_Trueprop o Thm.concl_of) rule of
         SOME (_, rhs) =>
          (case head_of rhs of Const (c, _) => Long_Name.base_name c = "g1" | _ => false)
       | NONE => false))
  | notes => (ITest.out ("  notes: " ^ string_of_int (length notes)); false));
val _ = ITest.check "12. the host's instance: its own copy with the list applied once"
  (case ITest.named_under ctxt "zp" "t1" of
    SOME th => ITest.equiv ctxt (th, ITest.sym (ITest.the_copy ctxt "zp" "g1"))
  | NONE => false);
\<close>

context zq
begin

text \<open>the names of the lemma are read under the instance first, so t1 and pm.t1 mean zq.t1,
  what the inner list left, and [of_concept _] gives that as it is; the copy is the rule by its
  full name with [of_concept _]\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val named = [@{thm t1}, @{thm pm.t1}, @{thm zq.t1}];
  val in_place = [@{thm t1[of_concept _]}, @{thm pm.t1[of_concept _]}];
  val _ = ITest.out ("  t1, pm.t1, zq.t1 mean " ^
    commas (map (Thm_Name.print o Thm.get_name_hint) named));
  val _ = ITest.out ("  t1: " ^ ITest.shown ctxt @{thm t1} ^ "; pm.t1: " ^
    ITest.shown ctxt @{thm pm.t1} ^ "; t1[of_concept _]: " ^
    ITest.shown ctxt @{thm t1[of_concept _]} ^ "; pm.t1[of_concept _]: " ^
    ITest.shown ctxt @{thm pm.t1[of_concept _]});
  val _ = ITest.check "13. in context zq: t1 and pm.t1 are zq.t1, also with [of_concept _]"
    (forall (fn th => Thm.get_name_hint th = Thm.get_name_hint @{thm zq.t1}) named andalso
      forall (fn th => Thm.eq_thm_prop (th, @{thm zq.t1})) (named @ in_place) andalso
      ITest.equiv ctxt (@{thm zq.t1}, ITest.sym copy1));
  val by_full_name = ITest.get ctxt "Inner_Attribute_Test.pm.t1" "[of_concept _]";
  val _ =
    ITest.out ("  Inner_Attribute_Test.pm.t1[of_concept _]: " ^ ITest.shown ctxt by_full_name);
  val _ = ITest.check "13. in context zq: the rule by its full name, of_concept _: the copy"
    (ITest.equiv ctxt (by_full_name, copy1));
\<close>

end

context pmh.sub
begin

ML_val \<open>
  val ctxt = \<^context>;
  val in_place = @{thm pm.t1[of_concept _]};
  val by_full_name = ITest.get ctxt "Inner_Attribute_Test.pm.t1" "[of_concept _]";
  val _ = ITest.out ("  pm.t1 means " ^ Thm_Name.print (Thm.get_name_hint @{thm pm.t1}) ^
    "; pm.t1[of_concept _]: " ^ ITest.shown ctxt in_place ^
    "; Inner_Attribute_Test.pm.t1[of_concept _]: " ^ ITest.shown ctxt by_full_name);
  val _ = ITest.check
    ("13. in context pmh.sub: pm.t1[of_concept _] is what the list left without the premise " ^
      "of the instance; the rule by its full name: the copy made now")
    (ITest.equiv ctxt (in_place, ITest.sym by_full_name) andalso
      length (Thm.hyps_of in_place) = 1 andalso Thm.nprems_of in_place = 0);
\<close>

end


section \<open>2: [concept_export [simp, symmetric]]\<close>

lemma (in pm) t2 [concept_export [simp, symmetric]]: "pm.mult \<S> x (pm.one \<S>) = g2 x"
  sorry

ML \<open>
val ctxt = \<^context>;
val copy2 = ITest.the_copy ctxt "zq" "g2";
val _ = ITest.check "2. zq: the simp rule is the copy, zq.t2 the symmetric theorem"
  (ITest.is_simp ctxt copy2 andalso not (ITest.is_simp ctxt @{thm zq.t2}) andalso
    ITest.equiv ctxt (@{thm zq.t2}, ITest.sym copy2));
\<close>


section \<open>3: a later command starts from the copy\<close>

lemma (in pm) t3 [concept_export [symmetric]]: "pm.mult \<S> x (pm.one \<S>) = g3 x"
  sorry

declare (in pm) t3 [concept_export [symmetric, simp]]

lemma (in pm) t3b [concept_export [symmetric]]: "pm.mult \<S> x (pm.one \<S>) = g3b x"
  sorry

declare (in pm) t3b [concept_export [simp]]

ML \<open>
val ctxt = \<^context>;
val _ = ITest.check "3. zq: [symmetric, simp] later gives a simp rule that states zq.t3"
  (ITest.is_simp ctxt @{thm zq.t3} andalso
    not (ITest.is_simp ctxt (ITest.the_copy ctxt "zq" "g3")));
val _ = ITest.check "3. zq: [simp] later gives a simp rule that states the copy"
  (ITest.is_simp ctxt (ITest.the_copy ctxt "zq" "g3b") andalso
    not (ITest.is_simp ctxt @{thm zq.t3b}));
val _ = ITest.check "3. zq: one entry each, one copy held"
  (ITest.held_count ctxt "zq" "g3" @ ITest.held_count ctxt "zq" "g3b" = [1, 1]);
\<close>


section \<open>4: tags inside, and a later bracket\<close>

lemma (in pm) t4 [concept_export [case_names a b]]:
  "x \<in> pm.carrier \<S> \<Longrightarrow> (h4 x \<Longrightarrow> P) \<Longrightarrow> (\<not> h4 x \<Longrightarrow> P) \<Longrightarrow> P"
  sorry

declare (in pm) t4 [concept_export [consumes 1, cases set: pm.carrier]]

lemma (in pm) t4b [case_names a b, concept_export]:
  "x \<in> pm.carrier \<S> \<Longrightarrow> (h4b x \<Longrightarrow> P) \<Longrightarrow> (\<not> h4b x \<Longrightarrow> P) \<Longrightarrow> P"
  sorry

declare (in pm) t4b [concept_export [consumes 1, cases set: pm.carrier]]

ML \<open>
(*the cases rule registered for a premise, with the constant c in it, of the place: the rule
  has the term at, a constant or a variable of the proof*)
fun registered label ctxt text c at names =
  ITest.check label
    (case
      Induct.find_casesP ctxt (Syntax.read_prop ctxt text)
      |> filter (ITest.has_const c)
      |> filter (fn rule =>
          Term.exists_subterm (fn Const (a, _) => Long_Name.base_name a = at
            | Free (a, _) => Variable.revert_fixed ctxt a = at | _ => false) (Thm.prop_of rule))
     of
      [rule] =>
        (ITest.out ("  the cases rule: " ^ ITest.shown ctxt rule ^ "; " ^ ITest.tags_text rule);
         Rule_Cases.get_consumes rule = 1 andalso ITest.case_names rule = names)
    | rules => (ITest.out ("  cases rules: " ^ string_of_int (length rules)); false));
fun names_only label th names =
  ITest.check label
    (case th of
      SOME th =>
        (ITest.out ("  tags: " ^ ITest.tags_text th);
         ITest.case_names th = names andalso is_none (ITest.stored_consumes th))
    | NONE => false);
val ctxt = \<^context>;
val _ = registered "4. zq: the rule registered consumes 1, without names" ctxt
  "(x::int) \<in> pm.carrier zq" "h4" "zq" [];
val _ = names_only "4. zq: zq.t4 has the names and no consumes" (ITest.named ctxt "zq.t4")
  ["a", "b"];
val _ = registered "4. zq: with the tags beside, the rule registered has them" ctxt
  "(x::int) \<in> pm.carrier zq" "h4b" "zq" ["a", "b"];
val _ = names_only "4. zq: pm.t4[of_concept \"pm zq\"] has no names and no consumes"
  (SOME (ITest.copy_of ctxt "pm.t4" "pm zq")) [];
\<close>

concept 'a pre4 = carrier :: "'a set" + rel :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + u :: 'a
  + a4: "'a pm" where carrier = carrier  mult = rel  one = u

concept_instance zp4: pre4
  where carrier = "UNIV :: int set"  rel = "min" (transparent)  u = "1" (transparent)
  sorry

ML \<open>
val ctxt = \<^context>;
val _ = registered "4. zp4, the host's instance of a view declared after: consumes 1, no names"
  ctxt "(x::int) \<in> pre4.carrier zp4" "h4" "zp4" [];
val _ = names_only "4. zp4: its name has the names and no consumes"
  (ITest.named_under ctxt "zp4" "t4") ["a", "b"];
\<close>

lemma True
proof -
  fix H :: "int set"
  use_concept K: "pm (pmh.sub zh H)" sorry
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = names_only "4. use_concept K: K.t4 has the names and no consumes"
      (ITest.named ctxt "K.t4") ["a", "b"];
    val _ = registered "4. use_concept K: the rule registered consumes 1, without names" ctxt
      "(x::int) \<in> H" "h4" "H" [];
  \<close>
  show ?thesis ..
qed


section \<open>5: a lemma without attributes, later a list\<close>

lemma (in pm) t5: "x \<in> pm.carrier \<S> \<Longrightarrow> h5 x"
  sorry

declare (in pm) t5 [concept_export [consumes 1]]

lemmas (in pm) t5bar [concept_export [consumes 1]] = t5

ML \<open>
val ctxt = \<^context>;
val _ = ITest.check "5. zq.t5 without the tag, zq.t5bar with it, one entry"
  (case (ITest.named ctxt "zq.t5", ITest.named ctxt "zq.t5bar") of
    (SOME th, SOME bar) =>
      is_none (ITest.stored_consumes th) andalso ITest.stored_consumes bar = SOME "1" andalso
      ITest.held_count ctxt "zq" "h5" = [1]
  | _ => false);
\<close>


section \<open>6: deletions (the table of rule 5)\<close>

text \<open>A concept of its own, with zq6 before each command; zn6 is declared after the deletion in
  each cell, each cell a theory of its own\<close>

concept 'a pm6 = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

axiomatization q1 q2 q3 p9 q9 :: "'a \<Rightarrow> 'a"

concept_instance zq6: pm6
  where carrier = "UNIV :: int set"  mult = "(+)" (transparent)  one = "0" (transparent)
  sorry

lemma (in pm6) d1 [simp, concept_export [symmetric]]: "pm6.mult \<S> x (pm6.one \<S>) = q1 x"
  sorry

lemma (in pm6) d2 [concept_export [simp, symmetric]]: "pm6.mult \<S> x (pm6.one \<S>) = q2 x"
  sorry

lemma (in pm6) d3 [concept_export [symmetric, simp]]: "pm6.mult \<S> x (pm6.one \<S>) = q3 x"
  sorry

ML \<open>
val base6 = \<^theory>;
val zn6 =
  "concept_instance zn6: pm6 where carrier = \"UNIV :: nat set\"  mult = \"(*)\" (transparent)  " ^
  "one = \"1\" (transparent) sorry";
(*the rule that the lemma of column k added at a structure: the copy, or for column 3 its
  symmetric*)
fun added ctxt k prop =
  let val copy = ITest.copy_of ctxt ("pm6.d" ^ string_of_int k) prop
  in if k = 3 then ITest.sym copy else copy end;
fun simpset_warnings ws = filter (String.isSubstring "not in simpset") ws;
(*row r, column k: whether the rule stays at zq6 and at zn6; the warnings of the simplifier where
  they are counted*)
fun cell r k (stays, warned) =
  let
    val d = "d" ^ string_of_int k;
    val label = "6. row " ^ string_of_int r ^ ", column " ^ string_of_int k;
    val text =
      (case r of
        1 => "declare (in pm6) " ^ d ^ " [simp del]\n" ^ zn6
      | 2 => "declare (in pm6) " ^ d ^ " [concept_export [simp del]]\n" ^ zn6
      | 3 => "declare (in pm6) " ^ d ^ " [concept_export [symmetric, simp del]]\n" ^ zn6
      | 4 => "declare zq6." ^ d ^ " [simp del]\n" ^ zn6 ^ "\ndeclare zn6." ^ d ^ " [simp del]"
      | _ => zn6);
    val ((thy, ctxt), warnings) =
      Thread_Messages.warnings (fn () =>
        let
          val thy = ITest.theory_of_text ("Inner_Attribute_Test_6_" ^ string_of_int r ^ "_" ^
            string_of_int k) [base6] text;
          val ctxt0 = Proof_Context.init_global thy;
          (*row 5: simp del: pm6.dk[of_concept _], as the method's modifier declares it*)
          val ctxt =
            if r = 5 then
              fold (fn prop => Simplifier.del_simp (ITest.copy_of ctxt0 ("pm6." ^ d) prop))
                ["pm6 zq6", "pm6 zn6"] ctxt0
            else ctxt0;
        in (thy, ctxt) end);
    val counted = simpset_warnings warnings;
    val ctxt0 = Proof_Context.init_global thy;
    val kept = map (fn prop => ITest.is_simp ctxt (added ctxt0 k prop)) ["pm6 zq6", "pm6 zn6"];
    val _ = ITest.out ("  " ^ label ^ ": " ^ quote text ^ "; the rule stays at zq6, zn6: " ^
      commas (map Bool.toString kept) ^ "; warnings of the simplifier " ^
      string_of_int (length counted));
  in
    ITest.check (label ^ (if stays then ": the rule stays" else ": the rule goes") ^
        " at zq6 and zn6" ^
        (case warned of SOME n => ", " ^ string_of_int n ^ " warning" | NONE => ""))
      (kept = [stays, stays] andalso
        (case warned of SOME n => length counted = n | NONE => true));
    ctxt
  end;
val ctxt_11 = cell 1 1 (false, SOME 0);
val _ = ITest.check "6. row 1, column 1: the lemma is no simp rule either"
  (not (ITest.is_simp ctxt_11 @{thm pm6.d1}));
val _ = cell 1 2 (false, SOME 1);
val _ = cell 1 3 (true, SOME 1);
val ctxt_21 = cell 2 1 (false, NONE);
val _ = ITest.check "6. row 2, column 1: the lemma stays a simp rule"
  (ITest.is_simp ctxt_21 @{thm pm6.d1});
val _ = cell 2 2 (false, NONE);
val _ = cell 2 3 (true, NONE);
val _ = cell 3 1 (true, NONE);
val _ = cell 3 2 (true, NONE);
val _ = cell 3 3 (false, NONE);
val _ = cell 4 1 (true, NONE);
val _ = cell 4 2 (true, NONE);
val _ = cell 4 3 (false, NONE);
val _ = cell 5 1 (false, NONE);
val _ = cell 5 2 (false, NONE);
val _ = cell 5 3 (true, NONE);
\<close>

text \<open>after an equation in between (section 3 item 11): a deletion after a rule attribute reaches
  the reading computed now only, without a word; one without, every reading held; the name at the
  instance reaches the old reading\<close>

axiomatization c0 c1 :: int and pv pf6 :: "'a \<Rightarrow> 'a"

ML \<open>
val eq6 =
  ITest.theory_of_text "Inner_Attribute_Test_6_eq" [\<^theory>]
   ("concept_instance zw: pm6 where carrier = \"UNIV :: int set\" (transparent)  " ^
    "mult = \"(+)\" (transparent)  one = \"c0\" (transparent) sorry\n" ^
    "lemma (in pm6) g6 [concept_export [symmetric, simp]]: " ^
    "\"pm6.mult \<S> x (pm6.one \<S>) = pv x\" sorry\n" ^
    "lemma (in pm6) f6 [concept_export [simp]]: \"pf6 (pm6.mult \<S> x (pm6.one \<S>)) = x\" sorry\n" ^
    "lemma later_eq [concept_import_simp]: \"c0 = c1\" sorry\n");
val _ = ITest.simp_rules (Proof_Context.init_global eq6) "pv";
val (eq6', warnings6) =
  Thread_Messages.warnings (fn () =>
    ITest.theory_of_text "Inner_Attribute_Test_6_eq2" [eq6]
      ("declare (in pm6) g6 [concept_export [symmetric, simp del]]\n" ^
       "declare (in pm6) f6 [concept_export [simp del]]"));
val ctxt_eq = Proof_Context.init_global eq6';
val _ = ITest.check "6. after an equation: [symmetric, simp del] leaves the old rule, no word"
  (case ITest.simp_rules ctxt_eq "pv" of
    [rule] => String.isSubstring "c0" rule andalso null (simpset_warnings warnings6)
  | _ => false);
val _ = ITest.check "6. after an equation: [simp del] reaches both readings"
  (null (ITest.simp_rules ctxt_eq "pf6") andalso ITest.held_count ctxt_eq "zw" "pf6" = [2]);
val eq6'' = ITest.theory_of_text "Inner_Attribute_Test_6_eq3" [eq6'] "declare zw.g6 [simp del]";
val _ = ITest.check "6. after an equation: the name at the instance reaches the old rule"
  (null (ITest.simp_rules (Proof_Context.init_global eq6'') "pv"));
\<close>

text \<open>an inner attribute that reads what the addition declared (rule 5, section 9): the simplified
  of the deletion runs on a simpset with the rule just added, at zq6 and at zn9 alike\<close>

ML \<open>
val pair9 =
  ITest.theory_of_text "Inner_Attribute_Test_6_9" [\<^theory>]
   ("lemma (in pm6) s9 [concept_export [simplified, simp]]: " ^
    "\"p9 (pm6.mult \<S> x (pm6.one \<S>)) = q9 x\" sorry\n" ^
    "declare (in pm6) s9 [concept_export [simplified, simp del]]\n" ^
    "concept_instance zn9: pm6 where carrier = \"UNIV :: nat set\"  " ^
    "mult = \"(*)\" (transparent)  " ^
    "one = \"1\" (transparent) sorry");
val ctxt9 = Proof_Context.init_global pair9;
val _ = ITest.simp_rules ctxt9 "p9";
val _ = ITest.check "6. [simplified, simp] then [simplified, simp del]: it stays at zq6 and zn9"
  (case (ITest.named ctxt9 "zq6.s9", ITest.named ctxt9 "zn9.s9") of
    (SOME th, SOME th') =>
      ITest.shown ctxt9 th = "p9 ?x = q9 ?x" andalso ITest.is_simp ctxt9 th andalso
        ITest.is_simp ctxt9 th'
  | _ => false);
\<close>


section \<open>7: an attribute applied once per copy per context, from the copy\<close>

ML \<open>
structure Count7 =
struct
val calls = Synchronized.var "Count7" ([]: (int * term) list);
fun reset () = Synchronized.change calls (K []);
(*each application: 0 in the theory, else 1 + the level of the context; the proposition*)
fun record context th =
  Synchronized.change calls (cons
    (case context of
      Context.Theory _ => 0
    | Context.Proof ctxt => 1 + Local_Theory.level ctxt, Thm.prop_of th));
fun on prop = Synchronized.value calls |> filter (fn (_, t) => t aconv prop) |> map #1;
fun all () = Synchronized.value calls;
end
\<close>

attribute_setup count7 =
  \<open>Scan.succeed (Thm.rule_attribute [] (fn context => fn th => (Count7.record context th; th)))\<close>
  "counting where it is applied"

ML \<open>Count7.reset ()\<close>

lemma (in pm) t7 [concept_export [count7]]: "pm.mult \<S> x (pm.one \<S>) = g7 x"
  sorry

ML \<open>
val ctxt = \<^context>;
val counts7 = Count7.on (Thm.prop_of (ITest.the_copy ctxt "zq" "g7"));
val _ = ITest.out ("  count7 on the copy at zq, by context: " ^ commas (map string_of_int counts7) ^
  "; applications in all: " ^ string_of_int (length (Count7.all ())));
fun once_each counts = sort int_ord counts = [0, 1, 2];
val _ = ITest.check "7. the lemma's own command: once per context on the copy at zq"
  (once_each counts7);
val _ = ITest.check "7. none on the lemma"
  (null (Count7.on (Thm.prop_of @{thm pm.t7})) andalso
    not (exists (fn (_, t) => Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>pm.mult\<close>) t)
      (Count7.all ())));
val _ = Count7.reset ();
\<close>

declare (in pm) t7 [concept_export [count7]]

ML \<open>
val ctxt = \<^context>;
val counts7' = Count7.on (Thm.prop_of (ITest.the_copy ctxt "zq" "g7"));
val _ =
  ITest.out ("  count7 on the copy at zq, by context: " ^ commas (map string_of_int counts7'));
val _ = ITest.check "7. a later command: once per context on the copy at zq" (once_each counts7');
val _ = Count7.reset ();
\<close>

text \<open>at the concept's own structure variable: the setting of ghom7 of Argument_Test\<close>

concept 'a mon7 = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a grp7 = "'a mon7" + inv :: "'a \<Rightarrow> 'a"
concept ('a, 'b) mhom7 = MA: "'a mon7" + MB: "'b mon7" + f :: "'a \<Rightarrow> 'b"
concept ('a, 'b) ghom7 = "('a, 'b) mhom7" + GA: "'a grp7" where mon7 = MA
  + GB: "'b grp7" where mon7 = MB

axiomatization units7 :: "'a mon7 \<Rightarrow> 'a set" and tag7 tag7h :: "'a set \<Rightarrow> bool"

attribute_setup arg_term_h =
  \<open>Args.term_pattern >> (fn _ => Thm.declaration_attribute (K I))\<close>
  "an attribute with a handler that declares at the concept's own variable"

setup \<open>
  Context.theory_map
    (Concept_Import.add_handler "arg_term_h"
      {needed = K (K true), declare = Concept_Import.apply_attribute, gathered = false,
       part = K (K []), rules = K (K []), matches_own_premise = K (K false),
       known_by = fn _ => fn th => [Thm.full_prop_of th],
       tools = ["arg_term_h"],
       at_own = Concept_Import.Itself, at_sites = true, deletion_where_added = false,
       pruned_on_hold = false})
\<close>

lemma (in ghom7) t7g [arg_term_h "mon7.one (grp7.mon7 (ghom7.GA \<S>))", concept_export [count7]]:
  "tag7 (units7 (grp7.mon7 (ghom7.GA \<S>)))"
  sorry

lemma (in ghom7) t7h [arg_term_h "mon7.one (grp7.mon7 (ghom7.GA \<S>))", concept_export]:
  "tag7h (units7 (grp7.mon7 (ghom7.GA \<S>)))"
  sorry

ML \<open>
val ctxt = \<^context>;
fun own c =
  Concept_Import.copies_at_own \<^theory> \<^type_name>\<open>ghom7\<close> |> filter (ITest.has_const c o #copy);
val renamed =
  Term.map_aterms (fn Const (c, T) =>
      if Long_Name.base_name c = "tag7h" then Const (\<^const_name>\<open>tag7\<close>, T) else Const (c, T)
    | t => t);
val _ = ITest.check "7. at the concept's own variable: no application; the copy as without the list"
  (case (own "tag7", own "tag7h") of
    ([{copy, held, sources}], [{copy = copy', held = held', sources = sources'}]) =>
      (ITest.out ("  the own copy: " ^ ITest.shown ctxt copy);
       null (Count7.all ()) andalso renamed (Thm.prop_of copy') aconv Thm.prop_of copy andalso
       length held = length held' andalso length sources = length sources')
  | (a, b) => (ITest.out ("  own copies: " ^ string_of_int (length a) ^ ", " ^
      string_of_int (length b)); false));
\<close>


section \<open>8: failures\<close>

concept 'a pm8 = carrier :: "'a set" + one :: 'a

axiomatization pb8 :: "'a \<Rightarrow> bool"

ML \<open>
val zn8 =
  "concept_instance zn8: pm8 where carrier = \"UNIV :: int set\" (transparent)  " ^
  "one = \"0\" (transparent) sorry";
val lemma8 = "lemma (in pm8) n_sym [concept_export [symmetric]]: \"pb8 (pm8.one \<S>)\" sorry";
val thy8 = ITest.theory_of_text "Inner_Attribute_Test_8a" [\<^theory>] lemma8;
val _ =
  ITest.all_in "8. symmetric on a non-equation, the lemma first: the instance fails, THM, the line"
    (ITest.error_of thy8 zn8)
    ["exception THM 1 raised", "symmetric: no unifiers",
     "The above error occurred while importing the rule \"pm8.n_sym\"",
     "into the instance \"zn8\""];
val thy8b = ITest.theory_of_text "Inner_Attribute_Test_8b" [\<^theory>] zn8;
val _ = ITest.all_in "8. the instance first: the lemma's command fails with THM and the line"
  (ITest.error_of thy8b lemma8)
  ["exception THM 1 raised", "symmetric: no unifiers",
   "The above error occurred while importing the rule \"pm8.n_sym\"", "into the instance \"zn8\""];
val thy8f =
  ITest.theory_of_text "Inner_Attribute_Test_8f" [\<^theory>]
    "lemma (in pm8) f8 [concept_export [where x = \"w\"]]: \"pb8 (x::'a) \<Longrightarrow> pb8 (pm8.one \<S>)\" sorry";
val msg8f = ITest.error_of thy8f zn8;
val _ = ITest.all_in "8. a free variable in the result: the error of the naming" msg8f
  ["Malformed global fact", "Illegal fixed variable"];
val _ = ITest.check "8. a free variable in the result: no line"
  (not (String.isSubstring "The above error occurred" msg8f));
\<close>

text \<open>where on a variable of a premise that the copy has pruned: an ERROR, and the line\<close>

concept 'a pw8 = carrier :: "'a set" + one :: 'a

concept_instance zw8: pw8 where carrier = "UNIV :: int set" (transparent)  one = "0" (transparent)
  sorry

ML \<open>
val msg8w =
  ITest.error_of \<^theory>
    ("lemma (in pw8) w8 [concept_export [where y = \"0\"]]: " ^
     "\"y \<in> pw8.carrier \<S> \<Longrightarrow> pb8 (pw8.one \<S>)\" sorry");
val _ = ITest.all_in "8. where on a pruned variable: the error and the line" msg8w
  ["No such variable in theorem", "The above error occurred while importing the rule \"pw8.w8\"",
   "into the instance \"zw8\""];
\<close>

text \<open>beside the mark, failing at a copy only: an attribute without a handler and a handler, each
  raising THM on a theorem about int\<close>

ML \<open>
fun on_int th = Term.exists_type (Term.exists_subtype (fn T => T = \<^typ>\<open>int\<close>)) (Thm.prop_of th);
val _ =
  Theory.setup
    (Attrib.setup \<^binding>\<open>thm_boom\<close>
      (Scan.succeed (Thm.declaration_attribute (fn th => fn context =>
        if on_int th then raise THM ("thm_boom", 0, [th]) else context)))
      "raises THM on a theorem about int" #>
     Attrib.setup \<^binding>\<open>thm_boom_h\<close> (Scan.succeed (Thm.declaration_attribute (K I)))
      "its handler raises THM on a theorem about int" #>
     Context.theory_map
      (Concept_Import.add_handler "thm_boom_h"
        {needed = K (K true),
         declare = fn declarations => fn context =>
          (case find_first (on_int o #copy) declarations of
            SOME {copy, ...} => raise THM ("thm_boom_h", 0, [copy])
          | NONE => context),
         gathered = false, part = K (K []), rules = K (K []), matches_own_premise = K (K false),
         known_by = fn _ => fn th => [Thm.full_prop_of th],
         tools = ["thm_boom_h"], at_own = Concept_Import.Nothing,
         at_sites = true, deletion_where_added = false, pruned_on_hold = false}))
\<close>

ML \<open>
val thy8c = ITest.theory_of_text "Inner_Attribute_Test_8c" [\<^theory>] zn8;
val _ = ITest.all_in "8. beside the mark, without a handler: THM and the line"
  (ITest.error_of thy8c "lemma (in pm8) b8 [thm_boom, concept_export]: \"pb8 (pm8.one \<S>)\" sorry")
  ["exception THM 0 raised", "thm_boom",
   "The above error occurred while importing the rule \"pm8.b8\"", "into the instance \"zn8\""];
val _ = ITest.all_in "8. beside the mark, a handler: THM and the line"
  (ITest.error_of thy8c "lemma (in pm8) h8 [thm_boom_h, concept_export]: \"pb8 (pm8.one \<S>)\" sorry")
  ["exception THM 0 raised", "thm_boom_h",
   "The above error occurred while importing the rule \"pm8.h8\"", "into the instance \"zn8\""];
\<close>


section \<open>9: an inner attribute with a handler, judged on the copy\<close>

lemma (in pm) t9 [concept_export [THEN conjunct1, dest]]: "x \<in> pm.carrier \<S> \<Longrightarrow> h9 x \<and> pa x"
  sorry

lemma (in pm) t9r [concept_export [rotated, dest]]: "x \<in> pm.carrier \<S> \<Longrightarrow> pc x \<Longrightarrow> h9r x"
  sorry

lemma (in pm) t9s [concept_export [rotated, dest]]: "pc x \<Longrightarrow> x \<in> pm.carrier \<S> \<Longrightarrow> h9s x"
  sorry

lemma (in pm) t9e [concept_export [consumes 2, elim]]:
  "x \<in> pm.carrier \<S> \<Longrightarrow> pa x \<Longrightarrow> (h9e x \<Longrightarrow> P) \<Longrightarrow> P"
  sorry

lemma (in pm) t9f [consumes 2, concept_export [elim]]:
  "x \<in> pm.carrier \<S> \<Longrightarrow> pa x \<Longrightarrow> (h9f x \<Longrightarrow> P) \<Longrightarrow> P"
  sorry

ML \<open>
val ctxt = \<^context>;
val _ = List.app (fn name => ignore (ITest.named ctxt name))
  ["zu.t9", "zq.t9", "zu.t9r", "zq.t9r", "zu.t9s"];
val _ = ITest.out ("  classical: zu.t9 " ^ Bool.toString (ITest.is_classical ctxt @{thm zu.t9}) ^
  ", zq.t9 " ^ Bool.toString (ITest.is_classical ctxt @{thm zq.t9}) ^ ", zq.t9r " ^
  Bool.toString (ITest.is_classical ctxt @{thm zq.t9r}) ^ "; held at zu of h9: " ^
  commas (map string_of_int (ITest.held_count ctxt "zu" "h9")));
val _ = ITest.check "9. THEN conjunct1, dest, the premise pruned at zu: no dest, held, the name"
  (ITest.held_count ctxt "zu" "h9" = [1] andalso
    Thm.eq_thm_prop (@{thm zu.t9}, ITest.the_copy ctxt "zu" "h9" RS @{thm conjunct1}) andalso
    not (ITest.is_classical ctxt @{thm zu.t9}));
val _ = ITest.check "9. THEN conjunct1, dest, the premise kept at zq: dest on what the list leaves"
  (ITest.is_classical ctxt @{thm zq.t9} andalso
    Thm.eq_thm_prop (@{thm zq.t9}, ITest.the_copy ctxt "zq" "h9" RS @{thm conjunct1}));
val _ = ITest.check "9. rotated, dest, the first premise pruned at zu: no dest"
  (not (ITest.is_classical ctxt @{thm zu.t9r}) andalso
    not (ITest.is_classical ctxt (ITest.the_copy ctxt "zu" "h9r")));
val _ = ITest.check "9. rotated, dest at zq: dest on the rotated copy"
  (ITest.is_classical ctxt @{thm zq.t9r} andalso
    ITest.shown ctxt @{thm zq.t9r} = "\<lbrakk>pc ?x; ?x \<in> pm.carrier zq\<rbrakk> \<Longrightarrow> h9r ?x");
val _ = ITest.check "9. rotated, dest, the second premise pruned at zu: dest on the copy, rotated"
  (ITest.is_classical ctxt @{thm zu.t9s} andalso ITest.shown ctxt @{thm zu.t9s} = "pc ?x \<Longrightarrow> h9s ?x");
val _ = ITest.check "9. [concept_export [consumes 2, elim]] at zu: on hold"
  (not (ITest.is_classical ctxt (ITest.the_copy ctxt "zu" "h9e")) andalso
    ITest.held_count ctxt "zu" "h9e" = [1]);
val _ = ITest.check "9. [consumes 2, concept_export [elim]] at zu: declared"
  (ITest.is_classical ctxt (ITest.the_copy ctxt "zu" "h9f"));
\<close>

text \<open>a view with carrier = UNIV: the dest on hold there is not in the note of the host\<close>

concept 'a prv = rel :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + u :: 'a
  + vu: "'a pm" where carrier = "UNIV"  mult = rel  one = u

lemma (in pm) t9v [concept_export [dest]]: "x \<in> pm.carrier \<S> \<Longrightarrow> h9v x"
  sorry

concept_instance zprv: prv
  where rel = "(+) :: int \<Rightarrow> int \<Rightarrow> int" (transparent)  u = "0" (transparent)
  sorry

ML \<open>
val ctxt = \<^context>;
val _ = ITest.check "9. a view with carrier = UNIV: the note of the host without the dest"
  (case ITest.made_notes ctxt "prv" "h9v" of
    [{inner, marked, ...}] => null inner andalso marked
  | notes => (ITest.out ("  notes: " ^ string_of_int (length notes)); false));
val _ = ITest.check "9. the host's instance declares no dest"
  (case ITest.named_under ctxt "zprv" "t9v" of
    SOME th => not (ITest.is_classical ctxt th)
  | NONE => false);
\<close>

text \<open>trans after a rule attribute: Calculation's test reads the theorem at hand\<close>

concept 'a cr = carrier :: "'a set" + qr :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

axiomatization rq rq2 :: "int \<Rightarrow> int \<Rightarrow> bool"

lemma rq_rot [trans]: "rq b c \<Longrightarrow> rq a b \<Longrightarrow> rq a c"
  sorry

lemma rq2_lin [trans]: "rq2 a b \<Longrightarrow> rq2 b c \<Longrightarrow> rq2 a c"
  sorry

concept_instance zcr: cr where carrier = "UNIV :: int set" (transparent)  qr = rq (transparent)
  sorry

concept_instance zcr2: cr where carrier = "UNIV :: int set" (transparent)  qr = rq2 (transparent)
  sorry

lemma (in cr) tr9 [concept_export [rotated, trans]]:
  "cr.qr \<S> x y \<Longrightarrow> cr.qr \<S> y z \<Longrightarrow> cr.qr \<S> x z"
  sorry

ML \<open>
val ctxt = \<^context>;
fun trans_rules c =
  Calculation.get_trans_rules ctxt |> filter (ITest.has_const c)
  |> map (fn th => (ITest.out ("  trans rule: " ^ ITest.shown ctxt th); th));
val _ = ITest.check "9. [rotated, trans] where Calculation covers the theorem at hand: none added"
  (length (trans_rules "rq") = 1 andalso
    not (exists (fn th => Thm.eq_thm_prop (th, @{thm zcr.tr9})) (trans_rules "rq")));
val _ = ITest.check "9. [rotated, trans] where it covers the copy only: the rotated is added"
  (exists (fn th => Thm.eq_thm_prop (th, @{thm zcr2.tr9})) (trans_rules "rq2"));
\<close>

text \<open>concept_intro after where: judged on the copy, which leaves ?N without value, and declared
  on the theorem at hand, where N is filled\<close>

concept 'a pmi = carrier :: "'a set" + one :: 'a

axiomatization aux9 :: "'a pmi \<Rightarrow> 'a pmi \<Rightarrow> 'a pmi" and dbl9 :: "'a pmi \<Rightarrow> 'a pmi"

concept_instance zqi: pmi where carrier = "UNIV :: int set"  one = "0" (transparent)
  sorry

lemma (in pmi) ci9w [concept_export [where N = "zqi", concept_intro]]:
  "pmi (aux9 \<S> N) \<Longrightarrow> pmi (dbl9 \<S>)"
  sorry

ML \<open>
fun entries_concluding ctxt text =
  let val goal = Syntax.read_prop ctxt text in
    Concept_Reasoner.entries_for ctxt goal
    |> filter (fn {rule, ...} => Thm.concl_of rule aconv goal)
  end;
fun copies_of ctxt text =
  let val prop = Syntax.read_prop ctxt text in
    Concept_Reasoner.entries_without_premises ctxt
      (#3 (the (Concept_Reasoner.dest_fact (Proof_Context.theory_of ctxt) prop)))
    |> filter (fn {rule, ...} => Thm.prop_of rule aconv prop)
  end;
val ctxt = \<^context>;
val _ = ITest.check "9. [where N = zqi, concept_intro]: the theorem at hand registered at zqi, the name filled"
  ((case entries_concluding ctxt "pmi (dbl9 zqi)" of
      [{rule, ...}] => Thm.prop_of rule aconv Thm.prop_of @{thm zqi.ci9w}
    | _ => false) andalso
    ITest.shown ctxt @{thm zqi.ci9w} = "pmi (aux9 zqi zqi) \<Longrightarrow> pmi (dbl9 zqi)");
\<close>

text \<open>concept_intro, then a deletion inside: no entry of the copy at zq; zn, declared after both,
  is tested after its declaration\<close>

concept 'a cb = carrier :: "'a set"

axiomatization wrapcb :: "'a set \<Rightarrow> 'a cb" and c9 :: "'a \<Rightarrow> 'a"

lemma (in pm) ci9 [concept_intro, concept_export]: "cb (wrapcb (c9 ` pm.carrier \<S>))"
  sorry

ML \<open>
val _ = ITest.check "9. concept_intro beside: an entry at zq"
  (not (null (copies_of \<^context> "cb (wrapcb (c9 ` pm.carrier zq))")));
\<close>

declare (in pm) ci9 [concept_export [concept_intro del]]

ML \<open>
val _ = ITest.check "9. then [concept_export [concept_intro del]]: no entry at zq"
  (null (copies_of \<^context> "cb (wrapcb (c9 ` pm.carrier zq))"));
\<close>

text \<open>concept_intro inside: one entry of the copy at zq; zn is tested after its declaration\<close>

axiomatization c9p :: "'a \<Rightarrow> 'a"

lemma (in pm) ci9p [concept_export [concept_intro]]: "cb (wrapcb (c9p ` pm.carrier \<S>))"
  sorry

ML \<open>
val _ = ITest.check "9. [concept_export [concept_intro]]: one entry of the copy at zq"
  (length (copies_of \<^context> "cb (wrapcb (c9p ` pm.carrier zq))") = 1);
\<close>


section \<open>10: a result True is bound\<close>

lemma (in pm) t10 [concept_export [simplified]]:
  "pm.mult \<S> (pm.one \<S>) (pm.one \<S>) = pm.one \<S> \<or> h10 (pm.one \<S>)"
  sorry

ML \<open>
val ctxt = \<^context>;
val _ = ITest.check "10. zq.t10 is True, pm.t10[of_concept \"pm zq\"] the copy"
  (ITest.shown ctxt @{thm zq.t10} = "True" andalso
    ITest.shown ctxt (ITest.copy_of ctxt "pm.t10" "pm zq") = "0 + 0 = 0 \<or> h10 0");
\<close>


section \<open>11: use_concept without a name, and a level of a block\<close>

lemma True
proof -
  fix H :: "int set"
  use_concept "pm (pmh.sub zh H)" sorry
  ML_val \<open>
    val ctxt = \<^context>;
    val copy = ITest.copy_of ctxt "pm.t1" "pm (pmh.sub zh H)";
    val _ = ITest.out ("  local facts: " ^ commas (ITest.local_facts ctxt));
    val _ = ITest.check "11. use_concept without a name: the inner simp is declared, nothing named"
      (ITest.is_simp ctxt (ITest.sym copy) andalso not (ITest.is_simp ctxt copy) andalso
        not (exists (fn name => Long_Name.base_name name = "t1") (ITest.local_facts ctxt)));
  \<close>
  show ?thesis ..
qed

context pm
begin

lemma t11 [concept_export [symmetric, simp]]: "pm.mult \<S> x (pm.one \<S>) = g11 x"
  sorry

ML_val \<open>
  val ctxt = \<^context>;
  val copy = ITest.copy_of ctxt "pm.t11" "pm zq";
  val _ = ITest.check "11. in the block: the simp rule is known, no local fact zq.t11"
    (ITest.is_simp ctxt (ITest.sym copy) andalso not (ITest.is_simp ctxt copy) andalso
      not (exists (String.isSuffix "zq.t11") (ITest.local_facts ctxt)));
\<close>

end


section \<open>14: a merge\<close>

lemma (in pm) t14 [concept_export]: "pm.mult \<S> x (pm.one \<S>) = g14 x"
  sorry

ML \<open>
val base14 = \<^theory>;
val side_a =
  ITest.theory_of_text "Inner_Attribute_Test_A" [base14]
    "declare (in pm) t14 [concept_export [symmetric, simp]]";
val side_b =
  ITest.theory_of_text "Inner_Attribute_Test_B" [base14]
    ("concept_instance zm: pm where carrier = \"UNIV :: nat set\"  mult = \"(+)\" (transparent)  " ^
     "one = \"0\" (transparent) sorry");
val merged = Theory.begin_theory ("Inner_Attribute_Test_C", Position.none) [side_a, side_b];
val ctxt_m = Proof_Context.init_global merged;
val _ = ITest.check "14. the merge: zm as an instance declared after, the simp rule symmetric"
  (let val copy = ITest.the_copy ctxt_m "zm" "g14" in
    ITest.is_simp ctxt_m (ITest.sym copy) andalso not (ITest.is_simp ctxt_m copy) andalso
    (case ITest.named ctxt_m "zm.t14" of SOME th => ITest.equiv ctxt_m (th, copy) | NONE => false)
   end);
\<close>


section \<open>16: the name of a copy, for of_concept and the trigger\<close>

lemma (in pm) u16ta [concept_export [THEN conjunct1]]: "pm.mult \<S> x (pm.one \<S>) = u16a x \<and> pa x"
  sorry

lemma (in pm) u16tb [concept_export [symmetric]]: "pm.mult \<S> x (pm.one \<S>) = u16b x"
  sorry

lemma (in pm) u16tc [concept_export [simp]]: "pm.mult \<S> x (pm.one \<S>) = u16c x"
  sorry

lemma (in pm) u16td [concept_export [consumes 1]]: "x \<in> pm.carrier \<S> \<Longrightarrow> u16d x = x"
  sorry

lemma (in pm) u16foo [concept_export]: "pm.mult \<S> x (pm.one \<S>) = u16e x"
  sorry

lemmas (in pm) u16bar [concept_export [symmetric]] = u16foo

ML \<open>
fun name16 ctxt rule prop =
  Concept_Import.name_of_copy (Proof_Context.theory_of ctxt) rule (Syntax.read_prop ctxt prop);
fun full_name ctxt name = #1 (Thm.get_name_hint (Proof_Context.get_thm ctxt name));
fun no_name label ctxt rule prop =
  ITest.check ("16. " ^ label ^ ": no name of the copy")
    (case name16 ctxt rule prop of
      NONE => true
    | SOME (n, _) => (ITest.out ("  the name: " ^ n); false));
fun the_name label ctxt rule prop name =
  ITest.check ("16. " ^ label ^ ": the name")
    (case name16 ctxt rule prop of
      SOME (n, _) => (ITest.out ("  the name: " ^ n); n = full_name ctxt name)
    | NONE => (ITest.out "  no name"; false));
(*copy_at of the trigger: the copy, with its attribute*)
fun trigger_copy label ctxt rule prop =
  ITest.check ("16. " ^ label ^ ": copy_at gives the copy with its attribute")
    (case
      Concept_Import_Trigger.copy_at ctxt {rule = rule, concept_fact = Syntax.read_prop ctxt prop}
     of
      SOME {copy, attribute = SOME a, ...} =>
        (ITest.out ("  copy_at: " ^ ITest.shown ctxt copy ^ " [" ^ a ^ "]");
         ITest.equiv ctxt (copy, ITest.copy_of ctxt (#1 (Thm.get_name_hint rule)) prop))
    | SOME {copy, attribute = NONE, ...} =>
        (ITest.out ("  copy_at by a name: " ^ ITest.shown ctxt copy); false)
    | NONE => (ITest.out "  copy_at: none"; false));
val ctxt = \<^context>;
val _ = no_name "THEN conjunct1, zq" ctxt @{thm pm.u16ta} "pm zq";
val _ = no_name "symmetric, zq" ctxt @{thm pm.u16tb} "pm zq";
val _ = no_name "simplified, zq" ctxt @{thm pm.t10} "pm zq";
val _ = trigger_copy "THEN conjunct1, zq" ctxt @{thm pm.u16ta} "pm zq";
val _ = trigger_copy "symmetric, zq" ctxt @{thm pm.u16tb} "pm zq";
val _ = trigger_copy "simplified, zq" ctxt @{thm pm.t10} "pm zq";
val _ = the_name "simp, zq" ctxt @{thm pm.u16tc} "pm zq" "zq.u16tc";
val _ = the_name "consumes 1, zq" ctxt @{thm pm.u16td} "pm zq" "zq.u16td";
val _ = the_name "foo [concept_export] and bar [concept_export [symmetric]] = foo, zq"
  ctxt @{thm pm.u16foo} "pm zq" "zq.u16foo";
\<close>

text \<open>the trigger offers the rule at zq, and a use of the copy is recorded\<close>

ML \<open>
val ctxt = \<^context>;
fun pool rules : Sledgehammer_Fact.lazy_fact list =
  rules |> map (fn th =>
    ((fn () => Thm_Name.print (Thm.get_name_hint th),
      (ATP_Problem_Generate.Local, ATP_Problem_Generate.General)), th));
(*whether the trigger offers the copy of the rule called base at the place by of_concept, for
  the goal, from a pool of rules; what it offers is printed*)
fun offers_at ctxt place goal rules base =
  let
    val _ = Concept_Import_Cache.reset ();
    val offered =
      Concept_Import_Trigger.candidates ctxt [Syntax.read_prop ctxt goal] (pool rules)
      |> map (fn {name, ...} => name ());
    val _ = ITest.out ("  offered: " ^ commas offered);
  in
    exists (fn n => String.isSubstring (base ^ "[of_concept") n andalso
      String.isSuffix (" " ^ place ^ "\"]") n) offered
  end;
fun offers label goal rules base =
  ITest.check ("16. " ^ label ^ ", zq: the trigger offers pm." ^ base ^ "[of_concept \"pm zq\"]")
    (offers_at ctxt "zq" goal rules base);
(*a list that leaves the statement as it is: no of_concept form offered at the place*)
fun offers_none label ctxt place goal rules base =
  ITest.check ("16. " ^ label ^ ", " ^ place ^ ": the trigger does not offer pm." ^ base ^
      "[of_concept \"pm " ^ place ^ "\"]")
    (not (offers_at ctxt place goal rules base));
val _ = offers "symmetric" "(y::int) + 0 = u16b y" @{thms pm.u16tb pm.u16tc} "u16tb";
val _ = offers "THEN conjunct1" "(y::int) + 0 = u16a y \<and> pa y" @{thms pm.u16ta} "u16ta";
val _ = offers "simplified" "(0::int) + 0 = 0 \<or> h10 (0::int)" @{thms pm.t10} "t10";
val _ = offers_none "simp" ctxt "zq" "(y::int) + 0 = u16c y" @{thms pm.u16tc} "u16tc";
\<close>

lemma "(y::int) + 0 = u16a y \<and> pa y \<Longrightarrow> True"
  using pm.u16ta[of_concept "pm zq"] by simp

lemma "(y::int) + 0 = u16b y \<Longrightarrow> True"
  using pm.u16tb[of_concept "pm zq"] by simp

lemma "(0::int) + 0 = 0 \<or> h10 (0::int) \<Longrightarrow> True"
  using pm.t10[of_concept "pm zq"] by simp

ML \<open>
fun used label rule =
  ITest.check ("16. " ^ label ^ ", zq: a use of the copy is recorded")
    (Concept_Import_Cache.is_used \<^context>
      {rule = Thm.get_name_hint rule, concept = \<^type_name>\<open>pm\<close>, term = \<^term>\<open>zq\<close>});
val _ = used "THEN conjunct1" @{thm pm.u16ta};
val _ = used "symmetric" @{thm pm.u16tb};
val _ = used "simplified" @{thm pm.t10};
val _ = Concept_Import_Cache.reset ();
\<close>


section \<open>Rule 7: arguments read into tokens inside the list go with the copy\<close>

text \<open>[concept_export [OF mem]] of section 3 item 1, in a concept without views and instances in
  concepts, so that the premise is first in every copy: at zof, and at zof2, declared after\<close>

concept 'a pof = carrier :: "'a set" + one :: 'a

axiomatization ko kt kf kh :: "'a \<Rightarrow> bool"

concept_instance zof: pof where carrier = "UNIV :: int set"  one = "0" (transparent)
  sorry

lemma (in pof) mem_of: "pof.one \<S> \<in> pof.carrier \<S>"
  sorry

lemma (in pof) k_of [concept_export [OF mem_of]]:
  "pof.one \<S> \<in> pof.carrier \<S> \<Longrightarrow> ko (pof.one \<S>)"
  sorry

concept_instance zof2: pof where carrier = "UNIV :: nat set"  one = "1" (transparent)
  sorry

ML \<open>
val ctxt = \<^context>;
fun of_mem label name text =
  ITest.check ("rule 7. " ^ label ^ ": [OF mem_of] inside meets the copy of mem_of there")
    (Option.map (ITest.shown ctxt) (ITest.named ctxt name) = SOME text);
val _ = of_mem "zof" "zof.k_of" "ko 0";
val _ = of_mem "zof2, declared after" "zof2.k_of" "ko 1";
\<close>

text \<open>a fact and a term recorded where the list is applied, a term also by an attribute with a
  handler: at zq, at zp through the note of the host pre, and at zn\<close>

ML \<open>
structure Recorded =
struct
val calls = Synchronized.var "Recorded" ([]: (string * term * term) list);
fun record name th t = Synchronized.change calls (cons (name, Thm.prop_of th, t));
(*what the attribute has recorded on the proposition, each once*)
fun on name prop =
  Synchronized.value calls
  |> map_filter (fn (a, p, t) => if a = name andalso p aconv prop then SOME t else NONE)
  |> distinct (op aconv);
end
\<close>

attribute_setup rec_thm =
  \<open>Attrib.thm >> (fn th' => Thm.declaration_attribute (fn th => fn context =>
    (Recorded.record "rec_thm" th (Thm.prop_of th'); context)))\<close>
  "recording its theorem with the theorem"

attribute_setup rec_term =
  \<open>Args.term_pattern >> (fn t => Thm.declaration_attribute (fn th => fn context =>
    (Recorded.record "rec_term" th t; context)))\<close>
  "recording its term with the theorem"

attribute_setup rec_term_h =
  \<open>Args.term_pattern >> (fn t => Thm.declaration_attribute (fn th => fn context =>
    (Recorded.record "rec_term_h" th t; context)))\<close>
  "recording its term with the theorem, with a handler"

setup \<open>
  Context.theory_map
    (Concept_Import.add_handler "rec_term_h"
      {needed = K (K true), declare = Concept_Import.apply_attribute, gathered = false,
       part = K (K []), rules = K (K []), matches_own_premise = K (K false),
       known_by = fn _ => fn th => [Thm.full_prop_of th],
       tools = ["rec_term_h"],
       at_own = Concept_Import.Itself, at_sites = true, deletion_where_added = false,
       pruned_on_hold = false})
\<close>

lemma (in pm) one_one7: "pm.mult \<S> (pm.one \<S>) (pm.one \<S>) = pm.one \<S>"
  sorry

lemma (in pm) k_f [concept_export [rec_thm one_one7]]: "kf (pm.mult \<S>)"
  sorry

lemma (in pm) k_t [concept_export [rec_term "mult"]]: "kt (pm.mult \<S>)"
  sorry

lemma (in pm) k_h [concept_export [rec_term_h "mult"]]: "kh (pm.mult \<S>)"
  sorry

ML \<open>
(*what each recorder has recorded on the copy at a site, as shown*)
fun recorded7 ctxt site =
  map (fn (attribute, c) =>
      Recorded.on attribute (Thm.prop_of (ITest.the_copy ctxt site c))
      |> map (ITest.shown_term ctxt))
    [("rec_thm", "kf"), ("rec_term", "kt"), ("rec_term_h", "kh")];
fun at_site7 ctxt site expected =
  ITest.check
    ("rule 7. " ^ site ^ ": the fact, the term, the term by the handler, as the site has them")
    (let val found = recorded7 ctxt site in
      ITest.out ("  recorded at " ^ site ^ ": " ^ commas (map (enclose "[" "]" o commas) found));
      found = map single expected
     end);
val ctxt = \<^context>;
val _ = at_site7 ctxt "zq" ["0 + 0 = 0", "(+)", "(+)"];
val _ = at_site7 ctxt "zp" ["max 0 0 = 0", "max", "max"];
(*the inner terms of an attribute in the note of the host, as shown*)
fun inner_terms c attribute =
  (case ITest.made_notes ctxt "pre" c of
    [{inner, ...}] =>
      inner
      |> filter (fn src => Long_Name.base_name (#1 (Token.name_of_src src)) = attribute)
      |> maps (map_filter (fn tok =>
          (case Token.get_value tok of SOME (Token.Term t) => SOME (ITest.shown_term ctxt t)
          | _ => NONE)))
  | notes => ["notes: " ^ string_of_int (length notes)]);
val _ = ITest.check "rule 7. the note of the host: the terms on the host's variable"
  (let val found = [inner_terms "kt" "rec_term", inner_terms "kh" "rec_term_h"] in
    ITest.out ("  in the note of pre: " ^ commas (map (enclose "[" "]" o commas) found));
    found = [["pre.rel ?\<S>"], ["pre.rel ?\<S>"]]
   end);
\<close>


section \<open>A copy that is too general: withheld beside the mark only where the mark is not read\<close>

text \<open>at pmh.sub the carrier is the variable ?H alone, which the shipped pattern of
  concept_import_too_general matches.  A declaration of its own is withheld; one written with the
  mark is made as it is written, beside it and inside it.  use_concept without a name does not
  read the mark: the declaration beside it is judged, the inner one is made\<close>

axiomatization i1 i2 i3 :: "'a \<Rightarrow> 'a"
consts zk :: "nat \<Rightarrow> int pmh"

lemma (in pm) i1_in [simp]: "i1 (mult x x) \<in> carrier"
  sorry

lemma (in pm) i2_in [concept_export [simp]]: "i2 (mult x x) \<in> carrier"
  sorry

lemma (in pm) i3_in [simp, concept_export [intro]]: "i3 (mult x x) \<in> carrier"
  sorry

ML \<open>
fun simp_about ctxt cs =
  Simplifier.dest_simps (Simplifier.simpset_of ctxt)
  |> exists (fn (_, th) => forall (fn c => ITest.has_const c th) cs);
fun intro_about ctxt cs =
  Classical.dest_decls ctxt (K true)
  |> exists (fn (th, _) => forall (fn c => ITest.has_const c th) cs);

val ctxt = \<^context>;
val _ = [("pmh.sub", "sub"), ("zh.sub", "zh")] |> List.app (fn (site, c) =>
  (ITest.check ("too general, " ^ site ^ ": [simp] alone is withheld")
    (not (simp_about ctxt ["i1", "sub", c]));
   ITest.check ("too general, " ^ site ^ ": [concept_export [simp]] is declared and named")
    (simp_about ctxt ["i2", "sub", c] andalso is_some (ITest.named ctxt (site ^ ".i2_in")));
   ITest.check ("too general, " ^ site ^ ": [simp, concept_export [intro]]: both, and named")
    (simp_about ctxt ["i3", "sub", c] andalso intro_about ctxt ["i3", "sub", c] andalso
      is_some (ITest.named ctxt (site ^ ".i3_in")))));
val _ = ITest.check "too general, pmh.sub: the copy withheld has its name"
  (is_some (ITest.named ctxt "pmh.sub.i1_in"));
\<close>

lemma
  fixes n :: nat
  assumes "pmh (zk n)"
  shows True
proof -
  use_concept "pmh (zk n)" by fact
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = ITest.check "too general, use_concept: only the inner declarations"
      (not (simp_about ctxt ["i1", "zk"]) andalso simp_about ctxt ["i2", "zk"] andalso
        not (simp_about ctxt ["i3", "zk"]) andalso intro_about ctxt ["i3", "zk"]);
  \<close>
  show ?thesis ..
qed

lemma
  fixes n :: nat
  assumes "pmh (zk n)"
  shows True
proof -
  use_concept K: "pmh (zk n)" by fact
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = ITest.check "too general, use_concept K: what is written with the mark, and named"
      (not (simp_about ctxt ["i1", "zk"]) andalso simp_about ctxt ["i2", "zk"] andalso
        simp_about ctxt ["i3", "zk"] andalso intro_about ctxt ["i3", "zk"] andalso
        is_some (ITest.named ctxt "K.sub.i2_in") andalso
        is_some (ITest.named ctxt "K.sub.i3_in"));
  \<close>
  show ?thesis ..
qed


section \<open>zn: an instance declared after the commands\<close>

concept_instance zn: pm
  where carrier = "UNIV :: nat set"  mult = "(*)" (transparent)  one = "1" (transparent)
  sorry

ML \<open>
val ctxt = \<^context>;
val _ = ITest.check "1. zn: the name and the simp rule are the symmetric of the copy"
  (let val copy = ITest.the_copy ctxt "zn" "g1" in
    ITest.equiv ctxt (@{thm zn.t1}, ITest.sym copy) andalso ITest.is_simp ctxt @{thm zn.t1} andalso
    not (ITest.is_simp ctxt copy)
   end);
val _ = ITest.check "3. zn: [symmetric, simp] later gives a simp rule that states zn.t3"
  (ITest.is_simp ctxt @{thm zn.t3} andalso
    ITest.equiv ctxt (@{thm zn.t3}, ITest.sym (ITest.the_copy ctxt "zn" "g3")));
val _ = ITest.check "3. zn: [simp] later gives a simp rule that states the copy"
  (ITest.is_simp ctxt (ITest.the_copy ctxt "zn" "g3b") andalso
    not (ITest.is_simp ctxt @{thm zn.t3b}));
val _ = registered "4. zn: the rule registered consumes 1, without names" ctxt
  "(x::nat) \<in> pm.carrier zn" "h4" "zn" [];
val _ = names_only "4. zn: zn.t4 has the names and no consumes" (ITest.named ctxt "zn.t4")
  ["a", "b"];
val _ = ITest.check "5. zn.t5 without the tag, zn.t5bar with it"
  (case (ITest.named ctxt "zn.t5", ITest.named ctxt "zn.t5bar") of
    (SOME th, SOME bar) =>
      is_none (ITest.stored_consumes th) andalso ITest.stored_consumes bar = SOME "1"
  | _ => false);
val counts7n = Count7.on (Thm.prop_of (ITest.the_copy ctxt "zn" "g7"));
val _ =
  ITest.out ("  count7 on the copy at zn, by context: " ^ commas (map string_of_int counts7n));
val _ = ITest.check "7. zn: once per context for each of the two notes"
  (sort int_ord counts7n = [0, 0, 1, 1, 2, 2]);
val _ = ITest.check "9. zn, where the two notes of ci9 come in one call: no entry"
  (null (copies_of ctxt "cb (wrapcb (c9 ` pm.carrier zn))"));
val _ = no_name "THEN conjunct1, zn" ctxt @{thm pm.u16ta} "pm zn";
val _ = no_name "symmetric, zn" ctxt @{thm pm.u16tb} "pm zn";
val _ = no_name "simplified, zn" ctxt @{thm pm.t10} "pm zn";
val _ = trigger_copy "THEN conjunct1, zn" ctxt @{thm pm.u16ta} "pm zn";
val _ = trigger_copy "symmetric, zn" ctxt @{thm pm.u16tb} "pm zn";
val _ = trigger_copy "simplified, zn" ctxt @{thm pm.t10} "pm zn";
val _ = the_name "simp, zn" ctxt @{thm pm.u16tc} "pm zn" "zn.u16tc";
val _ = the_name "consumes 1, zn" ctxt @{thm pm.u16td} "pm zn" "zn.u16td";
val _ = the_name "foo and bar = foo, zn" ctxt @{thm pm.u16foo} "pm zn" "zn.u16foo";
val _ = names_only "4. zn: pm.t4[of_concept \"pm zn\"] has no names and no consumes"
  (SOME (ITest.copy_of ctxt "pm.t4" "pm zn")) [];
val _ = ITest.check "9. zn: [concept_export [concept_intro]]: one entry of the copy"
  (length (copies_of ctxt "cb (wrapcb (c9p ` pm.carrier zn))") = 1);
val _ = at_site7 ctxt "zn" ["1 * 1 = 1", "(*)", "(*)"];
val _ = offers_none "simp" ctxt "zn" "(y::nat) * 1 = u16c y" @{thms pm.u16tc} "u16tc";
\<close>

ML \<open>ITest.finish ()\<close>

end
