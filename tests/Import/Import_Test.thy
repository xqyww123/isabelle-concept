(*test of the import of the rules of a concept (concept E, 2026-12-05)*)
theory Import_Test
  imports Concept.Concept
begin

text \<open>Every case is written to import_test.out in this directory; the check at the end fails
  the theory where a case is wrong.\<close>

ML \<open>
structure Test =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "import_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);

fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

(*printed with the uncheck phase of Isabelle alone, which contracts abbreviations, so that the
  notation of a library does not change what a check reads*)
fun shown_term ctxt t =
  Syntax.unparse_term (Config.put show_types false ctxt)
    (singleton (Proof_Context.standard_term_uncheck ctxt) t)
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of;

fun shown ctxt th = shown_term ctxt (Thm.prop_of th);

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

(*a site by its name without the theory and the constants that its path names, the oldest
  first*)
fun site ctxt name =
  find_first (fn full =>
      let val base = hd (space_explode " " full)
      in Long_Name.implode (tl (Long_Name.explode base)) = name orelse base = name end)
    (Concept_Import.site_names (Proof_Context.theory_of ctxt));

fun copies ctxt name =
  (case site ctxt name of
    SOME full => map (shown ctxt o #copy) (Concept_Import.copies_at (Proof_Context.theory_of ctxt) full)
  | NONE => []);

(*the site has a copy with this text in it*)
fun has ctxt name part = exists (String.isSubstring part) (copies ctxt name);

(*an instance is a site from its declaration, or never*)
fun is_open ctxt name = is_some (site ctxt name);

fun notes ctxt concept =
  let val thy = Proof_Context.theory_of ctxt in
    Concept_Import.notes_of thy (Sign.intern_const thy concept)
  end;

(*the concept has a note made at a site with this text in it*)
fun passed_on ctxt concept part =
  exists (fn {rule, origin, ...}: Concept_Import.note =>
      is_some origin andalso String.isSubstring part (shown ctxt rule)) (notes ctxt concept);

(*the note of a rule that the package adds for an assumption of a header, or one made of it*)
fun is_header ctxt ({rule, origin, ...}: Concept_Import.note) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val original = (case origin of SOME (th, _) => th | NONE => rule);
  in
    (case Concept_Package.dest_fact thy (Thm.major_prem_of original) of
      SOME (C, _, _) =>
        member Thm.eq_thm_prop (Concept_Package.header_rules thy C) original
    | NONE => false)
  end;

(*the simp rules of the context with this text in them, their variables without indexes*)
fun simp_rules ctxt part =
  let
    val found =
      Simplifier.dest_simps (Simplifier.simpset_of ctxt)
      |> map (shown_term ctxt o Term_Subst.zero_var_indexes o Thm.prop_of o #2)
      |> filter (String.isSubstring part);
    val _ = out ("  simp rules with " ^ part ^ ": " ^ commas found);
  in found end;

(*no fact has this name*)
fun unnamed ctxt name = not (can (Proof_Context.get_thms ctxt) name);

(*the site holds a copy with exactly this text, and each rewrite rule that the simplifier makes
  of it is a simp rule of the context: simp_rules does not tell it from a rule of the library
  that prints the same*)
fun simp_copy ctxt name text =
  let
    val simps =
      map (Term_Subst.zero_var_indexes o Thm.prop_of o #2)
        (Simplifier.dest_simps (Simplifier.simpset_of ctxt));
    fun declared copy =
      forall (fn rule =>
          member (op aconv) simps (Term_Subst.zero_var_indexes (Thm.prop_of rule)))
        (Simplifier.mksimps ctxt copy);
    val found =
      (case site ctxt name of
        SOME full =>
          Concept_Import.copies_at (Proof_Context.theory_of ctxt) full
          |> exists (fn {copy, ...} => shown ctxt copy = text andalso declared copy)
      | NONE => false);
    val _ = out ("  " ^ name ^ " has the simp rule " ^ text ^ ": " ^ Bool.toString found);
  in found end;

fun dump ctxt concepts =
  let val thy = Proof_Context.theory_of ctxt in
    out ("sites: " ^ commas (Concept_Import.site_names thy));
    Concept_Import.site_names thy |> List.app (fn name =>
      (out ("site " ^ name);
       Concept_Import.copies_at thy name |> List.app (fn {copy, held, sources} =>
         out ("  copy: " ^ shown ctxt copy ^ "   [" ^
           commas (map (#1 o Token.name_of_src) sources) ^ "]" ^
           (case filter_out (fn th => Thm.eq_thm_prop (th, copy)) held of
             [] => ""
           | others => "   also held: " ^ commas (map (shown ctxt) others))))));
    concepts |> List.app (fn c =>
      (out ("notes of " ^ c ^ ":");
       notes ctxt c |> List.app (fn {rule, sources, through_body, binding, marked, ...} =>
         out ("  " ^ shown ctxt rule ^ "   [" ^
           commas (map (fn src =>
             #1 (Token.name_of_src src) ^
               (if Concept_Import.is_deletion src then " del" else "")) sources) ^ "]" ^
           (if through_body then "   through an instance in a concept" else "") ^
           (case Rule_Cases.get_consumes rule of 0 => "" | n => "   consumes " ^ string_of_int n) ^
           (case binding of
             SOME b => (if marked then "   marked " else "   name ") ^ Binding.print b
           | NONE => "") ^
           "   hint " ^ Thm_Name.print (Thm.get_name_hint rule)))))
  end;

(*the fact of this name is one theorem with this text in it*)
fun fact ctxt name part =
  (case try (Proof_Context.get_thms ctxt) name of
    SOME [th] => (out ("  " ^ name ^ ": " ^ shown ctxt th); String.isSubstring part (shown ctxt th))
  | SOME ths => (out ("  " ^ name ^ ": " ^ string_of_int (length ths) ^ " theorems"); false)
  | NONE => (out ("  " ^ name ^ ": no such fact"); false));

(*the full name of the fact that a name means*)
fun meant ctxt name =
  let val full = #1 (Thm.get_name_hint (Proof_Context.get_thm ctxt name))
  in out ("  " ^ name ^ " means " ^ full); full end;

(*the attribute of this name with these arguments on the fact fails with this text*)
fun fails ctxt (fact, attribute, args) part =
  let
    val src =
      Token.make_src (attribute, Position.none)
        (map (fn arg => Token.make_string (arg, Position.none)) args);
    val result =
      \<^try>\<open>(Attrib.eval_thms ctxt [(Facts.named fact, [src])]; "no error")
        catch ERROR msg => XML.content_of (YXML.parse_body msg)\<close>;
  in out ("  " ^ fact ^ "[" ^ attribute ^ "]: " ^ result); String.isSubstring part result end;

(*the site has exactly this copy*)
fun holds ctxt name text = member (op =) (copies ctxt name) text;

(*the classical rules of the context with this text in them, their variables without
  indexes*)
fun classical_rules ctxt part =
  let
    val found =
      Classical.dest_decls ctxt (K true)
      |> map (shown_term ctxt o Term_Subst.zero_var_indexes o Thm.prop_of o #1)
      |> filter (String.isSubstring part);
    val _ = out ("  classical rules with " ^ part ^ ": " ^ commas found);
  in found end;

fun classical_thms ctxt part =
  Classical.dest_decls ctxt (K true) |> map #1 |> filter (fn th =>
    String.isSubstring part (shown_term ctxt (Term_Subst.zero_var_indexes (Thm.prop_of th))));

(*concept_fact proves the proposition*)
fun provable ctxt text =
  let val prop = Syntax.read_prop ctxt text in
    can (fn () =>
      Goal.prove ctxt [] [] prop (fn {context, ...} =>
        Concept_Fact.concept_fact_tac
          {instantiate = false, conditions = false, max_distance = NONE, warn_goal_limit = false}
          context 1)) ()
  end;

(*the entries without premises that state the proposition.  It relies on this: a copy at an
  instance without conditions, as pp, has no premise, and what the completion stores with the
  values of the fields of the instance has the premise of the rule on it.  A copy at an instance
  with conditions, as pc, has a premise too*)
fun copies_of ctxt text =
  let val prop = Syntax.read_prop ctxt text in
    Concept_Reasoner.entries_without_premises ctxt
      (#3 (the (Concept_Reasoner.dest_fact (Proof_Context.theory_of ctxt) prop)))
    |> filter (fn {rule, ...} => Thm.prop_of rule aconv prop)
  end;

(*the table has the proposition as such an entry*)
val has_copy = not o null oo copies_of;

(*the entries of the intro table with this conclusion*)
fun entries_concluding ctxt text =
  let val goal = Syntax.read_prop ctxt text in
    Concept_Reasoner.entries_for ctxt goal
    |> filter (fn {rule, ...} => Thm.concl_of rule aconv goal)
  end;

(*simp proves the proposition*)
fun by_simp ctxt text =
  let val prop = Syntax.read_prop ctxt text in
    can (fn () =>
      Goal.prove ctxt [] [] prop (fn {context, ...} => asm_full_simp_tac context 1)) ()
  end;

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

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("import_test: " ^ commas (rev (! failures))));

end
\<close>

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
    and one_closed: "one \<in> carrier"
    and l_one: "x \<in> carrier \<Longrightarrow> mult one x = x"
    and r_one: "x \<in> carrier \<Longrightarrow> mult x one = x"

lemma (in monoid) r_one' [simp]:
  "x \<in> monoid.carrier \<S> \<Longrightarrow> monoid.mult \<S> x (monoid.one \<S>) = x"
  sorry
lemma (in monoid) one_in [intro]: "monoid.one \<S> \<in> monoid.carrier \<S>"
  sorry

concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
  + assumes inv_closed: "x \<in> carrier \<Longrightarrow> inv x \<in> carrier"
    and l_inv: "x \<in> carrier \<Longrightarrow> mult (inv x) x = one"

lemma (in group) l_inv' [simp]:
  "x \<in> monoid.carrier (group.monoid \<S>) \<Longrightarrow>
    monoid.mult (group.monoid \<S>) (group.inv \<S> x) x = monoid.one (group.monoid \<S>)"
  sorry

text \<open>an instance declared after the rules: the rules of monoid are imported at it\<close>

concept_instance zint: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

text \<open>an instance of group: the notes of monoid under the view of the major parent, and those
  of group\<close>

concept_instance zg: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  by (auto simp: algebra_simps)

text \<open>a rule that comes after the instances reaches them in the same command\<close>

lemma (in monoid) l_one' [simp]:
  "x \<in> monoid.carrier \<S> \<Longrightarrow> monoid.mult \<S> (monoid.one \<S>) x = x"
  sorry

ML \<open>
val _ = Test.check "zint: r_one" (Test.has \<^context> "zint" "?x + 0 = ?x");
val _ = Test.check "zint: l_one, added later" (Test.has \<^context> "zint" "0 + ?x = ?x");
val _ = Test.check "zint: one_in becomes True, a trivial copy, which zint does not hold"
  (not (Test.holds \<^context> "zint" "True"));
val _ = Test.check "zg: r_one under the view" (Test.has \<^context> "zg" "?x + 0 = ?x");
val _ = Test.check "zg: l_inv" (Test.has \<^context> "zg" "- ?x + ?x = 0");
\<close>


section \<open>A view; a deletion\<close>

text \<open>the copies of a view are notes of the concept that has it, and reach the instances of
  that concept; a deletion follows them, and deletes the one rule\<close>

concept 'a order = carrier :: "'a set" + le :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes refl: "x \<in> carrier \<Longrightarrow> le x x"

lemma (in order) le_refl [simp]: "x \<in> order.carrier \<S> \<Longrightarrow> order.le \<S> x x"
  sorry
lemma (in order) le_both [simp]:
  "x \<in> order.carrier \<S> \<Longrightarrow> y \<in> order.carrier \<S> \<Longrightarrow>
    (order.le \<S> x y \<and> order.le \<S> y x) = (x = y)"
  sorry

concept 'a preorder = carrier :: "'a set" + rel :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + a: "'a order" where carrier = carrier  le = rel

concept_instance natle: preorder
  where carrier = "UNIV :: nat set" (transparent)  rel = "(\<le>)" (transparent)
  by simp

ML \<open>
val _ = Test.check "the view is a site" (Test.is_open \<^context> "preorder.a");
val _ = Test.check "the view: le_refl" (Test.has \<^context> "preorder.a" "preorder.rel ?\<S> ?x ?x");
val _ = Test.check "natle: le_refl through the view" (Test.has \<^context> "natle" "?x \<le> ?x");
val _ = Test.check "natle: le_both through the view"
  (Test.has \<^context> "natle" "(?x \<le> ?y \<and> ?y \<le> ?x) = (?x = ?y)");
val _ = Test.check "before the deletion: both are simp rules"
  (Test.simp_copy \<^context> "natle" "?x \<le> ?x" andalso
   length (Test.simp_rules \<^context> "?x \<le> ?y \<and> ?y \<le> ?x") = 1);
\<close>

declare (in order) le_both [simp del]

ML \<open>
val _ = Test.check "preorder: two notes and the note of the deletion"
  (length (Test.notes \<^context> "preorder") = 3);
val _ = Test.check "after the deletion: le_refl is a simp rule still"
  (Test.simp_copy \<^context> "natle" "?x \<le> ?x");
val _ = Test.check "after the deletion: le_both is none"
  (null (Test.simp_rules \<^context> "?x \<le> ?y \<and> ?y \<le> ?x"));
val preorder_notes = length (Test.notes \<^context> "preorder");
val natle_copies = length (Test.copies \<^context> "natle");
\<close>

text \<open>a rule whose only declaration has no handler gets no copy, and the view makes no note
  of it\<close>

named_theorems no_handler

lemma (in order) le_trans [no_handler]:
  "order.le \<S> x y \<Longrightarrow> order.le \<S> y z \<Longrightarrow> order.le \<S> x z"
  sorry

ML \<open>
val _ = Test.check "a declaration without a handler: no note of the host, nothing held"
  (length (Test.notes \<^context> "preorder") = preorder_notes andalso
    length (Test.copies \<^context> "natle") = natle_copies andalso
    length (Test.notes \<^context> "order") = 4);
\<close>

text \<open>the same for a rule whose copy the view has made a note of before: the view gives the
  host only the deletions of a note that gets no copy\<close>

declare (in order) le_refl [no_handler]

ML \<open>
val _ = Test.check "a declaration without a handler of a rule hosted before: no note of the host"
  (length (Test.notes \<^context> "preorder") = preorder_notes andalso
    length (Test.notes \<^context> "order") = 5);
\<close>

text \<open>an instance declared after the deletion: its site takes the addition and its deletion in
  one call, and the deletion stays; its condition puts its copies under a premise of their
  own\<close>

concept_instance natc: preorder
  where carrier = "UNIV :: nat set" (transparent)  rel = "(\<le>)" (transparent)
  if p: "(2::nat) < 3"
  by simp

ML \<open>
val _ = Test.check "natc: of an addition and its deletion in one call the deletion stays"
  (case Test.simp_rules \<^context> "concept natc" of
    [rule] => not (String.isSubstring "\<and>" rule)
  | _ => false);
val _ = Test.check "natc: the addition came in that call"
  (Test.holds \<^context> "natc" "concept natc \<Longrightarrow> (?x \<le> ?y \<and> ?y \<le> ?x) = (?x = ?y)");
val _ = Test.check "natc: le_refl"
  (Test.holds \<^context> "natc" "concept natc \<Longrightarrow> ?x \<le> ?x");
\<close>


section \<open>Instances with parameters and with conditions\<close>

text \<open>an instance with a parameter is a site from its declaration\<close>

concept_instance shifted: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "\<lambda>x y. x + y - n" (transparent)  one = "n" (transparent)
  for n :: int
  by auto

ML \<open>
val _ = Test.check "shifted: opened" (Test.is_open \<^context> "shifted");
val _ = Test.check "shifted: r_one" (Test.has \<^context> "shifted" "?x + ?n - ?n = ?x");
\<close>

text \<open>a condition and no parameter, the constant of one type: opened at the declaration, the
  copies under the premise concept\<close>

concept_instance cnd: monoid
  where carrier = "UNIV :: nat set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  if p: "(2::nat) < 3"
  by auto

ML \<open>
val _ = Test.check "cnd: opened at its declaration" (Test.is_open \<^context> "cnd");
val _ = Test.check "cnd: r_one under its premise"
  (Test.holds \<^context> "cnd" "concept cnd \<Longrightarrow> ?x + 0 = ?x");
\<close>

text \<open>a condition, the constant of every type: opened at the declaration too\<close>

concept_instance fin: "'a set monoid"
  where carrier = "UNIV" (transparent)  mult = "(\<union>)" (transparent)  one = "{}" (transparent)
  if f: "finite (UNIV :: 'a set)"
  by auto

ML \<open>
val _ = Test.check "fin: opened at its declaration" (Test.is_open \<^context> "fin");
\<close>


section \<open>An instance in a concept\<close>

text \<open>opened at its declaration.  The copy of one_in, about an arbitrary set, is too general: it
  is not declared and makes no note of the concept, and it has its name.  use_concept at a fixed
  set declares it\<close>

concept_instance (in monoid) sub: monoid
  where carrier = H (transparent)  mult = "monoid.mult \<S>" (transparent)  one = "monoid.one \<S>" (transparent)
  if closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult \<S> x y \<in> H"
    and one_in: "monoid.one \<S> \<in> H" and sub: "H \<subseteq> monoid.carrier \<S>"
  for H :: "'a set"
  sorry

ML \<open>
val _ = Test.check "monoid.sub: opened" (Test.is_open \<^context> "monoid.sub");
val _ = Test.check "monoid.sub: one_in is not declared"
  (null (Test.classical_rules \<^context> "concept (monoid.sub ?S ?H) \<Longrightarrow> monoid.one ?S \<in> ?H"));
val _ = Test.check "monoid.sub: and has its name"
  (Test.fact \<^context> "monoid.sub.monoid.one_in"
    "concept (monoid.sub ?S ?H) \<Longrightarrow> monoid.one ?S \<in> ?H");
val _ = Test.check "monoid: no note of one_in at sub"
  (not (Test.passed_on \<^context> "monoid" "monoid.one ?S \<in> ?H"));
val _ = Test.check "zint: one_in at sub is not declared, as monoid has no note of it"
  (not (Test.has \<^context> "zint" "concept (monoid.sub zint ?H) \<Longrightarrow> 0 \<in> ?H"));
\<close>

lemma
  fixes M :: "'a monoid" and A :: "'a set"
  assumes sub [extract_concepts]: "concept (monoid.sub M A)"
  shows "monoid.one M \<in> A"
proof -
  ML_val \<open>
    val _ = Test.check "a fixed set: no intro rule for the unit"
      (null (Test.classical_rules \<^context> "monoid.one M \<in> A"));
  \<close>
  use_concept "monoid (monoid.sub M A)" by concept_fact
  ML_val \<open>
    val _ = Test.check "a fixed set: use_concept declares one_in"
      (not (null (Test.classical_rules \<^context> "monoid.one M \<in> A")));
  \<close>
  show ?thesis by blast
qed

text \<open>an instance in a concept whose copies say only what the rules of the concept say on the
  structure of the block, where the concept holds: it holds no copy and makes no note\<close>

concept_instance (in order) dual: order
  where carrier = "order.carrier \<S>" (transparent)  le = "\<lambda>x y. order.le \<S> y x" (transparent)
  sorry

ML \<open>
val _ = Test.check "order.dual: no copy and no note"
  (Test.is_open \<^context> "order.dual" andalso null (Test.copies \<^context> "order.dual") andalso
    not (exists (fn {rule, ...} => String.isSubstring "order.dual" (Test.shown \<^context> rule))
      (Test.notes \<^context> "order")));
\<close>



section \<open>Named copies\<close>

text \<open>a rule marked by concept_export has a copy by a name at every site, also where the
  handlers want none; the segment of the concept may be left out\<close>

lemma (in monoid) twice [concept_export]:
  "x \<in> monoid.carrier \<S> \<Longrightarrow>
    monoid.mult \<S> (monoid.one \<S>) (monoid.mult \<S> (monoid.one \<S>) x) = x"
  sorry

ML \<open>
val _ = Test.check "zint.monoid.twice" (Test.fact \<^context> "zint.monoid.twice" "0 + (0 + ?x) = ?x");
val _ = Test.check "zint.twice" (Test.fact \<^context> "zint.twice" "0 + (0 + ?x) = ?x");
val _ = Test.check "zg.twice" (Test.fact \<^context> "zg.twice" "0 + (0 + ?x) = ?x");
val _ = Test.check "shifted.twice" (Test.fact \<^context> "shifted.twice" "?n + (?n + ?x - ?n) - ?n = ?x");
val _ = Test.check "monoid.sub.twice: where the handlers want no copy"
  (Test.fact \<^context> "monoid.sub.twice" "concept (monoid.sub ?S ?H); ?x \<in> ?H");
val _ = Test.check "monoid.sub: the note made there is not imported there"
  (Test.passed_on \<^context> "monoid" "concept (monoid.sub ?S ?H)" andalso
    Test.unnamed \<^context> "monoid.sub.monoid.sub.monoid.twice");
val _ = Test.check "zint.sub.twice: through the instance in the concept"
  (Test.fact \<^context> "zint.sub.twice" "concept (monoid.sub zint ?H); ?x \<in> ?H\<rbrakk> \<Longrightarrow> 0 + (0 + ?x) = ?x");
val _ = Test.check "zint.monoid.sub.monoid.twice"
  (Test.fact \<^context> "zint.monoid.sub.monoid.twice" "concept (monoid.sub zint ?H)");
val _ = Test.check "preorder.a: nothing of monoid"
  (not (can (Proof_Context.get_thms \<^context>) "preorder.a.twice"));
\<close>

text \<open>a mark that comes later, by declare: the name is that of the theorem.  The instance in
  the concept has a fact one_in of its own, which keeps the name.  At zint the copy is True, a
  trivial copy, which has no name (5 of CONCEPT_DESIGN_E_IMPORT.md)\<close>

declare (in monoid) one_in [concept_export]

ML \<open>
val _ = Test.check "zint.one_in: none, the copy being trivial"
  (not (can (Proof_Context.get_thms \<^context>) "zint.one_in"));
val _ = Test.check "zint: one_in at sub, marked"
  (Test.fact \<^context> "zint.monoid.sub.monoid.one_in"
    "concept (monoid.sub zint ?H) \<Longrightarrow> 0 \<in> ?H");
val _ = Test.check "shifted: one_in at sub, the parameters apart"
  (Test.fact \<^context> "shifted.monoid.sub.monoid.one_in"
    "concept (monoid.sub (shifted ?n) ?H) \<Longrightarrow> ?n \<in> ?H");
val _ = Test.check "monoid.sub.one_in is the fact of the instance"
  (Test.fact \<^context> "monoid.sub.one_in" "concept (monoid.sub ?\<S> ?H) \<Longrightarrow> monoid.one ?\<S> \<in> ?H");
val _ = Test.check "monoid.sub.monoid.one_in is the copy"
  (Test.fact \<^context> "monoid.sub.monoid.one_in" "concept (monoid.sub ?S ?H) \<Longrightarrow> monoid.one ?S \<in> ?H");
\<close>

text \<open>two concepts with a rule of one name: the short name is that of the nearer concept,
  whichever comes first\<close>

lemma (in monoid) foo [concept_export]:
  "monoid.mult \<S> (monoid.one \<S>) (monoid.one \<S>) = monoid.one \<S>"
  sorry
lemma (in group) foo [concept_export]:
  "group.inv \<S> (monoid.one (group.monoid \<S>)) = monoid.one (group.monoid \<S>)"
  sorry
lemma (in group) bar [concept_export]:
  "group.inv \<S> (monoid.one (group.monoid \<S>)) = monoid.one (group.monoid \<S>)"
  sorry
lemma (in monoid) bar [concept_export]:
  "monoid.mult \<S> (monoid.one \<S>) (monoid.one \<S>) = monoid.one \<S>"
  sorry

ML \<open>
val _ = Test.check "zg.foo is that of group, declared later" (Test.fact \<^context> "zg.foo" "- 0 = 0");
val _ = Test.check "zg.monoid.foo" (Test.fact \<^context> "zg.monoid.foo" "0 + 0 = 0");
val _ = Test.check "zg.bar is that of group, declared first" (Test.fact \<^context> "zg.bar" "- 0 = 0");
val _ = Test.check "zg.monoid.bar" (Test.fact \<^context> "zg.monoid.bar" "0 + 0 = 0");
val _ = Test.check "zint.bar" (Test.fact \<^context> "zint.bar" "0 + 0 = 0");
\<close>

text \<open>a declaration beside the mark is applied to each copy in a context that is not visible, and
  to the lemma itself in a visible theory (3.2 of CONCEPT_DESIGN_E_IMPORT.md): an attribute meant
  for one statement, of a package that knows nothing of concept, relies on it\<close>

ML \<open>val visibility_seen = Unsynchronized.ref ([]: (string * bool) list)\<close>

attribute_setup visibility_probe =
  \<open>Scan.succeed (Thm.declaration_attribute (fn th => fn context =>
    (case context of
      Context.Theory thy =>
        (Unsynchronized.change visibility_seen
          (cons (Test.shown (Proof_Context.init_global thy) th,
            Context_Position.is_visible_global thy));
         context)
    | Context.Proof _ => context)))\<close>
  "notes each application to a theory, with whether the theory is visible"

lemma (in monoid) seen_once [concept_export, visibility_probe]:
  "monoid.mult \<S> (monoid.one \<S>) (monoid.mult \<S> (monoid.one \<S>) (monoid.one \<S>)) =
    monoid.one \<S>"
  sorry

ML \<open>
local
  val (visible, hidden) = List.partition #2 (! visibility_seen) |> apply2 (map #1);
  val _ = Test.out ("  in sight: " ^ commas visible);
  val _ = Test.out ("  out of sight: " ^ commas hidden);
  val at_zint = "0 + (0 + 0) = 0";
in
val _ = Test.check "seen_once: the lemma itself in sight"
  (not (null visible) andalso not (member (op =) visible at_zint));
val _ = Test.check "seen_once: the copy at zint out of sight" (member (op =) hidden at_zint);
end
\<close>



section \<open>A family; a member that defines no constant\<close>

text \<open>a member that defines no constant is a site of its own, opened as the member that it
  continues is; the name of the family is in the names of the copies\<close>

concept 'a comm_monoid = "'a monoid"
  + assumes comm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"

lemma (in comm_monoid) one_mid [simp]:
  "x \<in> monoid.carrier \<S> \<Longrightarrow>
    monoid.mult \<S> (monoid.mult \<S> (monoid.one \<S>) x) (monoid.one \<S>) = x"
  sorry

concept_family zi

concept_instance zi: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)
  by auto

concept_instance zi: comm_monoid
  by auto

ML \<open>
val _ = Test.check "zi.monoid: opened" (Test.is_open \<^context> "zi.monoid");
val _ = Test.check "zi.comm_monoid: opened" (Test.is_open \<^context> "zi.comm_monoid");
val _ = Test.check "zi.comm_monoid: the rule of comm_monoid"
  (Test.has \<^context> "zi.comm_monoid" "1 * ?x * 1 = ?x");
val _ = Test.check "zi.monoid.twice" (Test.fact \<^context> "zi.monoid.twice" "1 * (1 * ?x) = ?x");
val _ = Test.check "zi.monoid.monoid.twice"
  (Test.fact \<^context> "zi.monoid.monoid.twice" "1 * (1 * ?x) = ?x");
val _ = Test.check "zi.comm_monoid.twice"
  (Test.fact \<^context> "zi.comm_monoid.twice" "1 * (1 * ?x) = ?x");
\<close>


section \<open>An equation of rewrites; the rules for the assumptions of a header\<close>

text \<open>the copies at an instance are rewritten by its equations of rewrites\<close>

definition dbl :: "'a monoid \<Rightarrow> 'a \<Rightarrow> 'a"
  where "dbl M x = monoid.mult M x x"

lemma (in monoid) dbl_one [simp]: "dbl \<S> (monoid.one \<S>) = monoid.one \<S>"
  sorry

concept_instance zr: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites d: "dbl zr x = 2 * x"
  sorry

ML \<open>
val _ = Test.check "zr: the copy by its equation of rewrites" (Test.has \<^context> "zr" "2 * 0 = 0");
val _ = Test.check "zint: the same rule without such an equation"
  (Test.has \<^context> "zint" "dbl zint 0 = 0");
\<close>

text \<open>the simp rules that the package adds for assumptions of a header are notes; a copy
  under a premise whose left-hand side does not show the instance is no simp rule\<close>

concept 'a pointed = carrier :: "'a set" + point :: 'a
  + assumes inside: "point \<in> carrier" and nonempty: "carrier \<noteq> {}"

concept_instance pn: pointed
  where carrier = "{0::nat..5}" (transparent)  point = "3" (transparent)
  by auto

concept_instance pc: pointed
  where carrier = "{0..n}" (transparent)  point = "0" (transparent)
  if c: "n < 100"
  for n :: nat
  by auto

ML \<open>
val _ = Test.check "pointed: two notes for its header"
  (length (filter (Test.is_header \<^context>) (Test.notes \<^context> "pointed")) = 2);
val _ = Test.check "pn: the rule for inside" (Test.has \<^context> "pn" "3 \<in> {0..5}");
val _ = Test.check "pc: opened" (Test.is_open \<^context> "pc");
val _ = Test.check "pc: no copy under the premise without the instance on the left"
  (null (Test.copies \<^context> "pc"));
\<close>

text \<open>what these notes are for: an assumption of a header on a relation that simp knows nothing
  of is proved by simp on the writing of an instance, by the copy alone\<close>

consts good :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a marked = carrier :: "'a set" + point :: 'a
  + assumes ok: "good carrier point"

concept_instance m5: marked
  where carrier = "{0::nat..5}" (transparent)  point = "0" (transparent)
  sorry

ML \<open>
val _ = Test.check "m5: the rule for ok" (Test.has \<^context> "m5" "good {0..5} 0");
val _ = Test.check "m5: simp proves ok on the fields of the instance"
  (Test.by_simp \<^context> "good (marked.carrier m5) (marked.point m5)");
val _ = Test.check "m5: simp proves ok on the writing of the instance"
  (Test.by_simp \<^context> "good {0..5} (0::nat)");
val _ = Test.check "simp proves nothing of good elsewhere"
  (not (Test.by_simp \<^context> "good {0..6} (0::nat)"));
\<close>

text \<open>at a view: the copy under the premise of the concept of the view is a simp rule, as its
  left-hand side shows the structure; the note made of it is a note for a header too, and reaches
  the instances of that concept\<close>

concept 'a twin = carrier :: "'a set" + p :: 'a + q :: 'a
  + vq: "'a marked" where carrier = carrier  point = q

concept_instance t5: twin
  where carrier = "{0::nat..5}" (transparent)  p = "1" (transparent)  q = "2" (transparent)
  sorry

ML \<open>
val _ = Test.check "twin.vq: the rule for ok under the premise of twin"
  (Test.has \<^context> "twin.vq" "twin ?\<S> \<Longrightarrow> good (twin.carrier ?\<S>) (twin.q ?\<S>)");
val _ = Test.check "twin.vq: it is a simp rule"
  (length (Test.simp_rules \<^context> "good (twin.carrier ?\<S>) (twin.q ?\<S>)") = 1);
val _ = Test.check "twin: the note made at the view is a note for a header"
  (exists (fn note as {rule, ...} =>
    Test.is_header \<^context> note andalso
    String.isSubstring "good (twin.carrier" (Test.shown \<^context> rule))
    (Test.notes \<^context> "twin"));
val _ = Test.check "t5: the rule for ok through the view" (Test.has \<^context> "t5" "good {0..5} 2");
val _ = Test.check "t5: simp proves it" (Test.by_simp \<^context> "good {0..5} (2::nat)");
\<close>

text \<open>a condition and no parameter: the premise of the copy has no variable, so that the copy
  is a simp rule though its left-hand side does not show the instance\<close>

concept_instance mc: marked
  where carrier = "{0::nat..7}" (transparent)  point = "0" (transparent)
  if c: "(2::nat) < 3"
  sorry

ML \<open>
val _ = Test.check "mc: the rule for ok under its premise"
  (Test.has \<^context> "mc" "concept mc \<Longrightarrow> good {0..7} 0");
val _ = Test.check "mc: it is a simp rule"
  (length (Test.simp_rules \<^context> "good {0..7} 0") = 1);
\<close>

text \<open>a deletion on the assumption of the header takes the rule of the package and its
  copies at every site\<close>

ML \<open>
val _ = Test.check "before the deletion: the rule of the package and three copies are simp rules"
  (length (Test.simp_rules \<^context> "good (marked.carrier ?\<S>) (marked.point ?\<S>)") = 1 andalso
   length (Test.simp_rules \<^context> "good {0..5} 0") = 1 andalso
   length (Test.simp_rules \<^context> "good {0..5} 2") = 1 andalso
   length (Test.simp_rules \<^context> "good (twin.carrier ?\<S>) (twin.q ?\<S>)") = 1);
\<close>

declare (in marked) ok [simp del]

ML \<open>
val _ = Test.check "after the deletion: the rule of the package is no simp rule"
  (null (Test.simp_rules \<^context> "good (marked.carrier ?\<S>) (marked.point ?\<S>)"));
val _ = Test.check "after the deletion: the copy at m5 is none"
  (null (Test.simp_rules \<^context> "good {0..5} 0"));
val _ = Test.check "after the deletion: the copy at the view is none"
  (null (Test.simp_rules \<^context> "good (twin.carrier ?\<S>) (twin.q ?\<S>)"));
val _ = Test.check "after the deletion: the copy at t5 is none"
  (null (Test.simp_rules \<^context> "good {0..5} 2"));
val _ = Test.check "after the deletion: the copy at mc is none"
  (null (Test.simp_rules \<^context> "good {0..7} 0"));
val _ = Test.check "after the deletion: simp does not prove ok on the writing of m5"
  (not (Test.by_simp \<^context> "good {0..5} (0::nat)"));
\<close>

text \<open>a deletion carried to the rule of the package takes effect in front of its own note, so
  that the addition of the note comes last at m5, as in the theory (review of 2026-12-07, CC2)\<close>

declare (in marked) ok [simp del, simp]

ML \<open>
val _ = Test.check "ok [simp del, simp]: the theory has the rule, and m5 its copy"
  (length (Test.simp_rules \<^context> "good (marked.carrier ?\<S>) (marked.point ?\<S>)") = 1 andalso
   length (Test.simp_rules \<^context> "good {0..5} 0") = 1);
val marked_notes = length (Test.notes \<^context> "marked");
\<close>

text \<open>a note taken back gets the deletion that takes it back, and no other: rule del does not
  know the rule of the package for ok\<close>

declare (in marked) ok [simp del, rule del]

ML \<open>
val _ = Test.check "ok [simp del, rule del]: the note of the package taken back has simp del alone"
  (case drop marked_notes (Test.notes \<^context> "marked") of
    [note1 as {sources = [src], ...}, note2 as {sources = [_, _], ...}] =>
      Test.is_header \<^context> note1 andalso not (Test.is_header \<^context> note2) andalso
      Concept_Import.is_deletion src andalso
        Long_Name.base_name (#1 (Token.name_of_src src)) = "simp"
  | _ => false);
\<close>

declare (in marked) ok [simp]


section \<open>of_concept\<close>

text \<open>the copy is made now, at the fact given, also where a site holds a copy of the rule\<close>

lemmas oc_zint = monoid.r_one'[of_concept "monoid zint"]
lemmas oc_zg = monoid.r_one'[of_concept "group zg"]
lemmas oc_shifted = monoid.r_one'[of_concept "monoid (shifted 5)"]
lemmas oc_cnd = monoid.r_one'[of_concept "monoid cnd"]
lemmas oc_made = monoid.one_in[of_concept "monoid (shifted 5)"]
lemmas oc_premise = monoid.r_one'[of_concept "?n = 0 \<Longrightarrow> monoid (shifted ?n)"]
lemmas oc_quantified = monoid.r_one'[of_concept "\<And>n. n = 0 \<Longrightarrow> monoid (shifted n)"]
lemmas oc_bare = monoid.r_one'[where \<S> = zint, of_concept _]

ML \<open>
val _ = Test.check "of_concept: at zint"
  (Test.fact \<^context> "oc_zint" "?x + 0 = ?x" andalso Thm.no_prems @{thm oc_zint});
val _ = Test.check "of_concept: the rule of an ancestor, by the fact of group"
  (Test.fact \<^context> "oc_zg" "?x + 0 = ?x" andalso Thm.no_prems @{thm oc_zg});
val _ = Test.check "of_concept: at an instance of a site with a parameter, the copy made there"
  (Test.fact \<^context> "oc_shifted" "?x + 5 - 5 = ?x" andalso Thm.no_prems @{thm oc_shifted});
val _ = Test.check "of_concept: the fact is proved without the premise of the site, the copy is made"
  (Test.fact \<^context> "oc_cnd" "?x + 0 = ?x" andalso Thm.no_prems @{thm oc_cnd});
val _ = Test.check "of_concept: a trivial copy, which no site holds, is made"
  (Test.fact \<^context> "oc_made" "True");
val _ = Test.check "of_concept: an outer quantifier of the proposition is read as a schematic variable"
  (Test.fact \<^context> "oc_quantified" "?n = 0 \<Longrightarrow> ?x + ?n - ?n = ?x" andalso
    Thm.eq_thm_prop (@{thm oc_quantified}, @{thm oc_premise}));
val _ = Test.check "of_concept _ outside a concept: the premise, determined, as of_concept \"P\""
  (Thm.eq_thm_prop (@{thm oc_bare}, @{thm oc_zint}));
val _ = Test.check "of_concept _ outside a concept: a variable that gets no value"
  (Test.fails \<^context> ("monoid.r_one'", "of_concept", []) "concept_fact could not prove");
val _ = Test.check "of_concept: a rule without a concept premise"
  (Test.fails \<^context> ("refl", "of_concept", ["monoid zint"]) "has no concept premise at all");
val _ = Test.check "of_concept: a fact of a concept that does not reach that of the premise"
  (Test.fails \<^context> ("group.l_inv'", "of_concept", ["monoid zint"])
    "cannot fill the rule's first concept premise, which needs a fact of \"group\" or of a descendant of it");
\<close>

declare monoid.l_one'[of_concept "monoid zint", simp del]

ML \<open>
val _ = Test.check "of_concept: the copy at zint is deleted by it"
  (Test.holds \<^context> "zint" "0 + ?x = ?x" andalso
    not (Test.simp_copy \<^context> "zint" "0 + ?x = ?x"));
\<close>

text \<open>a deletion through of_concept deletes the copy made now: at shifted 5 not the copy that
  shifted declares, which its name deletes\<close>

lemma True
proof -
  note monoid.r_one'[of_concept "monoid (shifted 5)", simp del]
  ML_val \<open>
    val _ = Test.check "of_concept: simp del at shifted 5 leaves the copy that shifted declares"
      (Test.simp_copy \<^context> "shifted" "?x + ?n - ?n = ?x");
  \<close>
  note shifted.monoid.r_one' [simp del]
  ML_val \<open>
    val _ = Test.check "of_concept: simp del by the name of that copy deletes it"
      (Test.fact \<^context> "shifted.monoid.r_one'" "?x + ?n - ?n = ?x" andalso
        not (Test.simp_copy \<^context> "shifted" "?x + ?n - ?n = ?x"));
  \<close>
  show ?thesis ..
qed

text \<open>on a structure that is assumed: the copy is made, on the hypotheses of the fact\<close>

lemma
  assumes s [extract_concepts]: "monoid M"
  shows "x \<in> monoid.carrier M \<Longrightarrow> monoid.mult M x (monoid.one M) = x"
  by (rule monoid.r_one'[of_concept "monoid M"])

text \<open>in the block of a concept, without a proposition: the fact of the block\<close>

context monoid
begin

ML \<open>
val th = @{thm r_one'[of_concept _]};
val _ = Test.out ("  r_one'[of_concept _]: " ^ Test.shown \<^context> th ^ "   hyps: " ^
  string_of_int (length (Thm.hyps_of th)));
val _ = Test.check "of_concept _ in the block: the premise of the concept is the hypothesis"
  (Thm.nprems_of th = 1 andalso length (Thm.hyps_of th) = 1);
\<close>

end

text \<open>in the context of an instance, without a proposition: the structure term of the instance,
  in the four kinds of context (5.3, "sites and triggers")\<close>

ML \<open>
fun instance_case ctxt label th check =
  (Test.out ("  " ^ label ^ ": " ^ Test.shown ctxt th ^ "   hyps: " ^
     commas (map (Test.shown_term ctxt) (Thm.hyps_of th)));
   Test.check label (check th))
(*the short name means the copy that the instance has by a name, where it has one, and
  [of_concept _] gives the same for it as for the rule where the copy made now states that copy*)
fun same_by_short_name ctxt label (th, th') =
  Test.check (label ^ ": the same by the short name")
    (op aconv (apply2 (Thm.prop_of o Drule.zero_var_indexes) (th, th')))
\<close>

context zint begin
ML \<open>
val _ = instance_case \<^context> "of_concept _ at zint, a site without a condition: its copy"
  @{thm Import_Test.monoid.r_one'[of_concept _]}
  (fn th => Test.shown \<^context> th = "?x + 0 = ?x" andalso null (Thm.hyps_of th));
val _ = same_by_short_name \<^context> "zint"
  (@{thm Import_Test.monoid.r_one'[of_concept _]}, @{thm monoid.r_one'[of_concept _]});
val _ = Test.check "of_concept _ on a named copy: the copy without its mark"
  (Concept_Import.is_imported @{thm monoid.r_one'} andalso
    not (Concept_Import.is_imported @{thm monoid.r_one'[of_concept _]}));
val _ = Test.check "of_concept _ on a rule without a concept premise: the rule"
  (Thm.eq_thm_prop (@{thm refl[of_concept _]}, @{thm refl}));
val _ = Test.check "of_concept with a proposition on such a rule: the approved text"
  (Test.fails \<^context> ("monoid.r_one'", "of_concept", ["monoid zint"])
    "has no concept premise at all");
\<close>
end

context shifted begin
ML \<open>
val _ = instance_case \<^context> "of_concept _ at shifted, opened, with a parameter: made now, n fixed"
  @{thm Import_Test.monoid.r_one'[of_concept _]}
  (fn th => Test.shown \<^context> th = "?x + n - n = ?x" andalso null (Thm.hyps_of th));
val _ = Test.check "shifted: by the short name the copy with the name, its parameter schematic"
  (Test.shown \<^context> @{thm monoid.r_one'[of_concept _]} = "?x + ?n - ?n = ?x");
\<close>
end

context cnd begin
ML \<open>
val _ = instance_case \<^context> "of_concept _ at cnd, with a condition: made now, without the premise"
  @{thm Import_Test.monoid.r_one'[of_concept _]}
  (fn th => Test.shown \<^context> th = "?x + 0 = ?x" andalso length (Thm.hyps_of th) = 1);
val _ = same_by_short_name \<^context> "cnd"
  (@{thm Import_Test.monoid.r_one'[of_concept _]}, @{thm monoid.r_one'[of_concept _]});
\<close>
end

context monoid.sub begin
ML \<open>
val _ = instance_case \<^context>
  "of_concept _ at monoid.sub, an instance in a concept: made now on the fixed term"
  @{thm Import_Test.monoid.r_one'[of_concept _]}
  (fn th => Test.shown \<^context> th = "?x \<in> H \<Longrightarrow> monoid.mult \<S> ?x (monoid.one \<S>) = ?x" andalso
    length (Thm.hyps_of th) = 1);
val _ = same_by_short_name \<^context> "monoid.sub"
  (@{thm Import_Test.monoid.r_one'[of_concept _]}, @{thm monoid.r_one'[of_concept _]});
val _ = instance_case \<^context>
  "of_concept _ on a destruction lemma: the local form, by the assumption concept t"
  @{thm monoid.sub.closed[of_concept _]}
  (fn th =>
    (*the lemma itself, its premise concept (monoid.sub ?S ?H) discharged by the assumption of
      the context on its fixed term*)
    let
      val assumed = the (find_first (String.isSubstring "concept" o Test.shown \<^context>)
        (Assumption.all_prems_of \<^context>));
      val local_form = @{thm monoid.sub.closed} OF [assumed];
      fun normal th' = Thm.prop_of (Drule.zero_var_indexes th');
    in
      normal th aconv normal local_form andalso
        map (Test.shown_term \<^context>) (Thm.hyps_of th) =
          [Test.shown \<^context> assumed]
    end);
\<close>

text \<open>the unit in the fixed set, whose rule is not declared (5 of CONCEPT_DESIGN_E_IMPORT.md): by
  the rule made on the structure, and after use_concept\<close>

lemma "monoid.one \<S> \<in> H"
  by (rule Import_Test.monoid.one_in[of_concept _])

lemma "monoid.one \<S> \<in> H"
proof -
  ML_val \<open>
    val _ = Test.check "context monoid.sub: no intro rule for the unit"
      (null (Test.classical_rules \<^context> "monoid.one \<S> \<in> H"));
  \<close>
  use_concept "monoid (monoid.sub \<S> H)" by concept_fact
  show ?thesis by blast
qed

text \<open>a name with its concept is the copy that the instance has by a name, where it has one; with
  its theory it is the fact of the concept (11.5 of CONCEPT_DESIGN_C_INSTANCE.md)\<close>

ML \<open>
local
  val ctxt = \<^context>;
  val general = "Import_Test.monoid.twice";
in
  val _ = Test.check "context monoid.sub: monoid.twice is the copy"
    (Test.meant ctxt "monoid.twice" = "Import_Test.monoid.sub.monoid.twice");
  val _ = Test.check "context monoid.sub: monoid.one_in is the copy, one_in the fact of the instance"
    (Test.meant ctxt "monoid.one_in" = "Import_Test.monoid.sub.monoid.one_in" andalso
      Test.meant ctxt "one_in" = "Import_Test.monoid.sub.one_in");
  val _ = Test.check "context monoid.sub: with its theory, the fact of the concept"
    (Test.meant ctxt general = general);
  val _ = Test.check "context monoid.sub: that fact is printed by a name that is read back"
    (Test.meant ctxt (#2 (Proof_Context.markup_extern_fact ctxt general)) = general);
end
\<close>
end

text \<open>declarations under a path of the theory: an instance in a concept is a site there too;
  the own fact of an instance keeps the short name (7.4)\<close>

concept 'a np = carrier :: "'a set" + one :: 'a
  + assumes one_in: "one \<in> carrier"

setup \<open>Sign.mandatory_path "alg"\<close>

concept_instance (in np) sub: np
  where carrier = H (transparent)  one = "np.one \<S>" (transparent)
  if one_h: "np.one \<S> \<in> H"
  for H :: "'a set"
  sorry

context alg.np.sub begin
lemma np_own: "np.one \<S> \<in> H \<or> False"
  sorry
end

concept_instance npi: np
  where carrier = "{3::nat}" (transparent)  one = 3 (transparent)
  by auto

context alg.npi begin
lemma np_own: "(3::nat) \<in> {3} \<or> False"
  by simp
end

setup \<open>Sign.local_path\<close>

lemma (in np) np_own [concept_export]: "np.one \<S> \<in> np.carrier \<S> \<or> False"
  sorry

ML \<open>
val _ = Test.check "under a path: np.sub is opened" (Test.is_open \<^context> "alg.np.sub");
\<close>

context alg.np.sub begin
ML \<open>
val _ = Test.check "context alg.np.sub: np_own is the fact of the instance, np.np_own the copy"
  (Test.meant \<^context> "np_own" = "Import_Test.alg.np.sub.np_own" andalso
    Test.meant \<^context> "np.np_own" = "Import_Test.np.sub.np.np_own");
\<close>
end

context alg.npi begin
ML \<open>
val _ = Test.check "context alg.npi: np_own is the fact of the instance, np.np_own the copy"
  (Test.meant \<^context> "np_own" = "Import_Test.alg.npi.np_own" andalso
    Test.meant \<^context> "np.np_own" = "Import_Test.npi.np.np_own");
\<close>
end


section \<open>Not done twice\<close>

text \<open>the rules of a concept on one structure term are imported by one way only: a view
  brings those of an instance in the concept of its type\<close>

concept 'a wrap = carrier :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + unit :: 'a
  + m: "'a monoid" where carrier = carrier  mult = op  one = unit

ML \<open>
val _ = Test.check "wrap.m: the view brings the rules at sub"
  (Test.has \<^context> "wrap.m" "concept (monoid.sub (wrap.m ?\<S>) ?H)");
\<close>

text \<open>also while the concept has no rule yet: the site takes the rules that come later\<close>

concept 'a b0 = carrier :: "'a set"
  + assumes z: "x \<in> carrier \<Longrightarrow> x \<in> carrier"

concept_instance (in b0) part: b0
  where carrier = A (transparent)
  if s: "A \<subseteq> b0.carrier \<S>"
  for A :: "'a set"
  sorry

concept 'a b1 = "'a b0"
  + assumes z1: "x \<in> carrier \<Longrightarrow> x \<in> carrier"

lemma (in b0) in_self [concept_export]: "x \<in> b0.carrier \<S> \<Longrightarrow> x \<in> b0.carrier \<S> \<or> False"
  sorry

ML \<open>
val _ = Test.check "b0.part: the site takes the rule that comes later"
  (Test.fact \<^context> "b0.part.b0.in_self" "?x \<in> ?A\<rbrakk> \<Longrightarrow> ?x \<in> ?A");
val _ = Test.check "b1: no note, as no instance is in it"
  (null (Test.notes \<^context> "b1"));
\<close>


section \<open>The other handlers\<close>

text \<open>iff, elim (with and without a count of what it consumes), dest, rule del and cong.
  A plain cong rule is not imported; a marked one keeps its name.  Not tested: that concept_intro
  does nothing on the levels of an open block, which cannot be observed.\<close>

consts tagc :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

concept_instance bi: b0
  where carrier = "{1::nat}" (transparent)
  by -

lemma (in b0) mem_iff [iff]:
  "(x \<in> b0.carrier \<S> \<and> tagc (b0.carrier \<S>) x) \<longleftrightarrow> x \<in> b0.carrier \<S>"
  sorry
lemma (in b0) carrE [elim]: "x \<in> b0.carrier \<S> \<Longrightarrow> (x \<in> b0.carrier \<S> \<Longrightarrow> P) \<Longrightarrow> P"
  sorry
text \<open>the count of consumes: the attribute counts the premises that are not concept premises,
  here True and the membership; the global form stores 3, the concept premise in front
  included, and the copy 1: its concept premise is gone, and so is True, which is pruned
  (6.4 of CONCEPT_DESIGN_E_IMPORT.md)\<close>

lemma (in b0) carrE2 [consumes 2, elim]:
  "True \<Longrightarrow> x \<in> b0.carrier \<S> \<Longrightarrow> (tagc (b0.carrier \<S>) x \<Longrightarrow> P) \<Longrightarrow> P"
  sorry
lemma (in b0) carrD [dest]: "x \<in> b0.carrier \<S> \<Longrightarrow> tagc (b0.carrier \<S>) x"
  sorry
lemma (in b0) carrI [intro]: "tagc (b0.carrier \<S>) x \<Longrightarrow> tagc (b0.carrier \<S>) (id x)"
  sorry
lemma (in b0) tag_cong [cong, concept_export]:
  "x = y \<Longrightarrow> tagc (b0.carrier \<S>) x = tagc (b0.carrier \<S>) y"
  sorry

ML \<open>
val _ = Test.check "bi: iff, a simp rule"
  (length (Test.simp_rules \<^context> "\<in> {1} \<and> tagc {1} ?x \<equiv>") = 1);
val _ = Test.check "bi: elim that consumes nothing, by its first own premise"
  (not (null (Test.classical_rules \<^context> "\<lbrakk>?x \<in> {1}; ?x \<in> {1} \<Longrightarrow> ?P")));
val _ = Test.check "bi: elim by the premises that it consumes, the second of them changed"
  (not (null (Test.classical_rules \<^context> "\<lbrakk>?x \<in> {1}; tagc {1} ?x \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P")));
val _ = Test.check "bi: the copy consumes two less, the concept premise and True being gone"
  (case
    Concept_Import.copies_at \<^theory> (the (Test.site \<^context> "bi"))
    |> filter (fn {copy, ...} =>
        Test.shown \<^context> copy = "\<lbrakk>?x \<in> {1}; tagc {1} ?x \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P")
   of
    [{copy, ...}] => Rule_Cases.get_consumes copy = 1
  | _ => false);
val _ = Test.check "bi: dest" (not (null (Test.classical_rules \<^context> "\<in> {1} \<Longrightarrow> tagc {1} ?x")));
val _ = Test.check "bi: intro"
  (not (null (Test.classical_rules \<^context> "tagc {1} ?x \<Longrightarrow> tagc {1} (id ?x)")));
val _ = Test.check "bi: the marked cong rule has its name" (Test.fact \<^context> "bi.tag_cong" "tagc {1} ?x = tagc {1} ?y");
val _ = Test.check "bi: and is no cong rule"
  (not (exists (fn (_, th) => String.isSubstring "tagc {1}" (Test.shown \<^context> th))
    (Simplifier.dest_congs (Simplifier.simpset_of \<^context>))));
\<close>

declare (in b0) carrI [rule del]

ML \<open>
val _ = Test.check "bi: rule del deletes the copy"
  (null (Test.classical_rules \<^context> "tagc {1} ?x \<Longrightarrow> tagc {1} (id ?x)"));
\<close>


section \<open>concept_intro, concept_import_simp, and what a site holds under one key\<close>

text \<open>a rule of concept_import_simp is a rule of the selector Simpset: it rewrites the copies
  made after it, and the forms of the intro table (6.6 of CONCEPT_DESIGN_E_IMPORT.md).  At a
  global instance the import makes no copy of a concept_intro rule: the completion of the intro
  table with the values of the instance gives the goal (4.3).  Where the import makes a copy, in
  a proof, it goes into the intro table in one form\<close>

consts wrapc :: "'a set \<Rightarrow> 'a b0"

lemma seven [concept_import_simp]: "{0::nat..7} = {..7}"
  by auto

concept_instance pn7: pointed
  where carrier = "{0::nat..7}" (transparent)  point = "3" (transparent)
  by auto

ML \<open>
val _ = Test.check "pn7: before the rule concept_fact proves neither form"
  (not (Test.provable \<^context> "b0 (wrapc {0::nat..7})") andalso
    not (Test.provable \<^context> "b0 (wrapc {..7::nat})"));
\<close>

lemma (in pointed) to_b0 [concept_intro]: "b0 (wrapc (pointed.carrier \<S>))"
  sorry
lemma (in pointed) to_b0' [concept_intro!]: "b0 (wrapc (insert (pointed.point \<S>) (pointed.carrier \<S>)))"
  sorry

ML \<open>
val _ = Test.check "pn7: no copy of a concept_intro rule" (not (Test.has \<^context> "pn7" "wrapc"));
val _ = Test.check "pn7: concept_fact proves the goals written with the values of pn7"
  (Test.provable \<^context> "b0 (wrapc {0::nat..7})" andalso
    Test.provable \<^context> "b0 (wrapc (insert 3 {0::nat..7}))");
val _ = Test.check "pn7: also as concept_import_simp writes them"
  (Test.provable \<^context> "b0 (wrapc {..7::nat})");

(*the entries of the intro table with this conclusion: there are some, and each has this
  safety, the mark of the rule*)
fun all_marked ctxt text safety =
  let
    val goal = Syntax.read_prop ctxt text;
    val safeties =
      Concept_Reasoner.entries_for ctxt goal
      |> filter (fn {rule, ...} => Thm.concl_of rule aconv goal) |> map #safety;
  in not (null safeties) andalso forall (fn s => s = safety) safeties end;
val _ = Test.check "pn7: the entries of the goal of a rule without ! are Unsafe"
  (all_marked \<^context> "b0 (wrapc {..7::nat})" Concept_Reasoner.Unsafe);
val _ = Test.check "pn7: the entries of the goal of a rule with ! are Safe_By_User"
  (all_marked \<^context> "b0 (wrapc (insert 3 {..7::nat}))" Concept_Reasoner.Safe_By_User);
\<close>

declare (in pointed) to_b0 [concept_export]
declare (in pointed) to_b0 [concept_intro del]

ML \<open>
val _ = Test.check "pn7: the later note has a name" (Test.fact \<^context> "pn7.to_b0" "b0 (wrapc {..7})");
val _ = Test.check "pn7: after the deletion concept_fact proves neither"
  (not (Test.provable \<^context> "b0 (wrapc {0::nat..7})") andalso
    not (Test.provable \<^context> "b0 (wrapc {..7::nat})"));
\<close>

text \<open>an instance declared after the deletion: the completion gives to_b0' there, not to_b0\<close>

concept_instance pn9: pointed
  where carrier = "{0::nat..9}" (transparent)  point = "3" (transparent)
  by auto

ML \<open>
val _ = Test.check "pn9: no copy; concept_fact proves the goal of to_b0'"
  (not (Test.has_copy \<^context> "b0 (wrapc (insert 3 {0::nat..9}))") andalso
    Test.provable \<^context> "b0 (wrapc (insert 3 {0::nat..9}))");
val _ = Test.check "pn9: not that of to_b0, which is deleted"
  (not (Test.provable \<^context> "b0 (wrapc {0::nat..9})"));
\<close>

text \<open>use_concept: the copies of concept_intro rules go into the intro table of the proof\<close>

concept_instance pp: pointed
  where carrier = "{0::nat..n}" (transparent)  point = "n" (transparent)
  for n :: nat
  by auto

lemma True
proof -
  ML_val \<open>
    val _ = Test.check "use_concept: before it the copy is not in the table"
      (not (Test.has_copy \<^context> "b0 (wrapc (insert 5 {0::nat..5}))"));
    val _ = Test.check
      "use_concept: before it the completion with the field values of pp proves the goal"
      (Test.provable \<^context> "b0 (wrapc (insert 5 {0::nat..5}))");
  \<close>
  use_concept "pointed (pp 5)" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept: a copy of a concept_intro rule in the intro table of the proof"
      (Test.has_copy \<^context> "b0 (wrapc (insert 5 {0::nat..5}))");
    val _ = Test.check
      "use_concept: the copy of to_b0, which the concept has deleted, stays to the end of the block"
      (Test.has_copy \<^context> "b0 (wrapc {0::nat..5})");
    val _ = Test.check "use_concept: the entry of a copy records no name"
      (["b0 (wrapc (insert 5 {0::nat..5}))", "b0 (wrapc {0::nat..5})"]
        |> maps (Test.copies_of \<^context>)
        |> forall (Thm_Name.is_empty o #name));
  \<close>
  show ?thesis ..
qed

text \<open>use_concept at pp 7, which concept_import_simp rewrites: the copy of to_b0' in one
  form\<close>

lemma True
proof -
  use_concept "pointed (pp 7)" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept at pp 7: the copy as concept_import_simp rewrites it, no other"
      (Test.has_copy \<^context> "b0 (wrapc (insert 7 {..7::nat}))" andalso
        not (Test.has_copy \<^context> "b0 (wrapc (insert 7 {0::nat..7}))"));
  \<close>
  show ?thesis ..
qed

text \<open>a rule declared again after concept_import_simp has changed: both copies are held, and
  a deletion reaches both\<close>

lemma (in pointed) car_simp [simp]: "tagc (pointed.carrier \<S>) (pointed.point \<S>) = True"
  sorry

lemma eight [concept_import_simp]: "{..7::nat} = {x. x \<le> 7}"
  by auto

declare (in pointed) car_simp [simp]

ML \<open>
val _ = Test.check "pn7: the two copies are simp rules"
  (length (Test.simp_rules \<^context> "tagc {..7} 3") = 1 andalso
    length (Test.simp_rules \<^context> "tagc {x. x \<le> 7} 3") = 1);
(*test 16 of CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md: a name bound before the equation counts*)
val _ = Test.check "pn7: name_of_copy gives the name bound by the first note"
  (case Concept_Import.name_of_copy \<^theory> @{thm pointed.car_simp} \<^prop>\<open>pointed pn7\<close> of
    SOME (name, i) =>
      (Test.out ("  the name: " ^ name ^ " " ^ string_of_int i);
       Test.fact \<^context> name "tagc {..7} 3" andalso
       try (Test.meant \<^context>) "pn7.car_simp" = SOME name)
  | NONE => (Test.out "  no name"; false));
\<close>

declare (in pointed) car_simp [simp del]

ML \<open>
val _ = Test.check "pn7: the deletion reaches the two copies"
  (null (Test.simp_rules \<^context> "tagc {..7} 3") andalso
    null (Test.simp_rules \<^context> "tagc {x. x \<le> 7} 3"));
\<close>

text \<open>which rules that the package adds for assumptions of a header a deletion reaches (review
  of 2026-12-07, CC4): those that the simplifier makes of the deleted rule, and no other\<close>

ML \<open>
val _ = Test.check "car_simp [simp del]: the copies at pn of the rules for inside and nonempty stay"
  (length (Test.simp_rules \<^context> "3 \<in> {0..5} \<equiv> True") = 1 andalso
    length (Test.simp_rules \<^context> "{0..5} \<noteq> {} \<equiv> True") = 1);
\<close>

declare (in pointed) nonempty [simp del]

ML \<open>
val _ = Test.check "nonempty [simp del], a negation: the rule of the package and its copy at pn stay"
  (length (Test.simp_rules \<^context> "pointed.carrier ?\<S> \<noteq> {} \<equiv> True") = 1 andalso
    length (Test.simp_rules \<^context> "{0..5} \<noteq> {} \<equiv> True") = 1);
\<close>

text \<open>an equation in the header, the same: its rule of the package is no rule that the simplifier
  makes of the assumption, so that a deletion of the assumption leaves it\<close>

consts eqa :: nat  eqb :: nat

concept 'a eqp = u :: 'a + v :: 'a
  + assumes uv: "u = v"

concept_instance eqi: eqp where u = eqa (transparent)  v = eqb (transparent)
  sorry

ML \<open>
val _ = Test.check "eqp: the rule of the package for the equation and its copy at eqi are simp rules"
  (length (Test.simp_rules \<^context> "eqp.u ?\<S> = eqp.v ?\<S> \<equiv> True") = 1 andalso
    length (Test.simp_rules \<^context> "eqa = eqb \<equiv> True") = 1);
\<close>

declare (in eqp) uv [simp del]

ML \<open>
val _ = Test.check "uv [simp del], an equation: the rule of the package and its copy at eqi stay"
  (length (Test.simp_rules \<^context> "eqp.u ?\<S> = eqp.v ?\<S> \<equiv> True") = 1 andalso
    length (Test.simp_rules \<^context> "eqa = eqb \<equiv> True") = 1);
\<close>

text \<open>the rule of the package for an assumption written as a formula of HOL, of any shape (an
  equation, a negation, a conjunction, a relation), is deleted with the assumption stated as an
  equation with True, [THEN eqTrueI, simp del]: the simplifier makes of the stored fact that
  rule, its variables indexed alike, and its copies go too, in a theory (hdp) and in a block
  (hdq).  The deletions leave the rules of the other assumptions: rel, deleted last, stays until
  then.  [THEN Eq_TrueI, simp del] stores a rule indexed from 0, which the simplifier compares as
  it is, and deletes nothing\<close>

consts hpa :: nat  hpb :: nat  hpr :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  hqa :: nat  hqb :: nat  hqr :: "nat \<Rightarrow> nat \<Rightarrow> bool"

concept 'a hdp = u :: 'a + v :: 'a + r :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes eq: "u = v" and neg: "\<not> r u v" and both: "r u u \<and> r v v" and rel: "r v u"

concept 'a hdq = u :: 'a + v :: 'a + r :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes eq: "u = v" and neg: "\<not> r u v" and both: "r u u \<and> r v v" and rel: "r v u"

concept_instance hpi: hdp where u = hpa (transparent)  v = hpb (transparent)  r = hpr (transparent)
  sorry

concept_instance hqi: hdq where u = hqa (transparent)  v = hqb (transparent)  r = hqr (transparent)
  sorry

ML \<open>
(*the concept c with the rules of the package for eq, neg, both and rel, each with its copy at the
  instance*)
fun hd_rules c a b r =
  let fun at x = c ^ "." ^ x ^ " ?\<S>" and rel x y = c ^ ".r ?\<S> (" ^ at x ^ ") (" ^ at y ^ ")" in
    [(at "u" ^ " = " ^ at "v", a ^ " = " ^ b), ("\<not> " ^ rel "u" "v", "\<not> " ^ r ^ " " ^ a ^ " " ^ b),
     (rel "u" "u" ^ " \<and> " ^ rel "v" "v", r ^ " " ^ a ^ " " ^ a ^ " \<and> " ^ r ^ " " ^ b ^ " " ^ b),
     (rel "v" "u", r ^ " " ^ b ^ " " ^ a)]
    |> map (apply2 (fn s => s ^ " \<equiv> True"))
    |> pair c
  end;
val hdp = hd_rules "hdp" "hpa" "hpb" "hpr";
val hdq = hd_rules "hdq" "hqa" "hqb" "hqr";
fun hd_count ctxt k (rule, copy) =
  length (Test.simp_rules ctxt rule) = k andalso length (Test.simp_rules ctxt copy) = k;
fun hd_new_notes ctxt c n =
  let
    val notes = drop n (Test.notes ctxt c);
    val _ = notes |> List.app (fn note as {rule, ...} =>
      Test.out ("  new note of " ^ c ^
        (if Test.is_header ctxt note then " (header): " else ": ") ^ Test.shown ctxt rule));
  in notes end;
(*the deletion written as decl in a theory: the rule i of the concept c and its copy are gone, and
  one note is recorded, the header note with the deletion*)
fun hd_deleted_in_theory ctxt (c, rules) i n decl =
  let val notes = hd_new_notes ctxt c n in
    Test.check (decl ^ ": the rule of the package and its copy are gone")
      (hd_count ctxt 0 (nth rules i));
    Test.check (decl ^ ": one new note, the header note with the deletion")
      (case notes of
        [note as {sources = [src], ...}] =>
          Test.is_header ctxt note andalso Concept_Import.is_deletion src
      | _ => false)
  end;
(*the same in a block, where the note of the fact itself follows the header note*)
fun hd_deleted_in_block ctxt (c, rules) i n decl =
  let val notes = hd_new_notes ctxt c n in
    Test.check (decl ^ ": the rule of the package and its copy are gone")
      (hd_count ctxt 0 (nth rules i));
    Test.check (decl ^ ": the header note with the deletion, then the note of the fact")
      (case notes of
        [note1 as {sources = [src], ...}, note2 as {sources = [_], ...}] =>
          Test.is_header ctxt note1 andalso not (Test.is_header ctxt note2) andalso
          Concept_Import.is_deletion src
      | _ => false)
  end;
val _ = Test.check "hdp, hdq: the rules of the package for eq, neg, both, rel and their copies are simp"
  (forall (hd_count \<^context> 1) (#2 hdp @ #2 hdq));
\<close>

declare hdp.eq[THEN Eq_TrueI, simp del]

ML \<open>
val _ = Test.check "hdp.eq[THEN Eq_TrueI, simp del]: the rule of the package and its copy stay"
  (hd_count \<^context> 1 (nth (#2 hdp) 0));
val hdp_notes = length (Test.notes \<^context> "hdp");
\<close>

declare hdp.eq[THEN eqTrueI, simp del]

ML \<open>
val _ = hd_deleted_in_theory \<^context> hdp 0 hdp_notes "hdp.eq[THEN eqTrueI, simp del]";
val hdp_notes = length (Test.notes \<^context> "hdp");
\<close>

declare hdp.neg[THEN eqTrueI, simp del]

ML \<open>
val _ = hd_deleted_in_theory \<^context> hdp 1 hdp_notes "hdp.neg[THEN eqTrueI, simp del]";
val hdp_notes = length (Test.notes \<^context> "hdp");
\<close>

declare hdp.both[THEN eqTrueI, simp del]

ML \<open>
val _ = hd_deleted_in_theory \<^context> hdp 2 hdp_notes "hdp.both[THEN eqTrueI, simp del]";
val hdq_notes = length (Test.notes \<^context> "hdq");
\<close>

declare (in hdq) eq[THEN eqTrueI, simp del]

ML \<open>
val _ = hd_deleted_in_block \<^context> hdq 0 hdq_notes "(in hdq) eq[THEN eqTrueI, simp del]";
val hdq_notes = length (Test.notes \<^context> "hdq");
\<close>

declare (in hdq) neg[THEN eqTrueI, simp del]

ML \<open>
val _ = hd_deleted_in_block \<^context> hdq 1 hdq_notes "(in hdq) neg[THEN eqTrueI, simp del]";
val hdq_notes = length (Test.notes \<^context> "hdq");
\<close>

declare (in hdq) both[THEN eqTrueI, simp del]

ML \<open>
val _ = hd_deleted_in_block \<^context> hdq 2 hdq_notes "(in hdq) both[THEN eqTrueI, simp del]";
val _ = Test.check "after the deletions of eq, neg and both: the rules of rel and their copies stay"
  (hd_count \<^context> 1 (nth (#2 hdp) 3) andalso hd_count \<^context> 1 (nth (#2 hdq) 3));
val hdp_notes = length (Test.notes \<^context> "hdp");
val hdq_notes = length (Test.notes \<^context> "hdq");
\<close>

declare hdp.rel[THEN eqTrueI, simp del]

ML \<open>
val _ = hd_deleted_in_theory \<^context> hdp 3 hdp_notes "hdp.rel[THEN eqTrueI, simp del]";
\<close>

declare (in hdq) rel[THEN eqTrueI, simp del]

ML \<open>
val _ = hd_deleted_in_block \<^context> hdq 3 hdq_notes "(in hdq) rel[THEN eqTrueI, simp del]";
\<close>

text \<open>an assumption written at the meta level (\<equiv>, &&&) is stored as written, so that eqTrueI
  does not apply to it; [unfolded atomize_eq atomize_conj, THEN eqTrueI, simp del] first states
  it as the formula of HOL from which the package made its rule, and then deletes that rule and
  its copies, in a theory (hmp) and in a block (hmq)\<close>

consts hma :: nat  hmb :: nat  hmc :: nat  hmr :: "nat \<Rightarrow> nat"
  hna :: nat  hnb :: nat  hnc :: nat  hnr :: "nat \<Rightarrow> nat"

concept 'a hmp = u :: 'a + v :: 'a + w :: 'a + r :: "'a \<Rightarrow> 'a"
  + assumes me: "r u \<equiv> v" and mc: "r u = v &&& r v = w"

concept 'a hmq = u :: 'a + v :: 'a + w :: 'a + r :: "'a \<Rightarrow> 'a"
  + assumes me: "r u \<equiv> v" and mc: "r u = v &&& r v = w"

concept_instance hmpi: hmp where u = hma (transparent)  v = hmb (transparent)  w = hmc (transparent)  r = hmr (transparent)
  sorry

concept_instance hmqi: hmq where u = hna (transparent)  v = hnb (transparent)  w = hnc (transparent)  r = hnr (transparent)
  sorry

ML \<open>
(*the concept c with the rules of the package for me and mc, each with its copy at the instance*)
fun hm_rules c a b w r =
  let fun at x = c ^ "." ^ x ^ " ?\<S>" and app x = c ^ ".r ?\<S> (" ^ at x ^ ")" in
    [(app "u" ^ " = " ^ at "v", r ^ " " ^ a ^ " = " ^ b),
     (app "u" ^ " = " ^ at "v" ^ " \<and> " ^ app "v" ^ " = " ^ at "w",
      r ^ " " ^ a ^ " = " ^ b ^ " \<and> " ^ r ^ " " ^ b ^ " = " ^ w)]
    |> map (apply2 (fn s => s ^ " \<equiv> True"))
    |> pair c
  end;
val hmp = hm_rules "hmp" "hma" "hmb" "hmc" "hmr";
val hmq = hm_rules "hmq" "hna" "hnb" "hnc" "hnr";
val _ = Test.check "hmp, hmq: the rules of the package for me and mc and their copies are simp"
  (forall (hd_count \<^context> 1) (#2 hmp @ #2 hmq));
val _ = Test.check "hmp.me and hmp.mc are stored as written: eqTrueI does not apply to them"
  (not (exists (can (fn th => th RS @{thm eqTrueI})) @{thms hmp.me hmp.mc}));
val hmp_notes = length (Test.notes \<^context> "hmp");
\<close>

declare hmp.me[unfolded atomize_eq atomize_conj, THEN eqTrueI, simp del]

ML \<open>
val _ = hd_deleted_in_theory \<^context> hmp 0 hmp_notes
  "hmp.me[unfolded atomize_eq atomize_conj, THEN eqTrueI, simp del]";
val hmp_notes = length (Test.notes \<^context> "hmp");
\<close>

declare hmp.mc[unfolded atomize_eq atomize_conj, THEN eqTrueI, simp del]

ML \<open>
val _ = hd_deleted_in_theory \<^context> hmp 1 hmp_notes
  "hmp.mc[unfolded atomize_eq atomize_conj, THEN eqTrueI, simp del]";
val hmq_notes = length (Test.notes \<^context> "hmq");
\<close>

declare (in hmq) me[unfolded atomize_eq atomize_conj, THEN eqTrueI, simp del]

ML \<open>
val _ = hd_deleted_in_block \<^context> hmq 0 hmq_notes
  "(in hmq) me[unfolded atomize_eq atomize_conj, THEN eqTrueI, simp del]";
val hmq_notes = length (Test.notes \<^context> "hmq");
\<close>

declare (in hmq) mc[unfolded atomize_eq atomize_conj, THEN eqTrueI, simp del]

ML \<open>
val _ = hd_deleted_in_block \<^context> hmq 1 hmq_notes
  "(in hmq) mc[unfolded atomize_eq atomize_conj, THEN eqTrueI, simp del]";
\<close>

declare (in pointed) inside [iff del]

ML \<open>
val _ = Test.check "inside [iff del]: the rule of the package and its copy at pn are gone"
  (null (Test.simp_rules \<^context> "pointed.point ?\<S> \<in> pointed.carrier ?\<S> \<equiv> True") andalso
    null (Test.simp_rules \<^context> "3 \<in> {0..5} \<equiv> True"));
\<close>

text \<open>a deletion in the context of a concept finds the other own notes as a deletion in a
  theory does: another note of the same rewrite rule is taken back, so that its copies go too,
  and the theory can add it again; tag_stated itself was never a simp rule, so that no site
  holds a copy of it\<close>

consts tagd :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

lemma (in pointed) tag_stated: "tagd (pointed.carrier \<S>) (pointed.point \<S>)"
  sorry

lemma (in pointed) tag_eq [simp]: "tagd (pointed.carrier \<S>) (pointed.point \<S>) = True"
  sorry

ML \<open>
val _ = Test.check "tag_eq: its copy at pn is a simp rule"
  (length (Test.simp_rules \<^context> "tagd {0..5} 3 \<equiv> True") = 1);
val pointed_notes = length (Test.notes \<^context> "pointed");
\<close>

declare (in pointed) tag_stated [simp del]

ML \<open>
val _ = Test.check "tag_stated [simp del]: the rule of tag_eq is no simp rule"
  (null (Test.simp_rules \<^context> "tagd (pointed.carrier ?\<S>) (pointed.point ?\<S>)"));
val _ = Test.check "tag_stated [simp del]: the copy of tag_eq at pn is none"
  (null (Test.simp_rules \<^context> "tagd {0..5} 3"));
val _ = Test.check "tag_stated [simp del]: a note of tag_eq with the deletion, then that of tag_stated"
  (case drop pointed_notes (Test.notes \<^context> "pointed") of
    [{rule, sources = [src], ...}, {rule = rule', sources = [_], ...}] =>
      String.isSuffix "= True" (Test.shown \<^context> rule) andalso
        Concept_Import.is_deletion src andalso
        not (String.isSuffix "= True" (Test.shown \<^context> rule'))
  | _ => false);
\<close>

declare pointed.tag_eq [simp]

ML \<open>
val _ = Test.check "pointed.tag_eq [simp] in the theory after it: recorded, the copy at pn is back"
  (length (Test.simp_rules \<^context> "tagd {0..5} 3 \<equiv> True") = 1);
\<close>

text \<open>the same inside one command: the deletion takes back the note of a fact before it in the
  command, as in a theory\<close>

consts tage :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

lemma (in pointed) tage_eq: "tage (pointed.carrier \<S>) (pointed.point \<S>) = True"
  sorry

lemma (in pointed) tage_stated: "tage (pointed.carrier \<S>) (pointed.point \<S>)"
  sorry

declare (in pointed) tage_eq [simp] tage_stated [simp del]

ML \<open>
val _ = Test.check "tage_eq [simp] tage_stated [simp del] in one command: the rule is no simp rule"
  (null (Test.simp_rules \<^context> "tage (pointed.carrier ?\<S>) (pointed.point ?\<S>)"));
val _ = Test.check "tage_eq [simp] tage_stated [simp del] in one command: the copy at pn is none"
  (null (Test.simp_rules \<^context> "tage {0..5} 3"));
\<close>

text \<open>a restatement of an assumption of the header with other variable names is another rule
  to the simplifier: its deletion keeps the rule of the package, and the copies of it\<close>

consts rf0 :: "nat \<Rightarrow> nat \<Rightarrow> bool"

concept 'a rfx = r :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes rf_refl: "r x x"

concept_instance rfi: rfx
  where r = rf0 (transparent)
  sorry

lemma (in rfx) rf_refl_again: "rfx.r \<S> y y"
  sorry

ML \<open>
val _ = Test.check "rfx: the rule of the package and its copy at rfi are simp rules"
  (length (Test.simp_rules \<^context> "rfx.r ?\<S> ?x ?x \<equiv> True") = 1 andalso
    length (Test.simp_rules \<^context> "rf0 ?x ?x \<equiv> True") = 1);
\<close>

declare (in rfx) rf_refl_again [simp del]

ML \<open>
val _ = Test.check "rf_refl_again [simp del]: the rule of the package and its copy at rfi stay"
  (length (Test.simp_rules \<^context> "rfx.r ?\<S> ?x ?x \<equiv> True") = 1 andalso
    length (Test.simp_rules \<^context> "rf0 ?x ?x \<equiv> True") = 1);
\<close>

declare (in rfx) rf_refl [simp del]

ML \<open>
val _ = Test.check "rf_refl [simp del]: the rule of the package and its copy at rfi are gone"
  (null (Test.simp_rules \<^context> "rfx.r ?\<S> ?x ?x") andalso
    null (Test.simp_rules \<^context> "rf0 ?x ?x"));
\<close>


section \<open>Not done twice, through a refinement\<close>

text \<open>an instance in a concept is a site from its declaration: a site that reads the tables
  of the concept and of a refinement of it takes the rules of the group by one way, through the
  table of the ancestor; a deletion holds\<close>

concept 'a r0 = carrier :: "'a set" + f :: "'a \<Rightarrow> 'a"
  + assumes z: "x \<in> carrier \<Longrightarrow> f x = f x"

concept_instance (in r0) part: r0
  where carrier = A (transparent)  f = "r0.f \<S>" (transparent)
  if s: "A \<subseteq> r0.carrier \<S>"
  for A :: "'a set"
  sorry

concept 'a r1 = "'a r0"
  + assumes z1: "x \<in> carrier \<Longrightarrow> x \<in> carrier"

lemma (in r0) in_r [concept_export]: "x \<in> r0.carrier \<S> \<Longrightarrow> x \<in> r0.carrier \<S> \<or> False"
  sorry

consts tagr :: "'a r0 \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> bool"

lemma (in r0) early [simp]: "tagr \<S> (r0.carrier \<S>) (r0.f \<S> x) = True"
  sorry

text \<open>a rule deleted afterwards: a site declared later takes the addition and the deletion
  by one way\<close>

declare (in r0) early [simp del]

concept_instance rj: r1
  where carrier = "{3::nat}" (transparent)  f = Suc (transparent)
  sorry

ML \<open>
val _ = Test.check "rj: the deleted rule is no simp rule"
  (null (Test.simp_rules \<^context> "concept (r0.part rj"));
val _ = Test.check "rj: its copy has the declaration of one note, so it came by one way"
  (case
    Concept_Import.copies_at \<^theory> (the (Test.site \<^context> "rj"))
    |> filter (fn {copy, ...} =>
        Test.shown \<^context> copy =
          "concept (r0.part rj ?A) \<Longrightarrow> tagr (r0.part rj ?A) ?A (Suc ?x)")
   of
    [{sources, ...}] => length sources = 1
  | _ => false);
\<close>

concept_instance ri: r1
  where carrier = "{2::nat}" (transparent)  f = Suc (transparent)
  sorry

lemma (in r0) rs [intro]: "x \<in> r0.carrier \<S> \<Longrightarrow> tagr \<S> (r0.carrier \<S>) (r0.f \<S> x)"
  sorry

ML \<open>
val _ = Test.check "ri: one copy of the rule at part"
  (length (Facts.dest_static false [] (Global_Theory.facts_of \<^theory>)
    |> filter (fn (name, ths) =>
        String.isPrefix "Import_Test.ri." name andalso
          exists (String.isSuffix "concept (r0.part ri ?A); ?x \<in> ?A\<rbrakk> \<Longrightarrow> ?x \<in> ?A" o
            Test.shown \<^context>) ths)) = 1);
val _ = Test.check "ri: its name by the way through the table of the ancestor"
  (Test.fact \<^context> "ri.r0.part.r0.in_r" "concept (r0.part ri ?A)" andalso
    not (can (Proof_Context.get_thms \<^context>) "ri.r1.part.r0.in_r"));
val _ = Test.check "ri: one rule of the later rule at part"
  (Test.classical_rules \<^context> "concept (r0.part ri" =
    ["\<lbrakk>concept (r0.part ri ?A); ?x \<in> ?A\<rbrakk> \<Longrightarrow> tagr (r0.part ri ?A) ?A (Suc ?x)"]);
\<close>

text \<open>a view of the refinement declared afterwards: one note of its host for each rule of the
  group\<close>

concept 'a r2 = carrier :: "'a set" + g :: "'a \<Rightarrow> 'a"
  + v1: "'a r1" where carrier = carrier  f = g

ML \<open>
fun part_notes ctxt text =
  filter (fn {rule, ...} =>
    let val shown = Test.shown ctxt rule
    in String.isSubstring "concept (r0.part (r2.v1" shown andalso String.isSubstring text shown end)
    (Test.notes ctxt "r2");
(*in_r, the addition and the deletion of early, rs: their notes end so*)
fun ending ctxt text =
  filter (fn {rule, ...} => String.isSuffix text (Test.shown ctxt rule)) (part_notes ctxt "");
val _ = Test.check "r2.v1: one note of its host for each rule at part"
  (length (ending \<^context> "?x \<in> ?A\<rbrakk> \<Longrightarrow> ?x \<in> ?A") = 1 andalso
    (case
      List.partition (String.isSubstring "?x \<in> ?A" o Test.shown \<^context> o #rule)
        (ending \<^context> " ?A (r2.g ?\<S> ?x)")
     of
      ([_], [_, _]) => true
    | _ => false));
\<close>

text \<open>use_concept at a fixed parameter: on the ancestor first, then on the
  refinement; the second call takes the group at part no more\<close>

concept_instance rk: r1
  where carrier = "{k}" (transparent)  f = Suc (transparent)
  for k :: nat
  sorry

lemma True
proof -
  use_concept K1: "r0 (rk 3)" by concept_fact
  use_concept K2: "r1 (rk 3)" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept: the copy at part by the first call"
      (Test.fact \<^context> "K1.r0.part.r0.in_r" "concept (r0.part (rk 3) ?A)");
    val _ = Test.check "use_concept: the second call takes the group at part no more"
      (not (can (Proof_Context.get_thms \<^context>) "K2.r1.part.r0.in_r") andalso
        not (can (Proof_Context.get_thms \<^context>) "K2.part.r0.in_r"));
  \<close>
  show ?thesis ..
qed

text \<open>a call above a site, at a refinement of the concept of an instance in it: the note is
  one that the site has declared, so nothing is declared\<close>

concept 'a s0 = carrier :: "'a set" + f :: "'a \<Rightarrow> 'a"
  + assumes z: "x \<in> carrier \<Longrightarrow> f x = f x"

concept_instance (in s0) part: s0
  where carrier = A (transparent)  f = "s0.f \<S>" (transparent)
  if s: "A \<subseteq> s0.carrier \<S>"
  for A :: "'a set"
  sorry

concept 'a s1 = "'a s0"
  + assumes z1: "x \<in> carrier \<Longrightarrow> x \<in> carrier"

consts tagq :: "'a s0 \<Rightarrow> 'a \<Rightarrow> bool"

lemma (in s0) ss [intro]: "x \<in> s0.carrier \<S> \<Longrightarrow> tagq \<S> (s0.f \<S> x)"
  sorry

concept_instance sk: s1
  where carrier = "{k}" (transparent)  f = Suc (transparent)
  for k :: nat
  sorry

ML \<open>
val _ = Test.check "sk: the site has declared the rule at part"
  (length (Test.classical_rules \<^context> "concept (s0.part (sk ?k)") = 1);
\<close>

lemma True
proof -
  use_concept "s1 (sk 3)" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept above a site, at a refinement: nothing"
      (null (Test.classical_rules \<^context> "concept (s0.part (sk 3)"));
  \<close>
  show ?thesis ..
qed

declare (in r0) rs [rule del]

ML \<open>
val _ = Test.check "ri: the deletion holds" (null (Test.classical_rules \<^context> "concept (r0.part ri"));
\<close>


section \<open>A view declared after an instance in its concept, while there is no rule\<close>

text \<open>the view has the group from its declaration (5.3, "kept complete", what is recorded):
  the rule that comes later reaches w4 by the view\<close>

concept 'a m4 = carrier :: "'a set"
  + assumes z: "x \<in> carrier \<Longrightarrow> x \<in> carrier"

concept_instance (in m4) p: m4
  where carrier = A (transparent)
  if s: "A \<subseteq> m4.carrier \<S>"
  for A :: "'a set"
  sorry

concept 'a w4 = carrier :: "'a set" + v: "'a m4" where carrier = carrier

lemma (in m4) r4 [concept_export]: "x \<in> m4.carrier \<S> \<Longrightarrow> x \<in> m4.carrier \<S> \<or> False"
  sorry

ML \<open>
local
  fun ends s name = String.isSuffix ("." ^ s) (hd (space_explode " " name));
  val at_p =
    filter (fn {rule, ...} => String.isSubstring "concept (m4.p (w4.v" (Test.shown \<^context> rule))
      (Test.notes \<^context> "w4");
in
val _ = Test.check "w4: the rule at p came by the view"
  (case at_p of
    [{id = Concept_Import.Made (n1, Concept_Import.Made (n2, Concept_Import.Own _)), ...}] =>
      ends "w4.v" n1 andalso ends "m4.p" n2
  | _ => false);
end
\<close>


section \<open>A marked rule that is marked again\<close>

declare (in monoid) twice [concept_export]

concept_instance zh: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

ML \<open>
val _ = Test.check "zh.twice is one theorem" (Test.fact \<^context> "zh.twice" "0 + (0 + ?x) = ?x");
\<close>


section \<open>The texts of the commands\<close>

ML \<open>
val _ = Test.check "use_concept: a name with two propositions"
  (String.isSubstring "Every name is followed by exactly one proposition"
    (Test.error_of \<^theory>
      "lemma True\nproof -\n  use_concept K: \"monoid zint\" \"monoid zint\""));
\<close>

text \<open>where the position in a text points: each part of the input on a line of its own\<close>

ML \<open>
val _ = Test.check "the position of a second proposition after a name: that proposition"
  (String.isSubstring "Bad syntax (line 4)"
    (Test.error_of \<^theory>
      "lemma True\nproof -\n  use_concept K: \"monoid zint\"\n    \"monoid zint\""));
\<close>


section \<open>use_concept\<close>

text \<open>in a proof: the fact is proved and extracted, then the rules of its concept are
  imported at its structure term, to the end of the block; nothing for a structure that a
  site of the theory has.  scaled is a site with a parameter: the call leaves out what it has
  declared, and binds the marked rules by their names\<close>

concept_instance scaled: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "\<lambda>x y. x + y - 2 * k" (transparent)  one = "2 * k" (transparent)
  for k :: int
  by auto

lemma "(x::int) + 2 * 3 - 2 * 3 = x"
proof -
  ML_val \<open>
    val _ = Test.check "use_concept: before it no such simp rule"
      (null (Test.simp_rules \<^context> "+ 2 * 3 - 2 * 3 \<equiv>"));
  \<close>
  use_concept K: "monoid (scaled 3)" and "monoid zint"
    by concept_fact+
  ML_val \<open>
    val _ = Test.check "use_concept: the fact by its name"
      (Test.fact \<^context> "K" "monoid (scaled 3)");
    val _ = Test.check "use_concept: no copy of a simp rule that the site above declares"
      (null (Test.simp_rules \<^context> "+ 2 * 3 - 2 * 3 \<equiv>"));
    val _ = Test.check "use_concept: the copy of a marked rule by the name of the fact"
      (Test.fact \<^context> "K.twice" "2 * 3 + (2 * 3 + ?x - 2 * 3) - 2 * 3 = ?x");
  \<close>
  use_concept K2: "monoid (scaled 3)" and K3: "monoid zint"
    by concept_fact+
  ML_val \<open>
    val _ = Test.check "use_concept: a group that the proof has taken is not taken again"
      (not (can (Proof_Context.get_thms \<^context>) "K2.twice"));
    val _ = Test.check "use_concept: a group that a site of the theory has is not taken"
      (not (can (Proof_Context.get_thms \<^context>) "K3.twice") andalso
        Test.fact \<^context> "K3" "monoid zint");
  \<close>
  show ?thesis by simp
qed

text \<open>on an instance in a concept: its rules, also those that have been through such an
  instance (the owner, 2026-12-06)\<close>

lemma
  fixes M :: "int monoid" and A :: "int set"
  assumes sub [extract_concepts]: "concept (monoid.sub M A)"
  shows "monoid.one M \<in> A"
proof -
  use_concept S: "monoid (monoid.sub M A)" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept on an instance in a concept: its marked rule by name"
      (Test.fact \<^context> "S.twice" "?x \<in> A");
    val _ = Test.check "use_concept on an instance in a concept: a rule through such an instance"
      (Test.fact \<^context> "S.sub.twice" "concept (monoid.sub (monoid.sub M A) ?H)");
    val _ = Test.check
      "use_concept on an instance in a concept: no copy of a rule that matches on the host, a monoid in the proof"
      (null (filter (String.isSubstring "\<in> A") (Test.simp_rules \<^context> "monoid.mult M")));
  \<close>
  show ?thesis by (rule monoid.sub.one_in[OF sub])
qed

text \<open>the same with a rule of comm_monoid: it matches on the host M, so the call asks in the
  proof whether M is a comm_monoid; where the proof has it, no copy, else the copy\<close>

lemma
  fixes M :: "int monoid" and A :: "int set"
  assumes c [extract_concepts]: "comm_monoid (monoid.sub M A)"
    and m [extract_concepts]: "comm_monoid M"
  shows True
proof -
  use_concept "comm_monoid (monoid.sub M A)" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept: no copy of a rule of comm_monoid on the host, a comm_monoid in the proof"
      (null (filter (String.isSubstring "\<in> A")
        (Test.simp_rules \<^context> "monoid.mult M (monoid.mult M (monoid.one M)")));
  \<close>
  show ?thesis ..
qed

lemma
  fixes M :: "int monoid" and A :: "int set"
  assumes c [extract_concepts]: "comm_monoid (monoid.sub M A)"
  shows True
proof -
  use_concept "comm_monoid (monoid.sub M A)" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept: the copy of that rule where the host is no comm_monoid in the proof"
      (length (filter (String.isSubstring "\<in> A")
        (Test.simp_rules \<^context> "monoid.mult M (monoid.mult M (monoid.one M)")) = 1);
  \<close>
  show ?thesis ..
qed

text \<open>a fact with a premise: where the call asks, the premise is taken apart, and a rule of
  concept extraction of the theory gives comm_monoid M from it, so no copy; with a premise that
  does not give it, the copy\<close>

consts cmp :: "'a monoid \<Rightarrow> bool"

lemma cmp_comm_monoid [concept_extraction]: "cmp M \<Longrightarrow> comm_monoid M"
  sorry

lemma
  fixes M :: "int monoid" and A :: "int set"
  shows True
proof -
  use_concept "cmp M \<Longrightarrow> comm_monoid (monoid.sub M A)" sorry
  ML_val \<open>
    val _ = Test.check "use_concept on a fact with a premise that gives the host a comm_monoid: no copy"
      (null (filter (String.isSubstring "\<in> A")
        (Test.simp_rules \<^context> "monoid.mult M (monoid.mult M (monoid.one M)")));
  \<close>
  show ?thesis ..
qed

lemma
  fixes M :: "int monoid" and A :: "int set"
  shows True
proof -
  use_concept "monoid M \<Longrightarrow> comm_monoid (monoid.sub M A)" sorry
  ML_val \<open>
    val _ = Test.check "use_concept on a fact with a premise that does not: the copy"
      (length (filter (String.isSubstring "\<in> A")
        (Test.simp_rules \<^context> "monoid.mult M (monoid.mult M (monoid.one M)")) = 1);
  \<close>
  show ?thesis ..
qed

text \<open>the fact has a hypothesis with a free variable by the name of a variable of a rule\<close>

lemma
  fixes M :: "int monoid" and A :: "int set" and x :: int
  assumes sub [extract_concepts]: "concept (monoid.sub M A)" and xA: "x \<in> A"
  shows "monoid.mult M (monoid.one M) (monoid.mult M (monoid.one M) x) = x"
proof -
  use_concept S: "monoid (monoid.sub M A)" using xA by concept_fact
  ML_val \<open>
    val th = @{thm S.twice};
    val _ = Test.check "use_concept: a hypothesis with x, a rule with ?x"
      (Test.fact \<^context> "S.twice" "?x \<in> A" andalso
        exists (fn hyp => String.isSubstring "x \<in> A" (Test.shown_term \<^context> hyp)) (Thm.hyps_of th));
  \<close>
  show ?thesis by (rule S.twice[OF xA])
qed

text \<open>a simp rule whose premise of its own has a variable that its left side lacks is declared as
  it is written, at an instance and by use_concept: the simplifier gives that variable its value
  from the facts at hand, as it does for the rule itself\<close>

concept 'a am = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

lemma (in am) am_one_sub [simp]: "x \<in> A \<Longrightarrow> A \<subseteq> carrier \<Longrightarrow> mult x one = x"
  sorry

concept_instance (in am) asub: am
  where carrier = H (transparent)  mult = mult (transparent)  one = one (transparent)
  if h: "H \<subseteq> carrier"
  for H :: "'a set"
  sorry

typedecl atk
consts akc :: "atk set"  akm :: "atk \<Rightarrow> atk \<Rightarrow> atk"  ak1 :: atk
concept_instance ak: am where carrier = akc (transparent)  mult = akm (transparent)  one = ak1 (transparent)
  sorry

ML \<open>
val _ = Test.check "ak: the copy of a simp rule whose premise has a variable that its left side lacks is declared"
  (Test.simp_copy \<^context> "ak" "\<lbrakk>?x \<in> ?A; ?A \<subseteq> akc\<rbrakk> \<Longrightarrow> akm ?x ak1 = ?x");
val _ = Test.check "ak: simp proves the goal of the rule with the facts at hand"
  (Test.by_simp \<^context> "x \<in> A \<Longrightarrow> A \<subseteq> akc \<Longrightarrow> akm x ak1 = x");
\<close>

lemma
  fixes H :: "atk set"
  assumes h [extract_concepts]: "am (am.asub ak H)"
  shows True
proof -
  use_concept "am (am.asub ak H)" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept: such a copy at a subset of akc is declared"
      (length (filter (String.isSubstring "\<subseteq> H") (Test.simp_rules \<^context> "ak1 \<equiv>")) = 1);
    val _ = Test.check "use_concept: simp uses it"
      (Test.by_simp \<^context> "x \<in> B \<Longrightarrow> B \<subseteq> H \<Longrightarrow> akm x ak1 = x");
  \<close>
  show ?thesis ..
qed

text \<open>a simp or iff copy is not declared where a rewrite rule of it has in its right side a
  variable that its left side lacks, every such variable in a premise of the rule's own, and no
  rewrite rule of the rule as it was written has one: the rewriting at the site has taken the
  variable out of the left side.  The copy keeps its name.  At an instance whose fields drop an
  argument the left unit becomes such a copy, which would rewrite 0 to a value that the solver
  finds, and so loop; with a parameter in the premise, no site and no use_concept declares it\<close>

concept 'a lxm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes unit [simp]: "one \<in> carrier" "x \<in> carrier \<Longrightarrow> mult one x = x" "x \<in> carrier \<Longrightarrow> mult x one = x"

concept_instance lxz: "'a::zero lxm"
  where carrier = "{0}" (transparent)  mult = "\<lambda>x y. 0" (transparent)  one = "0" (transparent)
  by auto

ML \<open>
val _ = Test.check "lxz: the copy of the left unit is bound by its name, and no simp rule"
  (exists (fn th => Test.shown \<^context> th = "?x \<in> {0} \<Longrightarrow> 0 = ?x")
      (Proof_Context.get_thms \<^context> "lxz.lxm.unit") andalso
    not (Test.has \<^context> "lxz" "= ?x") andalso
    null (Test.simp_rules \<^context> "\<in> {0} \<Longrightarrow> 0 \<equiv>"));
val _ = Test.check "lxz: simp proves a goal with a 0"
  (Test.by_simp \<^context> "(x::int) + 0 = x");
\<close>

consts lxpc :: "nat \<Rightarrow> nat set"

concept_instance lxp: "nat lxm"
  where carrier = "lxpc n" (transparent)  mult = "\<lambda>x y. 0" (transparent)  one = "0" (transparent)
  for n :: nat
  sorry

ML \<open>
val _ = Test.check "lxp: with a parameter in the premise, no simp rule at the site"
  (null (Test.simp_rules \<^context> "\<in> lxpc ?n \<Longrightarrow> 0 \<equiv>"));
\<close>

lemma True
proof -
  use_concept "lxm (lxp 3)" by concept_fact
  ML_val \<open>
    val _ = Test.check "lxp: none after use_concept either"
      (null (Test.simp_rules \<^context> "\<in> lxpc 3 \<Longrightarrow> 0 \<equiv>"));
  \<close>
  show ?thesis ..
qed

text \<open>a rule written with such a variable keeps its declaration: its copy is a simp rule.  A
  variable that the site takes out of the left side and that neither side keeps is not looked
  at: the copy is a simp rule, and simp uses it with a fact at hand\<close>

concept 'a lxg = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a + inv :: "'a \<Rightarrow> 'a"
  + assumes inv_unique [simp]:
    "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = one \<Longrightarrow> inv x = y"

typedecl lxt
consts lxt0 :: lxt  lxtp :: "lxt \<Rightarrow> lxt \<Rightarrow> lxt"  lxtn :: "lxt \<Rightarrow> lxt"

concept_instance lxi: "lxt lxg"
  where carrier = "UNIV" (transparent)  mult = lxtp (transparent)  one = lxt0 (transparent)
    inv = lxtn (transparent)
  sorry

concept 'a lxa = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + zero :: 'a
  + assumes absorb [simp]: "x \<in> carrier \<Longrightarrow> mult zero x = zero"

definition lxkc :: "nat set" where "lxkc = {0, 1}"
definition lxkz :: "nat \<Rightarrow> nat" where "lxkz n = 0"

concept_instance lxb: "nat lxa"
  where carrier = "lxkc" (transparent)  mult = "\<lambda>x y. lxkz x" (transparent)  zero = "0" (transparent)
  by (auto simp: lxkz_def)

ML \<open>
val _ = Test.check "lxi: the copy of a rule written with such a variable is a simp rule"
  (Test.simp_copy \<^context> "lxi" "lxtp ?x ?y = lxt0 \<Longrightarrow> lxtn ?x = ?y");
val _ = Test.check "lxb: a variable left in a premise only: a simp rule"
  (Test.simp_copy \<^context> "lxb" "?x \<in> lxkc \<Longrightarrow> lxkz 0 = 0");
val _ = Test.check "lxb: simp uses it with a fact at hand"
  (Test.by_simp \<^context> "(a::nat) \<in> lxkc \<Longrightarrow> lxkz 0 = 0");
\<close>

text \<open>through a view whose where clause takes the variable out of the left side: the note goes to
  the host, and neither the view nor an instance of the host declares it, as the copy is compared
  with the rule as it was written, not with the view's copy\<close>

concept 'a lxv = carrier :: "'a set" + lk :: 'a
  + v: "'a lxm" where carrier = carrier  mult = "\<lambda>x y. lk"  one = lk

concept_instance lxvz: "'a::zero lxv"
  where carrier = "{0}" (transparent)  lk = "0" (transparent)
  by auto

ML \<open>
val _ = Test.check "lxv.v: the copy of the left unit goes to the host and is not declared"
  (Test.passed_on \<^context> "lxv" "= ?x" andalso not (Test.has \<^context> "lxv.v" "= ?x"));
val _ = Test.check "lxvz: not declared at an instance of the host"
  (not (Test.has \<^context> "lxvz" "= ?x") andalso
    null (Test.simp_rules \<^context> "\<in> {0} \<Longrightarrow> 0 \<equiv>"));
\<close>

text \<open>the copy without a premise: the variable that its left side lacks is in no premise of its
  own, so it is not of that kind, and it is declared; simp gets no rule that rewrites ()\<close>

concept_instance lxu: "unit lxm"
  where carrier = "UNIV" (transparent)  mult = "\<lambda>x y. ()" (transparent)  one = "()" (transparent)
  by auto

ML \<open>
val _ = Test.check "lxu: the copy without a premise is declared, and simp gets no rule that rewrites ()"
  (Test.holds \<^context> "lxu" "() = ?x" andalso
    not (exists (fn (_, th) =>
        (case try (Logic.dest_equals o Logic.strip_imp_concl o Thm.prop_of) th of
          SOME (lhs, _) => lhs aconv \<^term>\<open>()\<close>
        | NONE => false))
      (Simplifier.dest_simps (Simplifier.simpset_of \<^context>))));
\<close>

text \<open>a variable of the right side that only a concept premise has is not counted: at a nested
  concept instance the equation is not declared, as a match shows no structure, it goes to the
  host, and an instance of the host declares it\<close>

concept 'a lxq = carrier :: "'a set" + lone :: 'a + lpt :: 'a
  + assumes lone_lpt [simp]: "lone = lpt"

consts lxk0 :: nat  lxf0 :: "'a \<Rightarrow> nat"

concept 'a lxh = carrier :: "'a set" + ltop :: 'a

concept_instance (in lxh) lxn: "nat lxq"
  where carrier = "{lxk0}" (transparent)  lone = "lxk0" (transparent)
    lpt = "lxf0 (lxh.ltop \<S>)" (transparent)
  sorry

concept_instance lxhi: "nat lxh"
  where carrier = "UNIV" (transparent)  ltop = "7" (transparent)
  sorry

ML \<open>
val _ = Test.check "lxh.lxn: the equation is not declared at the nested concept instance, and goes to the host"
  (let fun equation s = String.isSubstring "lxk0 = lxf0" s andalso not (String.isSubstring "True" s) in
    not (exists equation (Test.copies \<^context> "lxh.lxn")) andalso
    (Test.notes \<^context> "lxh" |> exists (fn {rule, origin, ...} =>
      is_some origin andalso equation (Test.shown \<^context> rule)))
  end);
val _ = Test.check "lxhi: an instance of the host declares it"
  (length (Test.simp_rules \<^context> "lxk0 \<equiv> lxf0 7") = 1);
\<close>

text \<open>a rule marked concept_export gets its declaration as written, the user answering for it\<close>

concept 'a lxe = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

lemma (in lxe) lx_marked [concept_export, simp]: "x \<in> carrier \<Longrightarrow> mult one (mult one x) = x"
  sorry

typedecl lxs
consts lxs0 :: lxs

concept_instance lxem: "lxs lxe"
  where carrier = "{lxs0}" (transparent)  mult = "\<lambda>x y. lxs0" (transparent)  one = "lxs0" (transparent)
  sorry

ML \<open>
val _ = Test.check "lxem: the marked copy is declared as written"
  (Test.simp_copy \<^context> "lxem" "?x \<in> {lxs0} \<Longrightarrow> lxs0 = ?x");
\<close>

text \<open>an iff rule is judged whole: at lxz its copy is bound by its name, and neither half is
  declared\<close>

lemma (in lxm) lx_iff [iff]: "x \<in> carrier \<Longrightarrow> (mult one x = one) = (x = one)"
  sorry

ML \<open>
val _ = Test.check "lxz: the copy of an iff rule is bound by its name, and neither a simp rule nor a classical rule"
  (Test.fact \<^context> "lxz.lxm.lx_iff" "?x \<in> {0} \<Longrightarrow> (0 = 0) = (?x = 0)" andalso
    not (Test.has \<^context> "lxz" "(0 = 0) = (?x = 0)") andalso
    null (Test.simp_rules \<^context> "\<in> {0} \<Longrightarrow> 0 = 0 \<equiv>") andalso
    null (Test.classical_rules \<^context> "; ?x \<in> {0}\<rbrakk> \<Longrightarrow>"));
\<close>

text \<open>a simp, iff or intro copy is not declared where a rule that the tool makes of it matches a
  premise of the copy's own and no rule that the tool makes of the rule as it was written does:
  the tool, solving that premise, would try the copy again.  The copy keeps its name.  At the unit
  group of a monoid the premise of the copy of the law of lyU is its own left side one unit group
  higher, so simp would climb the unit groups to simp_depth_limit.  The host gets no note of it, so
  a global instance of the host whose rewrites change the set does not get it either; use_concept
  at a fixed structure declares it\<close>

concept 'a lys = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a lym = "'a lys" + one :: 'a
concept 'a lyg = "'a lym" + inv :: "'a \<Rightarrow> 'a"

consts lyU :: "'a lym \<Rightarrow> 'a set"  lyinv :: "'a lym \<Rightarrow> 'a \<Rightarrow> 'a"

lemma (in lym) U_closed [simp]: "x \<in> lyU \<S> \<Longrightarrow> x \<in> carrier" sorry

concept_instance (in lym) units: lyg
  where carrier = "lyU \<S>" (transparent) mult = mult (transparent) one = one (transparent)
    inv = "lyinv \<S>" (transparent)
  sorry

typedecl lyk
consts lykc :: "lyk set"  lykm :: "lyk \<Rightarrow> lyk \<Rightarrow> lyk"  lyk1 :: lyk  lykU :: "lyk set"

concept_instance lykr: lym
  where carrier = lykc (transparent) mult = lykm (transparent) one = lyk1 (transparent)
  rewrites u: "lyU lykr = lykU"
  sorry

ML \<open>
val _ = Test.check "lym.units: the copy is bound by its name, no simp rule, and no note of lym"
  (Test.fact \<^context> "lym.units.lym.U_closed" "?x \<in> lyU (lyg.lym (lym.units ?S))" andalso
    null (Test.simp_rules \<^context> "lyU (lyg.lym (lym.units ?S))") andalso
    not (Test.passed_on \<^context> "lym" "\<in> lyU (lyg.lym (lym.units"));
val _ = Test.check "lykr: the copy of the law is a simp rule; the one through lym.units is neither held nor a simp rule, and has no name"
  (Test.simp_copy \<^context> "lykr" "?x \<in> lykU \<Longrightarrow> ?x \<in> lykc" andalso
    not (Test.has \<^context> "lykr" "lym.units lykr") andalso
    null (Test.simp_rules \<^context> "lym.units lykr") andalso
    Test.unnamed \<^context> "lykr.lym.units.lym.U_closed");
\<close>

lemma
  fixes M :: "'a lym" and z :: 'a
  assumes M [extract_concepts]: "lym M"
  shows True
proof -
  ML_val \<open>
    (*39 visits; 133887 where the copy is declared (2026-12-31)*)
    val _ = Test.check "lym.units: simp ends on a false membership within 2000 visits"
      (is_some (Simp_Visits.limited 2000 (fn ctxt =>
          SINGLE (asm_full_simp_tac ctxt 1) (Goal.init \<^cprop>\<open>z \<in> lys.carrier (lym.lys M)\<close>))
        \<^context>));
    val _ = Test.check "lym.units: simp does not prove a membership one unit group up"
      (not (Test.by_simp \<^context> "z \<in> lyU (lyg.lym (lym.units M)) \<Longrightarrow> z \<in> lyU M"));
  \<close>
  use_concept "lyg (lym.units M)" by concept_fact
  ML_val \<open>
    val _ = Test.check "lym.units: use_concept at a fixed structure declares the copy"
      (Test.by_simp \<^context> "z \<in> lyU (lyg.lym (lym.units M)) \<Longrightarrow> z \<in> lyU M");
  \<close>
  show ?thesis ..
qed

text \<open>the same law declared intro: the copy at the unit group is no classical rule, and keeps its
  name; lykr's copy of the law is one\<close>

declare (in lym) U_closed [intro]

ML \<open>
val _ = Test.check "lym.units: the copy of the law declared intro is no classical rule, and keeps its name; lykr's copy of the law is one"
  (not (null (Test.classical_rules \<^context> "?x \<in> lykU \<Longrightarrow> ?x \<in> lykc")) andalso
    null (Test.classical_rules \<^context> "lyU (lyg.lym (lym.units ?S))") andalso
    Test.fact \<^context> "lym.units.lym.U_closed" "?x \<in> lyU (lyg.lym (lym.units ?S))");
\<close>

text \<open>a rule written so keeps its declaration at the sites, as its own left side matches its
  premise too\<close>

concept 'a lyp = A :: "'a set" + f :: "'a \<Rightarrow> 'a"
  + assumes pre_A [simp]: "f x \<in> A \<Longrightarrow> x \<in> A"
concept 'a lyq = B :: "'a set" + g :: "'a \<Rightarrow> 'a"
  + v: "'a lyp" where A = B f = g

consts lypc :: "nat set"  lypf :: "nat \<Rightarrow> nat"

concept_instance lyp1: "nat lyp"
  where A = lypc (transparent) f = lypf (transparent)
  sorry

ML \<open>
val _ = Test.check "lyp1, lyq.v: a rule written so keeps its declaration"
  (Test.simp_copy \<^context> "lyp1" "lypf ?x \<in> lypc \<Longrightarrow> ?x \<in> lypc" andalso
    Test.simp_copy \<^context> "lyq.v" "\<lbrakk>lyq ?\<S>; lyq.g ?\<S> ?x \<in> lyq.B ?\<S>\<rbrakk> \<Longrightarrow> ?x \<in> lyq.B ?\<S>");
\<close>

text \<open>a global instance that gives two fields one value: a premise equal to the conclusion, which
  the simpset leaves out in any case, so that only what the site holds tells; a premise that is an
  instance of the conclusion by the rule's own variable; and premises in which it is one by a bound
  variable (simp) or a parameter (intro).  No copy is declared, each is named\<close>

concept 'a lye = A :: "'a set" + B :: "'a set" + g :: "'a \<Rightarrow> 'a"
  + assumes in_B [simp]: "x \<in> A \<Longrightarrow> x \<in> B"
    and pre_B [simp]: "g x \<in> A \<Longrightarrow> x \<in> B"

lemma (in lye) all_B [simp]: "\<forall>y. g y \<in> A \<Longrightarrow> x \<in> B" sorry
lemma (in lye) par_B [intro]: "(\<And>y. g y \<in> A) \<Longrightarrow> x \<in> B" sorry

consts lyec :: "nat set"  lyeg :: "nat \<Rightarrow> nat"

concept_instance lye1: "nat lye"
  where A = lyec (transparent) B = lyec (transparent) g = lyeg (transparent)
  sorry

ML \<open>
val _ = Test.check "lye1: a premise equal to the conclusion: named, not held"
  (Test.fact \<^context> "lye1.lye.in_B" "?x \<in> lyec \<Longrightarrow> ?x \<in> lyec" andalso
    not (Test.holds \<^context> "lye1" "?x \<in> lyec \<Longrightarrow> ?x \<in> lyec"));
val _ = Test.check "lye1: a premise that is an instance of the conclusion by the rule's variable: named, not declared"
  (Test.fact \<^context> "lye1.lye.pre_B" "lyeg ?x \<in> lyec \<Longrightarrow> ?x \<in> lyec" andalso
    not (Test.holds \<^context> "lye1" "lyeg ?x \<in> lyec \<Longrightarrow> ?x \<in> lyec") andalso
    null (Test.simp_rules \<^context> "lyeg ?x \<in> lyec"));
val _ = Test.check "lye1: a bound variable in the premise: the simp copy is named, neither held nor a simp rule"
  (Test.fact \<^context> "lye1.lye.all_B" "\<forall>y. lyeg y \<in> lyec \<Longrightarrow> ?x \<in> lyec" andalso
    not (Test.has \<^context> "lye1" "\<forall>y. lyeg y") andalso
    null (Test.simp_rules \<^context> "\<forall>y. lyeg y"));
val _ = Test.check "lye1: a parameter in the premise: the intro copy is named, neither held nor a classical rule"
  (Test.fact \<^context> "lye1.lye.par_B" "(\<And>y. lyeg y \<in> lyec) \<Longrightarrow> ?x \<in> lyec" andalso
    not (Test.has \<^context> "lye1" "\<And>y. lyeg y") andalso
    null (Test.classical_rules \<^context> "\<And>y. lyeg y"));
\<close>

text \<open>through a view: where the view gives the two fields one value, its copy matches its premise
  and the rule as written does not, so the view declares nothing and the host gets the note; at an
  instance of the host the copy is not declared either, as it is compared with the rule as written
  and not with the view's copy, which matches its premise too.  A view that keeps the fields apart
  declares its copy; an instance of its host that gives both one value does not\<close>

concept 'a lyv = A :: "'a set" + B :: "'a set" + g :: "'a \<Rightarrow> 'a"
  + assumes vb [simp]: "g x \<in> A \<Longrightarrow> x \<in> B"
concept 'a lyvh = C :: "'a set" + h :: "'a \<Rightarrow> 'a"
  + v: "'a lyv" where A = C B = C g = h
concept 'a lyvk = C :: "'a set" + D :: "'a set" + h :: "'a \<Rightarrow> 'a"
  + w: "'a lyv" where A = C B = D g = h

consts lyvc :: "nat set"  lyvg :: "nat \<Rightarrow> nat"  lywc :: "nat set"  lywg :: "nat \<Rightarrow> nat"

concept_instance lyv1: "nat lyvh"
  where C = lyvc (transparent) h = lyvg (transparent)
  sorry

concept_instance lyw1: "nat lyvk"
  where C = lywc (transparent) D = lywc (transparent) h = lywg (transparent)
  sorry

ML \<open>
val _ = Test.check "lyvh.v: the copy is not declared at the view, and goes to the host"
  (not (Test.has \<^context> "lyvh.v" "lyvh.h ?\<S> ?x") andalso
    Test.passed_on \<^context> "lyvh" "lyvh.h ?\<S> ?x \<in> lyvh.C ?\<S>");
val _ = Test.check "lyv1: not declared at an instance of the host, the copy compared with the rule as written"
  (Test.fact \<^context> "lyv1.lyvh.v.lyv.vb" "lyvg ?x \<in> lyvc \<Longrightarrow> ?x \<in> lyvc" andalso
    not (Test.holds \<^context> "lyv1" "lyvg ?x \<in> lyvc \<Longrightarrow> ?x \<in> lyvc") andalso
    null (Test.simp_rules \<^context> "lyvg ?x \<in> lyvc"));
val _ = Test.check "lyvk.w: declared at a view that keeps the fields apart"
  (Test.simp_copy \<^context> "lyvk.w"
    "\<lbrakk>lyvk ?\<S>; lyvk.h ?\<S> ?x \<in> lyvk.C ?\<S>\<rbrakk> \<Longrightarrow> ?x \<in> lyvk.D ?\<S>");
val _ = Test.check "lyw1: named, not declared at an instance of the host that gives both fields one value"
  (Test.fact \<^context> "lyw1.lyvk.w.lyv.vb" "lywg ?x \<in> lywc \<Longrightarrow> ?x \<in> lywc" andalso
    not (Test.holds \<^context> "lyw1" "lywg ?x \<in> lywc \<Longrightarrow> ?x \<in> lywc") andalso
    null (Test.simp_rules \<^context> "lywg ?x \<in> lywc"));
\<close>

text \<open>an iff rule is judged whole: neither half of its copy is declared, and it keeps its name; a
  rule marked concept_export gets its declaration as written\<close>

concept 'a lyi = A :: "'a set" + B :: "'a set" + g :: "'a \<Rightarrow> 'a"

lemma (in lyi) ib [iff]: "g x \<in> A \<Longrightarrow> x \<in> B" sorry

concept 'a lyx = A :: "'a set" + B :: "'a set" + g :: "'a \<Rightarrow> 'a"

lemma (in lyx) xb [concept_export, simp]: "g x \<in> A \<Longrightarrow> x \<in> B" sorry

consts lyic :: "nat set"  lyig :: "nat \<Rightarrow> nat"  lyxc :: "nat set"  lyxg :: "nat \<Rightarrow> nat"

concept_instance lyi1: "nat lyi"
  where A = lyic (transparent) B = lyic (transparent) g = lyig (transparent)
  sorry

concept_instance lyx1: "nat lyx"
  where A = lyxc (transparent) B = lyxc (transparent) g = lyxg (transparent)
  sorry

ML \<open>
val _ = Test.check "lyi1: the copy of an iff rule is bound by its name, and neither a simp rule nor a classical rule"
  (Test.fact \<^context> "lyi1.lyi.ib" "lyig ?x \<in> lyic \<Longrightarrow> ?x \<in> lyic" andalso
    not (Test.has \<^context> "lyi1" "lyig ?x") andalso
    null (Test.simp_rules \<^context> "lyig ?x \<in> lyic") andalso
    null (Test.classical_rules \<^context> "lyig ?x \<in> lyic"));
val _ = Test.check "lyx1: the marked copy is declared as written"
  (Test.simp_copy \<^context> "lyx1" "lyxg ?x \<in> lyxc \<Longrightarrow> ?x \<in> lyxc");
\<close>

text \<open>an instance with a parameter and no condition, opened: its site declares the copy of a simp
  rule whose premise has the parameter while its left side has not, but not that of a simp rule
  whose concept premise has the parameter, as a match shows no structure there; a call in a
  proof on an instance of its term gives that rule, and no note that the site has declared, be
  it a rule of the concept or a note made at an instance in the concept; of_concept gives the
  copy that the call has declared, so that it can be deleted.  A rule that the site does not
  declare, and in a later note its deletion: the call takes the later note too, so the deletion
  removes the copy that the call has declared\<close>

concept 'a pz = pzv :: "'a set"
consts pzw :: "'a set \<Rightarrow> 'a pz"

lemma (in monoid) l_one_pz [simp]:
  "pz (pzw (monoid.carrier \<S>)) \<Longrightarrow> monoid.mult \<S> (monoid.one \<S>) x = x"
  sorry

lemma (in monoid) l_two_pz [simp]:
  "pz (pzw (monoid.carrier \<S>)) \<Longrightarrow>
    monoid.mult \<S> (monoid.one \<S>) (monoid.mult \<S> (monoid.one \<S>) x) = x"
  sorry

declare (in monoid) l_two_pz [simp del]

lemma (in monoid) l_three [simp]:
  "x \<in> monoid.carrier \<S> \<Longrightarrow>
    monoid.mult \<S> (monoid.one \<S>) (monoid.mult \<S> (monoid.one \<S>) (monoid.mult \<S> (monoid.one \<S>) x)) = x"
  sorry

declare (in monoid) l_three [simp del, intro]

concept_instance pu: monoid
  where carrier = "Pow A" (transparent)  mult = "(\<union>)" (transparent)  one = "{}" (transparent)
  for A :: "nat set"
  sorry

ML \<open>
val _ = Test.check "pu: the site declares the copy of the simp rule of the left unit"
  (length (Test.simp_rules \<^context> "\<in> Pow ?A \<Longrightarrow> {} \<union>") = 1);
val _ = Test.check "pu: the site declares no copy of l_one_pz"
  (null (Test.simp_rules \<^context> "pz (pzw (Pow ?A))"));
\<close>

lemma True
proof -
  use_concept "monoid (pu {1})" by concept_fact
  ML_val \<open>
    val _ = Test.check
      "use_concept on an instance of the term of an opened site: the rule that the site does not declare"
      (length (Test.simp_rules \<^context> "pz (pzw (Pow {1})) \<Longrightarrow> {} \<union>") = 1);
    val _ = Test.check "and no rule of the concept that the site has declared"
      (null (Test.simp_rules \<^context> "{} \<in> Pow {1}") andalso
        null (Test.simp_rules \<^context> "\<in> Pow {1} \<Longrightarrow> {} \<union>"));
    val _ = Test.check "and no note made at an instance in the concept that the site has declared"
      (null (Test.simp_rules \<^context> "dbl (monoid.sub (pu {1})"));
    val _ = Test.check "and the deletion in a later note of a rule whose simp copy the call has declared holds"
      (null (Test.simp_rules \<^context> "pz (pzw (Pow {1})) \<Longrightarrow> {} \<union> ({} \<union>"));
    val deleted =
      Context.proof_map
        (Thm.attribute_declaration Simplifier.simp_del
          @{thm monoid.l_one_pz[of_concept "monoid (pu {1})"]}) \<^context>;
    val _ = Test.check "and of_concept gives that rule, so it can be deleted"
      (null (Test.simp_rules deleted "pz (pzw (Pow {1})) \<Longrightarrow> {} \<union>"));
  \<close>
  show ?thesis ..
qed

text \<open>a call with a name on an instance of the term of an opened site: the marked rules are
  bound, those of the concept and those made at an instance in it\<close>

lemma True
proof -
  use_concept K: "monoid (pu {1})" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept with a name above an opened site: a marked rule of the concept"
      (Test.fact \<^context> "K.twice" "{} \<union> ({} \<union> ?x) = ?x");
    val _ = Test.check "use_concept with a name above an opened site: a marked note made at an instance in it"
      (can (Proof_Context.get_thms \<^context>) "K.sub.monoid.twice");
  \<close>
  show ?thesis ..
qed

text \<open>the same through a view: the notes of wrap are all made at its view onto monoid\<close>

concept_instance wp: wrap
  where carrier = "Pow A" (transparent)  op = "(\<union>)" (transparent)  unit = "{}" (transparent)
  for A :: "nat set"
  sorry

lemma True
proof -
  use_concept "wrap (wp {1})" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept above an opened site, notes made at a view: none that the site has declared"
      (null (Test.simp_rules \<^context> "{} \<in> Pow {1}"));
    val _ = Test.check "use_concept above an opened site, notes made at a view: the rule that the site does not declare"
      (length (Test.simp_rules \<^context> "pz (pzw (Pow {1})) \<Longrightarrow> {} \<union>") = 1);
  \<close>
  show ?thesis ..
qed

section \<open>import_facts\<close>

text \<open>the import of use_concept at facts that the proof has already, noted and extracted.  It
  gives the bound copies as Proof_Context.note_thms does, in the order of the facts\<close>

ML \<open>
(*what import_facts gives at facts of the context by these names, with the context after it*)
fun import_facts ctxt items =
  let
    val facts = items |> map (fn (b, name) => (b, Position.none, Proof_Context.get_thm ctxt name));
    val (bound, ctxt') = Concept_Import.import_facts facts ctxt;
    val _ = bound |> List.app (fn (name, ths) =>
      Test.out ("  bound " ^ name ^ ": " ^ commas (map (Test.shown ctxt') ths)));
  in (bound, ctxt') end;

(*the names mean the theorems given with them*)
fun as_given ctxt' =
  forall (fn (name, ths) => eq_list Thm.eq_thm_prop (Proof_Context.get_thms ctxt' name, ths));

fun same_bound (bound: (string * thm list) list, bound') =
  eq_list (eq_pair (op =) (eq_list Thm.eq_thm_prop)) (bound, bound');
\<close>

lemma True
proof -
  have k3 [extract_concepts]: "monoid (scaled 3)" and k4 [extract_concepts]: "monoid (scaled 4)"
    and z [extract_concepts]: "monoid zint"
    by concept_fact+
  ML_val \<open>
    val ctxt = \<^context>;
    val K = SOME \<^binding>\<open>K\<close>;
    val L = SOME \<^binding>\<open>L\<close>;

    val (bound, ctxt') = import_facts ctxt [(K, "k3")];
    val _ = Test.check "import_facts: the full names given mean the theorems given"
      (member (op =) (map #1 bound) "local.K.monoid.twice" andalso
        forall (String.isPrefix "local.K.monoid." o #1) bound andalso as_given ctxt' bound);
    val _ = Test.check "import_facts: the short name and the name with the concept mean the copy"
      (forall (fn name => Test.fact ctxt' name "2 * 3 + (2 * 3 + ?x - 2 * 3) - 2 * 3 = ?x")
        ["K.twice", "K.monoid.twice"]);

    val _ = Test.check "import_facts: nothing for a group that the proof has taken"
      (null (#1 (import_facts ctxt' [(L, "k3")])));

    val _ = Test.check "import_facts: nothing where a site of the theory has the group"
      (null (#1 (import_facts ctxt [(K, "z")])));
    val _ = Test.check "import_facts: nothing at no fact" (null (#1 (import_facts ctxt [])));

    val (unnamed, ctxt') = import_facts ctxt [(NONE, "k3")];
    val _ = Test.check "import_facts: no bindings without a name, and the group is taken"
      (null unnamed andalso null (#1 (import_facts ctxt' [(K, "k3")])));

    fun alone item = #1 (import_facts ctxt [item]);
    val (both, ctxt') = import_facts ctxt [(K, "k3"), (K, "k4")];
    val _ = Test.check "import_facts: the bindings of two facts by one name, in their order"
      (same_bound (both, alone (K, "k3") @ alone (K, "k4")));
    val _ = Test.check "import_facts: the name means the later of the two"
      (as_given ctxt' (alone (K, "k4")) andalso not (as_given ctxt' (alone (K, "k3"))) andalso
        Test.fact ctxt' "K.twice" "2 * 4 +");

    val (two, ctxt') = import_facts ctxt [(K, "k3"), (NONE, "z"), (L, "k4")];
    val _ = Test.check "import_facts: the bindings under two names, a fact without copies between"
      (same_bound (two, alone (K, "k3") @ alone (L, "k4")) andalso as_given ctxt' two);
  \<close>
  show ?thesis ..
qed

lemma
  fixes M :: "int monoid" and A :: "int set"
  assumes sub [extract_concepts]: "concept (monoid.sub M A)"
  shows True
proof -
  have s [extract_concepts]: "monoid (monoid.sub M A)" by concept_fact
  ML_val \<open>
    val (bound, ctxt') = import_facts \<^context> [(SOME \<^binding>\<open>S\<close>, "s")];
    val _ = Test.check "import_facts: a rule through an instance in a concept, by its full name"
      (member (op =) (map #1 bound) "local.S.monoid.sub.monoid.twice" andalso as_given ctxt' bound);
    val _ = Test.check "import_facts: the same rule by the names that leave out a concept"
      (forall (fn name => Test.fact ctxt' name "concept (monoid.sub (monoid.sub M A) ?H)")
        ["S.sub.twice", "S.sub.monoid.twice"]);
  \<close>
  show ?thesis ..
qed

text \<open>without a name: the declarations are made, those of concept_intro too, as by use_concept\<close>

lemma
  fixes M :: "int monoid" and A :: "int set"
  assumes c [extract_concepts]: "comm_monoid (monoid.sub M A)"
  shows True
proof -
  ML_val \<open>
    val (bound, ctxt') = import_facts \<^context> [(NONE, "c")];
    val _ = Test.check "import_facts without a name: the simp rule, no binding"
      (null bound andalso
        length (filter (String.isSubstring "\<in> A")
          (Test.simp_rules ctxt' "monoid.mult M (monoid.mult M (monoid.one M)")) = 1);
  \<close>
  show ?thesis ..
qed

lemma True
proof -
  have p [extract_concepts]: "pointed (pp 5)" by concept_fact
  ML_val \<open>
    val _ = Test.check "import_facts: before it the copy of a concept_intro rule is not in the table"
      (not (Test.has_copy \<^context> "b0 (wrapc (insert 5 {0::nat..5}))"));
    val (_, ctxt') = import_facts \<^context> [(NONE, "p")];
    val _ = Test.check "import_facts: the copy of a concept_intro rule in the intro table"
      (Test.has_copy ctxt' "b0 (wrapc (insert 5 {0::nat..5}))");
  \<close>
  show ?thesis ..
qed


section \<open>use_concept and of_concept where a rule needs a search\<close>

text \<open>(review of 2026-12-07, BD1) cqK b has the source zqK 0 at its major parent: the equation
  of gqK.sqK (cqK b) with zqK 0 has the premise concept (cqK b), which a search proves only
  where the fact of the call has been taken apart, as the condition qc b is not known.  So a
  copy comes out rewritten only where the fact is taken apart once a search starts.  The source
  has a parameter, so that the notes of sqK at cqK b are imported.  The rule that needs the
  search is the first of sq1, in the middle of sq2, the last of sq3\<close>

consts qc :: "bool \<Rightarrow> bool"

concept 'a sq1 = carrier :: "'a set" + one :: 'a
concept 'a gq1 = "'a sq1" + inv :: "'a \<Rightarrow> 'a"
concept_instance zq1: sq1 where carrier = "UNIV :: int set" (transparent)  one = "n + 1" (transparent) for n :: int by -
concept_instance cq1: "int gq1" where sq1 = "zq1 0" (transparent)  inv = "uminus" (transparent) if c: "qc b" for b :: bool
  sorry

concept 'a sq2 = carrier :: "'a set" + one :: 'a
concept 'a gq2 = "'a sq2" + inv :: "'a \<Rightarrow> 'a"
concept_instance zq2: sq2 where carrier = "UNIV :: int set" (transparent)  one = "n + 2" (transparent) for n :: int by -
concept_instance cq2: "int gq2" where sq2 = "zq2 0" (transparent)  inv = "uminus" (transparent) if c: "qc b" for b :: bool
  sorry

concept 'a sq3 = carrier :: "'a set" + one :: 'a
concept 'a gq3 = "'a sq3" + inv :: "'a \<Rightarrow> 'a"
concept_instance zq3: sq3 where carrier = "UNIV :: int set" (transparent)  one = "n + 3" (transparent) for n :: int by -
concept_instance cq3: "int gq3" where sq3 = "zq3 0" (transparent)  inv = "uminus" (transparent) if c: "qc b" for b :: bool
  sorry

lemma (in sq1) a_field [simp]: "tagc (sq1.carrier \<S>) (sq1.one \<S>)"
  sorry
lemma (in sq1) a_quiet [simp]: "(0::nat) + 0 = 0 \<or> False"
  sorry

lemma (in sq2) b_quiet [simp]: "(0::nat) + 0 = 0 \<or> False"
  sorry
lemma (in sq2) b_field [simp]: "tagc (sq2.carrier \<S>) (sq2.one \<S>)"
  sorry
lemma (in sq2) b_quiet2 [simp]: "(1::nat) + 0 = 1 \<or> False"
  sorry

lemma (in sq3) c_quiet [simp]: "(0::nat) + 0 = 0 \<or> False"
  sorry
lemma (in sq3) c_field [simp]: "tagc (sq3.carrier \<S>) (sq3.one \<S>)"
  sorry

lemma True
proof -
  use_concept "gq1 (cq1 True)" sorry
  ML_val \<open>
    val _ = Test.check "use_concept, the first rule needs a search: its copy is rewritten"
      (length (Test.simp_rules \<^context> "tagc UNIV (0 + 1)") = 1);
  \<close>
  show ?thesis ..
qed

lemma True
proof -
  use_concept "gq2 (cq2 True)" sorry
  ML_val \<open>
    val _ = Test.check "use_concept, a rule in the middle needs a search: its copy is rewritten"
      (length (Test.simp_rules \<^context> "tagc UNIV (0 + 2)") = 1);
  \<close>
  show ?thesis ..
qed

lemma True
proof -
  use_concept "gq3 (cq3 True)" sorry
  ML_val \<open>
    val _ = Test.check "use_concept, the last rule needs a search: its copy is rewritten"
      (length (Test.simp_rules \<^context> "tagc UNIV (0 + 3)") = 1);
  \<close>
  show ?thesis ..
qed

text \<open>a concept_intro rule whose copy a rule of concept_import_simp makes without a search: it
  rewrites gq4.sq4 (cq4 b) to zq4 0, which the equation of the instance does only by a search.
  The copy is rewritten, and the intro table has no entry of the rule unrewritten\<close>

concept 'a tq = carrier :: "'a set"
consts wrapq :: "'a set \<Rightarrow> 'a tq"

concept 'a sq4 = carrier :: "'a set" + one :: 'a
concept 'a gq4 = "'a sq4" + inv :: "'a \<Rightarrow> 'a"
concept_instance zq4: sq4 where carrier = "UNIV :: int set" (transparent)  one = "n" (transparent) for n :: int by -
concept_instance cq4: "int gq4" where sq4 = "zq4 0" (transparent)  inv = "uminus" (transparent) if c: "qc b" for b :: bool
  sorry

lemma cq4_source [concept_import_simp]: "gq4.sq4 (cq4 b) = zq4 0"
  sorry
lemma (in sq4) d_intro [concept_intro]: "tq (wrapq (sq4.carrier \<S>))"
  sorry

lemma True
proof -
  use_concept "gq4 (cq4 True)" sorry
  ML_val \<open>
    val _ = Test.check "use_concept, concept_intro: the copy is an entry, the rule unrewritten is none"
      (Test.has_copy \<^context> "tq (wrapq (UNIV :: int set))" andalso
        null (Test.entries_concluding \<^context> "tq (wrapq (sq4.carrier (gq4.sq4 (cq4 True))))"));
  \<close>
  show ?thesis ..
qed

text \<open>the completion of d_intro with the value of the carrier of zq4,
  sq4 (zq4 ?n) \<Longrightarrow> tq (wrapq UNIV), is not stored: its concept premise alone has ?n
  (33.1 of CONCEPT_DESIGN_B_REASONING.md).  So concept_fact does not prove tq (wrapq UNIV),
  though zq4 n holds for every n (item 42 of the costs there); use_concept at a value does.
  That of d_one, sq4 (zq4 ?n) \<Longrightarrow> tq (wrapq {?n}), keeps ?n: it is stored (control)\<close>

lemma (in sq4) d_one [concept_intro]: "tq (wrapq {sq4.one \<S>})"
  sorry

ML \<open>
val _ =
  let val goal = "tq (wrapq (UNIV :: int set))" in
    Test.check "zq4: no entry concludes tq (wrapq UNIV), and concept_fact does not prove it"
      (null (Test.entries_concluding \<^context> goal) andalso not (Test.provable \<^context> goal))
  end;
val _ = Test.check "zq4: the completion of d_one proves tq (wrapq {5}) (control)"
  (Test.provable \<^context> "tq (wrapq {5::int})");
\<close>

lemma True
proof -
  use_concept "sq4 (zq4 0)" by concept_fact
  ML_val \<open>
    val _ = Test.check "zq4: use_concept at a value proves tq (wrapq UNIV)"
      (Test.provable \<^context> "tq (wrapq (UNIV :: int set))");
  \<close>
  show ?thesis ..
qed

text \<open>a call after a deletion\<close>

declare (in sq1) a_quiet [simp del]

lemma True
proof -
  use_concept "gq1 (cq1 False)" sorry
  ML_val \<open>
    val _ = Test.check "use_concept after a deletion: the copy is rewritten"
      (length (Test.simp_rules \<^context> "tagc UNIV (0 + 1)") = 1);
  \<close>
  show ?thesis ..
qed

text \<open>a fact with a premise is taken apart at once: its premise, which is no concept fact, is
  among the premises of the simplifier only where the fact is taken apart, and the rewriting
  uses it there without a search (re-review of 2026-12-07, RC1)\<close>

consts mkq :: "bool \<Rightarrow> int sq1"

lemma mkq_carrier [concept_import_simp]: "qc b \<Longrightarrow> sq1.carrier (mkq b) = UNIV"
  sorry

lemma True
proof -
  use_concept "qc True \<Longrightarrow> sq1 (mkq True)" sorry
  ML_val \<open>
    val _ = Test.check "use_concept on a fact with a premise: the rewriting uses the premise"
      (length (Test.simp_rules \<^context> "tagc UNIV (sq1.one (mkq True))") = 1);
  \<close>
  show ?thesis ..
qed

text \<open>of_concept, which proves its proposition, now that qc True is known\<close>

lemma qc_True [simp]: "qc True"
  sorry

lemmas oc_cq1 = sq1.a_field[of_concept "gq1 (cq1 True)"]

ML \<open>
val _ = Test.check "of_concept where the rule needs a search: the copy is rewritten"
  (Test.fact \<^context> "oc_cq1" "tagc UNIV (0 + 1)");
\<close>


section \<open>of_concept: the copy made now, where a site holds one\<close>

text \<open>of_concept and xOF give the copy made now, also where a site holds one: after the copy at
  zint is stored, concept_import_simp gains a rule that a copy made now uses, at zint, at cnd,
  for the theorem of the site cnd and at a view; zint still holds the copy that it declared\<close>

definition tick :: "'a \<Rightarrow> 'a" where "tick x = x"

lemma (in monoid) tick_one [simp]: "tagc (monoid.carrier \<S>) (tick (monoid.one \<S>))"
  sorry

lemma tick_import [concept_import_simp]: "tick x = x"
  by (simp add: tick_def)

lemmas oc_tick_zint = monoid.tick_one[of_concept "monoid zint"]
lemmas oc_tick_cnd = monoid.tick_one[of_concept "monoid cnd"]
lemmas oc_tick_cnd_site = monoid.tick_one[xOF cnd.of_concept]
lemmas oc_tick_view = monoid.tick_one[xOF wrap.m]

ML \<open>
val _ = Test.check "of_concept at zint after concept_import_simp has changed: the copy made now, by the new rule"
  (Test.fact \<^context> "oc_tick_zint" "tagc UNIV 0" andalso
    Test.holds \<^context> "zint" "tagc UNIV (tick 0)");
val _ = Test.check "of_concept at cnd: the copy made now, by the new rule"
  (Test.fact \<^context> "oc_tick_cnd" "tagc UNIV 0" andalso
    not (Test.fact \<^context> "oc_tick_cnd" "tick"));
val _ = Test.check "xOF with the theorem of the site cnd: the copy made now, by the new rule"
  (Test.fact \<^context> "oc_tick_cnd_site" "concept cnd \<Longrightarrow> tagc UNIV 0");
val _ = Test.check "xOF with the theorem of the view wrap.m: the copy made now, by the new rule"
  (Test.fact \<^context> "oc_tick_view" "tagc (wrap.carrier ?\<S>) (wrap.unit ?\<S>)");
\<close>


section \<open>The line under an error of a declaration on a copy\<close>

text \<open>A declaration that fails on a copy says, in a line under its error, which rule it was
  importing where (10.1): into an instance, a component, a fact in a proof, an instance in a
  concept.  The rules here are stated once each; each failing declaration runs in its own text,
  so that the theory keeps none of them.  The attribute xl_boom fails on a theorem about a
  constant named add (a view) or with a variable H (the parameter of an instance in a
  concept); the rules have neither.  The merge of theories completes its sites by the same
  function, so it has no check of its own (measured, 10.1)\<close>

ML \<open>
val _ =
  Theory.setup
    (Attrib.setup \<^binding>\<open>xl_boom\<close>
      (Scan.succeed (Thm.declaration_attribute (fn th => fn context =>
        let
          val t = Thm.prop_of th;
          val add = Term.exists_Const (fn (c, _) => Long_Name.base_name c = "add") t;
          fun is_H (Free ("H", _)) = true
            | is_H (Var (("H", _), _)) = true
            | is_H _ = false;
        in if add orelse Term.exists_subterm is_H t then error "boom" else context end)))
      "fails on a theorem about a view named add or with a variable H")
\<close>

text \<open>into an instance: the copy at xl_zi has no premise, so dest refuses it\<close>

concept 'a xl_i = carrier :: "'a set" + one :: 'a
  + assumes one_in: "one \<in> carrier"

lemma (in xl_i) d: "xl_i.one \<S> \<in> xl_i.carrier \<S>"
  sorry

lemma (in xl_i) e: "{xl_i.one \<S>} \<subseteq> xl_i.carrier \<S>"
  sorry

concept_instance xl_zi: xl_i
  where carrier = "{10::nat}" (transparent)  one = "10" (transparent)
  sorry

text \<open>several rules: the attribute xl_all_boom fails, and its handler gets the copies of a call
  together\<close>

ML \<open>
val _ =
  Theory.setup
    (Attrib.setup \<^binding>\<open>xl_all_boom\<close> (Scan.succeed (Thm.declaration_attribute (K I)))
      "fails on the copies of a call together" #>
     Context.theory_map
      (Concept_Import.add_handler "xl_all_boom"
        {needed = K (K true), declare = fn _ => fn _ => error "boom", gathered = true,
         part = K (K []), rules = K (K []), matches_own_premise = K (K false),
         known_by = fn _ => fn th => [Thm.full_prop_of th],
         tools = ["xl_all_boom"],
         at_own = Concept_Import.Nothing, at_sites = true,
         deletion_where_added = false, pruned_on_hold = false}))
\<close>

text \<open>into a member of a family that defines no constant: its position is that of its own
  declaration\<close>

concept 'a xl_n = carrier :: "'a set" + one :: 'a
  + assumes one_in: "one \<in> carrier"

concept 'a xl_nc = "'a xl_n"
  + assumes one_only: "x \<in> carrier \<Longrightarrow> x = one"

lemma (in xl_nc) d: "xl_n.one \<S> \<in> xl_n.carrier \<S>"
  sorry

concept_family xl_fa

concept_instance xl_fa: xl_n
  where carrier = "{10::nat}" (transparent)  one = "10" (transparent)
  by auto

concept_instance xl_fa: xl_nc
  by auto

text \<open>into a fact in a proof: use_concept at a fixed parameter of xl_zq\<close>

concept 'a xl_p = carrier :: "'a set" + one :: 'a
  + assumes one_in: "one \<in> carrier"

lemma (in xl_p) d: "xl_p.one \<S> \<in> xl_p.carrier \<S>"
  sorry

declare (in xl_p) d [dest, concept_export]

concept_instance xl_zq: xl_p
  where carrier = "{x}" (transparent)  one = "x" (transparent)
  if q: "x = x"
  for x :: 'a
  sorry

text \<open>into a component: the view add of xl_vh\<close>

concept 'a xl_v = carrier :: "'a set" + one :: 'a
  + assumes one_in: "one \<in> carrier"

lemma (in xl_v) d: "xl_v.one \<S> \<in> xl_v.carrier \<S>"
  sorry

concept 'a xl_vh = carrier :: "'a set" + add: "'a xl_v" where carrier = carrier

text \<open>into an instance in a concept\<close>

concept 'a xl_b = carrier :: "'a set" + one :: 'a
  + assumes one_in: "one \<in> carrier"

lemma (in xl_b) d: "xl_b.one \<S> \<in> xl_b.carrier \<S>"
  sorry

concept_instance (in xl_b) sub: xl_b
  where carrier = H (transparent)  one = "xl_b.one \<S>" (transparent)
  if one_in: "xl_b.one \<S> \<in> H"
  for H :: "'a set"
  sorry

text \<open>into the concept itself (the block imports into its own structure variable): a
  declaration whose handler acts there, on a rule that a projection equation rewrites.  The attribute
  xl_own_boom fails on a theorem with a constant named MA, which only the copy at the concept
  itself has\<close>

concept 'a xl_m = carrier :: "'a set" + one :: 'a
concept 'a xl_g = "'a xl_m" + inv :: "'a \<Rightarrow> 'a"
concept ('a, 'b) xl_mh = MA: "'a xl_m" + MB: "'b xl_m" + f :: "'a \<Rightarrow> 'b"
concept ('a, 'b) xl_gh = "('a, 'b) xl_mh" + GA: "'a xl_g" where xl_m = MA

consts xl_tag :: "'a xl_m \<Rightarrow> bool"

lemma (in xl_gh) d: "xl_tag (xl_g.xl_m (xl_gh.GA \<S>))"
  sorry

ML \<open>
val _ =
  Theory.setup
    (Attrib.setup \<^binding>\<open>xl_own_boom\<close>
      (Scan.succeed (Thm.declaration_attribute (fn th => fn context =>
        if Term.exists_Const (fn (c, _) => Long_Name.base_name c = "MA") (Thm.prop_of th)
        then error "boom" else context)))
      "fails on a theorem with a constant named MA" #>
     Context.theory_map
      (Concept_Import.add_handler "xl_own_boom"
        {needed = Concept_Import.needed_by_part (fn _ => fn th => [Thm.concl_of th]),
         declare = Concept_Import.apply_attribute, gathered = false,
         part = fn _ => fn th => [Thm.concl_of th],
         rules = fn _ => fn th => [{prems = Thm.prems_of th, bound = [Thm.concl_of th]}],
         matches_own_premise = K (K false),
         known_by = fn _ => fn th => [Thm.full_prop_of th],
         tools = ["xl_own_boom"],
         at_own = Concept_Import.Itself, at_sites = true,
         deletion_where_added = false, pruned_on_hold = false}))
\<close>

ML \<open>
local
  fun line_under label text parts =
    let val msg = Test.error_of \<^theory> text
    in Test.check label (forall (fn part => String.isSubstring part msg) parts) end;
in
  val _ =
    line_under "the line under an error: into an instance"
      "declare (in xl_i) d [dest, concept_export]"
      ["Ill-formed destruction rule",
       "The above error occurred while importing the rule \"xl_i.d\" (line ",
       ") into the instance \"xl_zi\" (line "];
  val _ =
    line_under "the line under an error: several rules"
      "declare (in xl_i) d [xl_all_boom] e [xl_all_boom]"
      ["boom",
       "The above error occurred while importing the rules \"xl_i.d\" (line ",
       "), \"xl_i.e\" (line ",
       ") into the instance \"xl_zi\" (line "];
  val _ =
    line_under "the line under an error: into a member that defines no constant"
      "declare (in xl_nc) d [dest, concept_export]"
      ["Ill-formed destruction rule",
       "The above error occurred while importing the rule \"xl_nc.d\" (line ",
       ") into the instance \"xl_fa.xl_nc\" (line "];
  val _ =
    line_under "the line under an error: into a fact in a proof"
      "lemma True\nproof -\n  use_concept K: \"xl_p (xl_zq (5::nat))\" sorry\n  show True by simp\nqed"
      ["Ill-formed destruction rule",
       "The above error occurred while importing the rule \"xl_p.d\" (line ",
       ") into the fact \"xl_p (xl_zq 5)\" (line 3)"];
  val _ =
    line_under "the line under an error: into a component"
      "declare (in xl_v) d [xl_boom, concept_export]"
      ["boom",
       "The above error occurred while importing the rule \"xl_v.d\" (line ",
       ") into the component add: \"'a xl_v\" (line ",
       ") of concept \"xl_vh\""];
  val _ =
    line_under "the line under an error: into an instance in a concept"
      "declare (in xl_b) d [xl_boom, concept_export]"
      ["boom",
       "The above error occurred while importing the rule \"xl_b.d\" (line ",
       ") into the instance \"xl_b.sub\" (line "];
  val own_text = "declare (in xl_gh) d [xl_own_boom]";
  val _ = Test.out ("  the error into the concept itself: " ^ Test.error_of \<^theory> own_text);
  val _ =
    line_under "the line under an error: into the concept itself" own_text
      ["boom",
       "The above error occurred while importing the rule \"xl_gh.d\" (line ",
       ") into concept \"xl_gh\" (line ",
       ") itself"];
end
\<close>


section \<open>copy_at: the copy for xOF at any concept premise\<close>

text \<open>Concept_Import.copy_at, which xOF reaches through Concept.Copy_Rule (5.3, how xOF fills
  in two steps): the copy made now at any concept premise, never one that a site holds; free
  variables of the rule, in its proposition and its hypotheses, kept apart from those of the fact,
  also those named as a bound focus names them (Subgoal.FOCUS), one or more; the consumes of the
  copy by the place of the filled premise; the refusal in the words of xOF\<close>

consts xc_P :: "'b \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a xc_m = carrier :: "'a set" + one :: 'a
  + assumes one_in: "one \<in> carrier"

concept 'a xc_n = carrier :: "'a set"

lemma (in xc_m) e [simp]: "xc_m (T::'b xc_m) \<Longrightarrow> xc_P T (xc_m.one \<S>)"
  sorry

lemma (in xc_m) d: "xc_m.one \<S> \<in> xc_m.carrier \<S>"
  sorry

text \<open>the attribute consumes counts the premises that are not concept premises: xc_g stores 1,
  its concept premise after the one counted; xc_h stores 2, its concept premise among them\<close>

lemma xc_g [consumes 1]:
  "x \<in> xc_m.carrier S \<Longrightarrow> y \<in> xc_m.carrier S \<Longrightarrow> xc_m S \<Longrightarrow> x = x"
  sorry

lemma xc_h [consumes 1]: "xc_m S \<Longrightarrow> x \<in> xc_m.carrier S \<Longrightarrow> x = x"
  sorry

concept_instance xc_zi: xc_m
  where carrier = "{10::nat}" (transparent)  one = "10" (transparent)
  sorry

concept_instance xc_zp: xc_m
  where carrier = "{n}" (transparent)  one = "n" (transparent)
  for n :: nat
  sorry

concept_instance xc_zn: xc_n
  where carrier = "{3::nat}" (transparent)
  sorry

lemmas xc_g' = xc_g[of_concept "xc_m xc_zi"]
lemmas xc_h' = xc_h[of_concept "xc_m xc_zi"]

ML \<open>
local
  val ctxt = \<^context>;
  fun copy i rule fact = Concept_Import.copy_at ctxt {first = false} Position.none i rule fact;
  fun frees th = map #1 (Term.add_frees (Thm.prop_of th) []);
  fun vars th = map (#1 o #1) (Term.add_vars (Thm.prop_of th) []);
  val d = @{thm xc_m.d};
  val zp = @{thm xc_zp};
  fun eq x = Thm.cterm_of ctxt (HOLogic.mk_Trueprop (HOLogic.mk_eq (Free (x, \<^typ>\<open>nat\<close>), Free (x, \<^typ>\<open>nat\<close>))));
  val with_hyps =
    fold (fn x => fn th => Thm.implies_elim (Thm.implies_intr (eq x) th) (Thm.assume (eq x)));
  fun hyps_shown th = commas (map (Test.shown_term ctxt) (Thm.hyps_of th));
in
  val e1 = the (copy 1 @{thm xc_m.e} @{thm xc_zi});
  val e2 = the (copy 2 @{thm xc_m.e} @{thm xc_zi});
  val _ = Test.out ("  e at 1: " ^ Test.shown ctxt e1 ^ "\n  e at 2: " ^ Test.shown ctxt e2);
  val _ = Test.check
    "copy_at at the first concept premise: made now, it states the copy that xc_zi holds"
    (exists (fn {copy, ...} => Thm.eq_thm_prop (copy, e1))
      (Concept_Import.copies_at \<^theory> (the (Test.site ctxt "xc_zi"))));
  val _ = Test.check "copy_at at the second concept premise: made now, the first one kept"
    (not (Thm.eq_thm_prop (e1, e2)) andalso
      (case Thm.prems_of e2 of [p] => not (null (Term.add_vars p [])) | _ => false));

  val c_prop = the (copy 2 (Thm.implies_intr (eq "n") d) zp);
  val _ = Test.out ("  free n in the proposition: " ^ Test.shown ctxt c_prop);
  val _ = Test.check "copy_at: a free n of the rule apart from ?n of the fact"
    (member (op =) (frees c_prop) "n" andalso member (op =) (vars c_prop) "n");
  val bounds = map Name.bound [0, 1];
  val c_bounds = the (copy 3 (fold (Thm.implies_intr o eq) bounds d) zp);
  val _ = Test.out ("  two bound names in the proposition: " ^ Test.shown ctxt c_bounds);
  val _ = Test.check
    "copy_at: two frees of the rule named as a bound focus names them apart from ?n of the fact"
    (subset (op =) (bounds, frees c_bounds) andalso member (op =) (vars c_bounds) "n");
  val _ =
    [(["n"], "a free n in a hypothesis of the rule"),
     ([hd bounds], "a free named as a bound focus names it, in a hypothesis of the rule"),
     (bounds, "two frees named as a bound focus names them, in hypotheses of the rule")]
    |> List.app (fn (xs, label) =>
      let
        val c = (case try (copy 1 (with_hyps xs d)) zp of SOME (SOME th) => SOME th | _ => NONE)
      in
        Test.out ("  free " ^ commas xs ^ " in hypotheses: " ^
          (case c of SOME th => Test.shown ctxt th ^ "   hyps: " ^ hyps_shown th | NONE => "none"));
        Test.check ("copy_at: " ^ label ^ ", apart from ?n of the fact")
          (case c of
            SOME th =>
              null (inter (op =) xs (frees th)) andalso member (op =) (vars th) "n" andalso
              length (Thm.hyps_of th) = length xs
          | NONE => false)
      end);

  fun consumes name = Rule_Cases.get_consumes (Proof_Context.get_thm ctxt name);
  val _ = Test.out ("  consumes: xc_g " ^ string_of_int (consumes "xc_g") ^ ", xc_g' " ^
    string_of_int (consumes "xc_g'") ^ ", xc_h " ^ string_of_int (consumes "xc_h") ^
    ", xc_h' " ^ string_of_int (consumes "xc_h'"));
  val _ = Test.check "consumes: the filled premise after those counted, the count stays"
    (consumes "xc_g'" = 1);
  val _ = Test.check "consumes: the filled premise among those counted, one less"
    (consumes "xc_h'" = 1);

  val refused =
    \<^try>\<open>(copy 1 d @{thm xc_zn}; "no error")
      catch ERROR msg => XML.content_of (YXML.parse_body msg)\<close>;
  val _ = Test.out ("  xc_zn into xc_m.d: " ^ refused);
  val _ = Test.check "copy_at: a fact of an unrelated concept, the approved text"
    (String.isSubstring "\"xc_n xc_zn\" cannot fill the premise, which needs a fact of \"xc_m\""
      refused);
end
\<close>

text \<open>a type free of the rule named as the package names the type variables that it fixes, of the
  sort of a type variable of the fact: kept apart from it\<close>

concept_instance xc_zt: xc_m
  where carrier = "{x}" (transparent)  one = "x" (transparent)
  for x :: 'a
  sorry

ML \<open>
local
  val ctxt = \<^context>;
  val fact = @{thm xc_zt};
  val a = "'" ^ Name.bound 0;
  val y = Free ("y", TFree (a, #2 (hd (Term.add_tvars (Thm.prop_of fact) []))));
  val eq = Thm.cterm_of ctxt (HOLogic.mk_Trueprop (HOLogic.mk_eq (y, y)));
  val c =
    the (Concept_Import.copy_at ctxt {first = false} Position.none 2
      (Thm.implies_intr eq @{thm xc_m.d}) fact);
in
  val _ = Test.out ("  a type free " ^ a ^ " in the proposition: " ^ Test.shown ctxt c);
  val _ = Test.check "copy_at: a type free of the rule apart from the type variable of the fact"
    (member (op =) (Term.add_tfree_names (Thm.prop_of c) []) a andalso
      not (null (Term.add_tvars (Thm.prop_of c) [])));
end
\<close>

section \<open>A rule that matches on another structure\<close>

text \<open>(5.3, "the criterion") at the view v, the copy of a rule of gc that names the carrier
  alone is an instance of the rule on the major parent of the host, which is no gc: the copy
  is declared, so the rule takes effect there.  A rule of gm matches on that parent, which is
  a gm: no copy, the rule as it is applies.  The simp rule is also the case where the
  simplifier renames the variables of what the judgement compares.  The concept_intro rule gets
  no copy at the view: the completion of the intro table gives it (4.3 of
  CONCEPT_DESIGN_E_IMPORT.md)\<close>

concept 'a gm = carrier :: "'a set" + one :: 'a
concept 'a gc = "'a gm" + assumes one_in: "one \<in> carrier"
concept 'a gt = carrier :: "'a set"
concept 'a gr = "'a gm" + v: "'a gc" where carrier = carrier

consts gfz :: "'a set \<Rightarrow> 'a"
consts gfy :: "'a set \<Rightarrow> 'a"
consts gwr :: "'a set \<Rightarrow> 'a gt"

lemma (in gc) gz [simp]: "gfz (gm.carrier \<S>) = gm.one \<S>"
  sorry
lemma (in gc) gi [concept_intro]: "gt (gwr (gm.carrier \<S>))"
  sorry
lemma (in gm) gy [simp]: "gfy (gm.carrier \<S>) = gm.one \<S>"
  sorry

text \<open>elim rules that consume two premises of their own, the second on the carrier alone:
  the judgement reads both, by the count that the rule and its copy keep\<close>

consts gq :: "'a \<Rightarrow> bool"

lemma (in gm) gyE [consumes 2, elim]:
  "gq c \<Longrightarrow> gfy (gm.carrier \<S>) = a1 \<Longrightarrow> (a1 = gm.one \<S> \<Longrightarrow> P) \<Longrightarrow> P"
  sorry
lemma (in gc) gzE [consumes 2, elim]:
  "gq c \<Longrightarrow> gfz (gm.carrier \<S>) = a1 \<Longrightarrow> (a1 = gm.one \<S> \<Longrightarrow> P) \<Longrightarrow> P"
  sorry

ML \<open>
val _ = Test.check "gr.v: the copy of an elim rule of gc that matches on that parent by its second premise"
  (Test.has \<^context> "gr.v" "gq ?c; gfz (gm.carrier (gr.gm ?");
\<close>

ML \<open>
val _ = Test.check "gr.v: the copy of a simp rule that matches on the major parent of the host"
  (Test.has \<^context> "gr.v" "\<Longrightarrow> gfz (gm.carrier (gr.gm ?");
val _ = Test.check "gr.v: no copy of the concept_intro rule, which the completion gives"
  (not (Test.has \<^context> "gr.v" "gt (gwr (gm.carrier (gr.gm ?"));
val _ = Test.check "gr.v: simp proves it in the words of the host"
  (Test.by_simp \<^context> "gr R \<Longrightarrow> gfz (gm.carrier (gr.gm R)) = gm.one (gr.v R)");
val _ = Test.check "gr.v: and in the words of the view"
  (Test.by_simp \<^context> "gr R \<Longrightarrow> gfz (gm.carrier (gr.v R)) = gm.one (gr.v R)");
val _ = Test.check "gr.v: concept_fact proves the conclusion of the concept_intro rule"
  (Test.provable \<^context> "gr R \<Longrightarrow> gt (gwr (gm.carrier (gr.gm R)))");
val _ = Test.check "gr.v: no copy of a rule of gm, which matches on a gm"
  (not (Test.has \<^context> "gr.v" "gfy"));
val _ = Test.check "gr.v: the rule of gm as it is applies"
  (Test.by_simp \<^context> "gr R \<Longrightarrow> gfy (gm.carrier (gr.gm R)) = gm.one (gr.gm R)");
\<close>

text \<open>a rule marked concept_export keeps its concept_intro at the view: its named copy there
  carries it (4.3 of CONCEPT_DESIGN_E_IMPORT.md)\<close>

consts gwe :: "'a set \<Rightarrow> 'a gt"

lemma (in gc) gie [concept_export, concept_intro]: "gt (gwe (gm.carrier \<S>))"
  sorry

ML \<open>
val _ = Test.check "gr.v: the copy of a concept_intro rule marked concept_export, with its concept_intro"
  (exists (fn {copy, sources, ...} =>
      String.isSubstring "gt (gwe (gm.carrier (gr.gm ?" (Test.shown \<^context> copy) andalso
      exists (fn src => Long_Name.base_name (#1 (Token.name_of_src src)) = "concept_intro") sources)
    (Concept_Import.copies_at \<^theory> (the (Test.site \<^context> "gr.v"))));
\<close>

text \<open>at gr.v the site has declared concept_intro on these copies: the copy of a rule with ! is
  Safe_By_User, and the deletion of the rule reaches its copy.  The entry of the copy has the
  copy's own proposition as its source, which the intro table does not take back with gie\<close>

consts gwe' :: "'a set \<Rightarrow> 'a gt"

lemma (in gc) gie' [concept_export, concept_intro!]: "gt (gwe' (gm.carrier \<S>))"
  sorry

ML \<open>
(*the copy at the site with this text in it*)
fun copy_at ctxt name part =
  Concept_Import.copies_at (Proof_Context.theory_of ctxt) (the (Test.site ctxt name))
  |> find_first (fn {copy, ...} => String.isSubstring part (Test.shown ctxt copy)) |> the |> #copy;
(*the safety of the entries of the intro table that state the proposition of th*)
fun entry_safeties ctxt th =
  Concept_Reasoner.entries_for ctxt (Thm.concl_of th)
  |> filter (fn {rule, ...} =>
      Concept_Reasoner.rule_prop rule aconv Concept_Reasoner.rule_prop th)
  |> map #safety;
val _ = Test.check "gr.v: the entries of the copy of a rule with ! are Safe_By_User"
  (let val ss = entry_safeties \<^context> (copy_at \<^context> "gr.v" "gt (gwe' (gm.carrier (gr.gm ?")
   in not (null ss) andalso forall (fn s => s = Concept_Reasoner.Safe_By_User) ss end);
val _ = Test.check "gr.v: before the deletion of gie, concept_fact proves its goal"
  (Test.provable \<^context> "gr R \<Longrightarrow> gt (gwe (gm.carrier (gr.gm R)))");
\<close>

declare (in gc) gie [concept_intro del]

ML \<open>
val _ = Test.check "gr.v: the deletion of gie reaches the copy, which the site declared concept_intro on"
  (not (Test.provable \<^context> "gr R \<Longrightarrow> gt (gwe (gm.carrier (gr.gm R)))"));
\<close>

text \<open>the major parent of the host of the view gr2 is a gc by a rule of the theory, which a
  search finds there: the copy of a rule of gc declared afterwards is not declared at gr2.v, and
  the rule as it is applies; at gr.v the copy is declared\<close>

concept 'a gr2 = "'a gm" + v: "'a gc" where carrier = carrier

consts gfx :: "'a set \<Rightarrow> 'a"

lemma gr2_gc [concept_intro]: "gr2 S \<Longrightarrow> gc (gr2.gm S)"
  sorry
lemma (in gc) gx [simp]: "gfx (gm.carrier \<S>) = gm.one \<S>"
  sorry

ML \<open>
val _ = Test.check "gr2.v: no copy of a rule of gc where a search finds the parent a gc"
  (not (Test.has \<^context> "gr2.v" "gfx"));
val _ = Test.check "gr2.v: the rule of gc as it is applies"
  (Test.by_simp \<^context> "gr2 R \<Longrightarrow> gfx (gm.carrier (gr2.gm R)) = gm.one (gr2.gm R)");
val _ = Test.check "gr.v: the copy of that rule"
  (Test.has \<^context> "gr.v" "gfx (gm.carrier (gr.gm ?");
\<close>

text \<open>an instance in the concept gr2 with the components of its major parent: a rule of gc
  matches there on gr2.gm S, which a search finds a gc: no copy.  The search does not need the
  premise of the concept: the fact of the instance gives gr2 S and gc (gr2.gm S) by itself\<close>

concept_instance (in gr2) gk: gc
  where carrier = "gm.carrier (gr2.gm \<S>)" (transparent)  one = "gm.one (gr2.gm \<S>)" (transparent)
  sorry

consts gfu :: "'a set \<Rightarrow> 'a"

lemma (in gc) gu [simp]: "gfu (gm.carrier \<S>) = gm.one \<S>"
  sorry

ML \<open>
val _ = Test.check "gr2.gk: opened" (Test.is_open \<^context> "gr2.gk");
val _ = Test.check "gr2.gk: no copy of a rule of gc that matches on gr2.gm, which a search finds a gc"
  (not (Test.has \<^context> "gr2.gk" "gfu"));
val _ = Test.check "gr.v: the copy of that rule, for comparison"
  (Test.has \<^context> "gr.v" "gfu (gm.carrier (gr.gm ?");
\<close>

text \<open>at an instance in a concept that keeps the operations of the host, a rule that names
  them alone matches on the host, which is a monoid: no copy (5.3, "what an import brings":
  no rule twice under the premise concept (...)), neither there nor at the instances of the
  concept\<close>

ML \<open>
val _ = Test.check "monoid.sub: no copy of l_three, which matches on the host"
  (not (Test.has \<^context> "monoid.sub"
    "monoid.mult ?S (monoid.one ?S) (monoid.mult ?S (monoid.one ?S) (monoid.mult ?S (monoid.one ?S) ?x)) = ?x"));
val _ = Test.check "zint: no copy of the note of l_three through monoid.sub"
  (not (Test.has \<^context> "zint"
    "concept (monoid.sub zint ?H); ?x \<in> ?H\<rbrakk> \<Longrightarrow> 0 + (0 + (0 + ?x)) = ?x"));
\<close>

section \<open>Extended cong rules\<close>

text \<open>a relation registered in the theory.  A cong rule of a concept for it is imported where
  the operation is rewritten, and registered as an extended cong rule; a copy that is no
  extended cong rule is not made; a deletion follows.  A simp rule of the relation is read by
  its sides\<close>

definition ueqx :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where "ueqx x y \<longleftrightarrow> x = y"

lemma ueqx_refl: "ueqx x x"
  and ueqx_trans [trans]: "ueqx x y \<Longrightarrow> ueqx y z \<Longrightarrow> ueqx x z"
  by (simp_all add: ueqx_def)

declare ueqx_refl [cong "ueqx"]

lemma ueqx_cong [cong "ueqx"]: "ueqx x x' \<Longrightarrow> ueqx y y' \<Longrightarrow> ueqx x y = ueqx x' y'"
  by (simp add: ueqx_def)

consts opx :: "nat \<Rightarrow> nat \<Rightarrow> nat"

concept 'a xc = carrier :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  + assumes idem: "ueqx (op x x) x"

lemma (in xc) op_cong [cong "ueqx"]:
  "ueqx x x' \<Longrightarrow> ueqx y y' \<Longrightarrow> ueqx (xc.op \<S> x y) (xc.op \<S> x' y')"
  sorry

lemma (in xc) op_idem [simp]: "ueqx (xc.op \<S> x x) x"
  sorry

concept_instance xn: xc
  where carrier = "UNIV :: nat set" (transparent)  op = opx (transparent)
  sorry

concept_instance (in xc) xs: xc
  where carrier = A (transparent)  op = "xc.op \<S>" (transparent)
  if s: "A \<subseteq> xc.carrier \<S>"
  for A :: "'a set"
  sorry

ML \<open>
fun extended_congs ctxt =
  maps #2 (#extended_congs (Raw_Simplifier.dest_extended (simpset_of ctxt)))
  |> map (Test.shown ctxt o Thm.transfer' ctxt);
val _ = Test.out ("  extended cong rules: " ^ commas (extended_congs \<^context>));
val _ = Test.check "xn: the copy of the cong rule is held"
  (Test.has \<^context> "xn" "ueqx (opx ?x ?y) (opx ?x' ?y')");
val _ = Test.check "xn: and registered as an extended cong rule of opx"
  (exists (String.isSubstring "ueqx (opx ?x ?y) (opx ?x' ?y')") (extended_congs \<^context>));
val _ = Test.check "xn: the simp rule of the relation is held"
  (Test.has \<^context> "xn" "ueqx (opx ?x ?x) ?x");
val _ = Test.check "xn: the two copies rewrite under the relation"
  (can (Goal.prove \<^context> ["a1", "b"] []
    \<^prop>\<open>ueqx (opx (opx a1 a1) b) (opx a1 b)\<close>) (fn {context, ...} => simp_tac context 1));
val _ = Test.check "xc.xs: no copy of the cong rule, which has the parameter only in a condition and so is no extended cong rule"
  (not (Test.has \<^context> "xc.xs" "ueqx (xc.op"));
\<close>

text \<open>a cong rule with a premise on its subscript (5.3, the subscript premise): at a global
  instance without parameters it is the copy above; at one with parameters the subscript is
  renamed, one equation of each parameter; an equation whose parameter the rewriting takes out
  is gone\<close>

consts opw :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"

lemma (in xc) op_cong_sub [cong "ueqx"]:
  "\<S> = G' \<Longrightarrow> ueqx x x' \<Longrightarrow> ueqx y y' \<Longrightarrow> ueqx (xc.op \<S> x y) (xc.op G' x' y')"
  sorry

concept_instance xw: xc
  where carrier = "{j}" (transparent)  op = "opw k" (transparent)
  for k j :: nat
  sorry

ML \<open>
fun copy_with ctxt site part =
  (case Test.site ctxt site of
    SOME full =>
      Concept_Import.copies_at (Proof_Context.theory_of ctxt) full
      |> map #copy |> filter (String.isSubstring part o Test.shown ctxt)
  | NONE => []);
val _ = Test.check "xn: the copy of the rule with a subscript premise is that of op_cong"
  (let
    val copies = map #copy (Concept_Import.copies_at \<^theory> (the (Test.site \<^context> "xn")));
    fun named n = filter (fn th => String.isSuffix n (#1 (Thm.get_name_hint th))) copies;
  in
    (case (named ".op_cong_sub", named ".op_cong") of
      ([th], [th']) => Thm.eq_thm_prop (th, th')
    | _ => false)
  end);
val _ = Test.check "xw: simp rewrites the subscript under the copy of the rule with a subscript premise"
  (can (Goal.prove \<^context> ["k", "a1", "b"] []
    \<^prop>\<open>ueqx (opw (k + 0) (opw k a1 a1) b) (opw k a1 b)\<close>) (fn {context, ...} => simp_tac context 1));
val _ = Test.check "xw: the copy keeps an equation of the parameter of the subscript, and no other"
  (let val ths = copy_with \<^context> "xw" "ueqx (opw" in
    Test.out ("  copies at xw: " ^ commas (map (Test.shown \<^context>) ths));
    exists (fn th =>
      Thm.nprems_of th = 3 andalso
      String.isSubstring "?k = ?k'" (Test.shown \<^context> th) andalso
      String.isSubstring "ueqx (opw ?k ?x ?y) (opw ?k' ?x' ?y')" (Test.shown \<^context> th)) ths
  end);
val _ = Test.check "xw: and is registered as an extended cong rule of opw"
  (exists (String.isSubstring "ueqx (opw ?k ?x ?y) (opw ?k' ?x' ?y')") (extended_congs \<^context>));
\<close>

text \<open>at xn the copies of op_cong and op_cong_sub are one proposition, so their one registration
  goes with the deletion, as in stock; at xw they differ\<close>

declare (in xc) op_cong [cong del "ueqx"]

ML \<open>
val _ = Test.check "xn: after the deletion the extended cong rule of opx is gone"
  (not (exists (String.isSubstring "ueqx (opx ?x ?y) (opx ?x' ?y')") (extended_congs \<^context>)));
val _ = Test.check "xw: after the deletion the copy of op_cong is gone"
  (not (exists (String.isSubstring "ueqx (opw ?k ?x ?y) (opw ?k ?x' ?y')") (extended_congs \<^context>)));
val _ = Test.check "xw: and the copy of op_cong_sub stays"
  (exists (String.isSubstring "ueqx (opw ?k ?x ?y) (opw ?k' ?x' ?y')") (extended_congs \<^context>));
\<close>

text \<open>a cong rule of gc whose general form matches its copy at the view gr.v only on the major
  parent of the host, which is no gc: the copy is declared (the criterion, as for gz above).  A simp
  rule of the relation whose two sides are the same is not declared, as such an equation is not\<close>

consts gcx :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a"

lemma (in gc) gcx_cong [cong "ueqx"]:
  "ueqx x x' \<Longrightarrow> ueqx (gcx (gm.carrier \<S>) x) (gcx (gm.carrier \<S>) x')"
  sorry

lemma (in xc) op_same [simp]: "ueqx (xc.op \<S> x x) (xc.op \<S> x x)"
  sorry

ML \<open>
val _ = Test.check "gr.v: the copy of a cong rule of gc that matches on the major parent of the host"
  (Test.has \<^context> "gr.v" "ueqx (gcx (gm.carrier (gr.gm ?");
val _ = Test.check "xn: no copy of a simp rule of the relation with the same two sides"
  (not (Test.has \<^context> "xn" "ueqx (opx ?x ?x) (opx ?x ?x)"));
\<close>

ML \<open>
val _ = Test.check "gr2.v: no copy of the cong rule of gc, covered by the general rule on a gc"
  (not (Test.has \<^context> "gr2.v" "gcx"));
val _ = Test.check "gr2.gk: neither"
  (not (Test.has \<^context> "gr2.gk" "gcx"));
\<close>

text \<open>a copy that the general rule does not cover, its left side on a structure where the concept
  holds: its premise has a hypothesis on the carrier, which the instance changes\<close>

consts xf :: "'a set \<Rightarrow> 'a set"

concept_instance (in xc) xk: xc
  where carrier = "xf (xc.carrier \<S>)" (transparent)  op = "xc.op \<S>" (transparent)
  sorry

lemma (in xc) hyp_cong [cong "ueqx"]:
  "(x \<in> xc.carrier \<S> \<Longrightarrow> ueqx y y') \<Longrightarrow> ueqx (xc.op \<S> x y) (xc.op \<S> x y')"
  sorry

ML \<open>
val _ = Test.check "xc.xk: the copy of a cong rule that the general rule does not cover"
  (Test.has \<^context> "xc.xk" "\<in> xf (xc.carrier ?");
\<close>

text \<open>the forms of a cong rule with a subscript premise (5.3): the rule as filled where it is a
  cong rule (the premise on a field that the rewriting changes in place, at an instance with a
  parameter and at a view, and at an instance without parameters, where the step would freeze
  the argument); the subscript premise made equations (xw above); those equations discharged
  where the rewriting leaves a parameter inside an argument\<close>

consts gk2 :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a"
consts gk3 :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a"

lemma (in xc) gk2_cong [cong "ueqx"]:
  "xc.carrier \<S> = A' \<Longrightarrow> ueqx x x' \<Longrightarrow> ueqx (gk2 (xc.carrier \<S>) x) (gk2 A' x')"
  sorry

concept_instance xl: xc
  where carrier = "{..<n}" (transparent)  op = opx (transparent)
  for n :: nat
  sorry

lemma (in gc) gk3_cong [cong "ueqx"]:
  "gm.carrier \<S> = A' \<Longrightarrow> ueqx x x' \<Longrightarrow> ueqx (gk3 (gm.carrier \<S>) x) (gk3 A' x')"
  sorry

concept 'a yc = carrier :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

lemma (in yc) yop_cong [cong "ueqx"]:
  "\<S> = G' \<Longrightarrow> ueqx x x' \<Longrightarrow> ueqx y y' \<Longrightarrow> ueqx (yc.op \<S> x y) (yc.op G' x' y')"
  sorry

concept_instance yw: yc
  where carrier = UNIV (transparent)  op = "opw (Suc k)" (transparent)
  for k :: nat
  sorry

ML \<open>
val _ = Test.check "xl: the rule as filled, the premise on the carrier kept"
  (exists (String.isSubstring "ueqx (gk2 {..<?n} ?x) (gk2 ?A' ?x')") (extended_congs \<^context>));
val _ = Test.check "gr.v: the rule as filled, the premise on the carrier of the host kept"
  (Test.has \<^context> "gr.v" "gm.carrier (gr.gm ?\<S>) = ?A'");
val _ = Test.check "yw: the equation discharged, the subscript in an argument"
  (exists (String.isSubstring "ueqx (opw (Suc ?k) ?x ?y) (opw (Suc ?k) ?x' ?y')") (extended_congs \<^context>));
val _ = Test.check "xn: the rule as filled, where the subscript step would freeze the carrier"
  (exists (String.isSubstring "ueqx (gk2 UNIV ?x) (gk2 ?A' ?x')") (extended_congs \<^context>));
\<close>

text \<open>a simp rule of a relation with a parameter: a variable of its premise that only the relation
  has is bound by a match\<close>

definition ueqm :: "nat \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where "ueqm n x y \<longleftrightarrow> x = y"

lemma ueqm_refl: "ueqm n x x"
  and ueqm_trans [trans]: "ueqm n x y \<Longrightarrow> ueqm n y z \<Longrightarrow> ueqm n x z"
  by (simp_all add: ueqm_def)

declare ueqm_refl [cong "ueqm n"]

lemma (in xc) op_idem_m [simp]: "0 < n \<Longrightarrow> ueqm n (xc.op \<S> x x) x"
  sorry

ML \<open>
val _ = Test.check "xn: the copy of a simp rule of a relation with a parameter"
  (Test.has \<^context> "xn" "ueqm ?n (opx ?x ?x) ?x");
\<close>

text \<open>a cong rule written before its relation is registered: read by the relation of its shape,
  as [cong "R"] reads it, its copy is kept and acts once the relation is registered (4.4)\<close>

definition ueqy :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where "ueqy x y \<longleftrightarrow> x = y"

lemma (in xc) op_cong_y [cong "ueqy"]:
  "ueqy x x' \<Longrightarrow> ueqy y y' \<Longrightarrow> ueqy (xc.op \<S> x y) (xc.op \<S> x' y')"
  sorry

ML \<open>
val _ = Test.check "xn: the copy of a cong rule whose relation is not registered yet is held"
  (Test.has \<^context> "xn" "ueqy (opx ?x ?y) (opx ?x' ?y')");
val _ = Test.check "xc.xk: no copy of it, covered by the general rule"
  (not (Test.has \<^context> "xc.xk" "ueqy (xc.op"));
\<close>

lemma (in xc) op_cong_sub_y [cong "ueqy"]:
  "\<S> = G' \<Longrightarrow> ueqy x x' \<Longrightarrow> ueqy y y' \<Longrightarrow> ueqy (xc.op \<S> x y) (xc.op G' x' y')"
  sorry

lemma (in xc) op_cong_y1 [cong "ueqy"]: "ueqy x x' \<Longrightarrow> ueqy (xc.op \<S> x y) (xc.op \<S> x' y)"
  sorry

ML \<open>
val _ = Test.check "xw: the copy of the rule with a subscript premise, its relation not registered yet"
  (exists (String.isSubstring "ueqy (opw ?k ?x ?y) (opw ?k' ?x' ?y')") (extended_congs \<^context>));
val _ = Test.check "xn: the copy of a second such rule is declared"
  (exists (String.isSubstring "ueqy (opx ?x ?y) (opx ?x' ?y)") (extended_congs \<^context>));
\<close>

text \<open>deleted before the relation is registered, the copy goes too: the deletion reads it by the
  relation of its shape\<close>

declare (in xc) op_cong_y1 [cong del "ueqy"]

ML \<open>
val _ = Test.check "xn: deleted before its relation is registered, the copy is gone"
  (not (exists (String.isSubstring "ueqy (opx ?x ?y) (opx ?x' ?y)") (extended_congs \<^context>)));
\<close>

text \<open>an equation with a premise of a registered relation, then one of a relation not registered
  yet: written as [cong "ueqx"], the relation of its first premise; the other premise is read by
  its shape.  The copy is held and deleted as the others (4.4)\<close>

lemma (in xc) op_cong_mix [cong "ueqx"]:
  "ueqx x x' \<Longrightarrow> ueqy y y' \<Longrightarrow> xc.op \<S> x y = xc.op \<S> x' y'"
  sorry

ML \<open>
fun mixed s = String.isSubstring "ueqx ?x ?x'" s andalso String.isSubstring "ueqy ?y ?y'" s;
val _ = Test.check "xn: the copy of an equation with premises of two relations, one not registered, is held"
  (Test.has \<^context> "xn" "opx ?x ?y = opx ?x' ?y'");
val _ = Test.check "xn: and the copy of the equation is registered as an extended cong rule"
  (exists (fn s => mixed s andalso String.isSubstring "opx ?x' ?y'" s) (extended_congs \<^context>));
\<close>

declare (in xc) op_cong_mix [cong del "ueqx"]

ML \<open>
val _ = Test.check "xn: the copy of the equation is gone after the deletion"
  (not (exists mixed (extended_congs \<^context>)));
\<close>

lemma ueqy_refl: "ueqy x x"
  and ueqy_trans [trans]: "ueqy x y \<Longrightarrow> ueqy y z \<Longrightarrow> ueqy x z"
  by (simp_all add: ueqy_def)

declare ueqy_refl [cong "ueqy"]

lemma ueqy_cong [cong "ueqy"]: "ueqy x x' \<Longrightarrow> ueqy y y' \<Longrightarrow> ueqy x y = ueqy x' y'"
  by (simp add: ueqy_def)

lemma (in xc) op_idem_y [simp]: "ueqy (xc.op \<S> x x) x"
  sorry

ML \<open>
val _ = Test.check "xn: once the relation is registered, the copy rewrites under it"
  (can (Goal.prove \<^context> ["a1", "b"] []
    \<^prop>\<open>ueqy (opx (opx a1 a1) b) (opx a1 b)\<close>) (fn {context, ...} => simp_tac context 1));
\<close>

section \<open>Equations that rewrite in a cycle\<close>

text \<open>every run of the selector Simpset has the loop detection of the simplifier at "skip"
  (Concept_Type.put_selector_simpset): where an equation of an instance and a rule of
  concept_import_simp rewrite in a cycle at one position, the copy has the least term of the
  cycle and is rewritten elsewhere as without the cycle; where a term comes back inside its own
  result, the copy is the rule as it is (6.5 of CONCEPT_DESIGN_E_IMPORT.md).  The instance lqc
  comes before the rule lqba: after it, its equation would be redundant and left out (8.2 of
  CONCEPT_DESIGN_C_INSTANCE.md), and nothing would rewrite in a cycle\<close>

consts lqt :: "'a \<Rightarrow> bool"
consts lqa :: "'a \<Rightarrow> nat"  lqb :: "'a \<Rightarrow> nat"  lqd :: "'a \<Rightarrow> nat"
  lqk :: "nat \<Rightarrow> nat"

concept 'a lq = carrier :: "'a set"

concept_instance lqc: lq where carrier = "UNIV :: nat set" (transparent)
  rewrites "lqa lqc = lqb lqc"
  sorry

concept_instance lqr: lq where carrier = "UNIV :: nat set" (transparent)
  rewrites "lqd lqr = lqk (lqd lqr)"
  sorry

lemma lqba [concept_import_simp]: "lqb y = lqa y"
  sorry

lemma (in lq) lq_cyc [simp, concept_export]: "x \<in> lq.carrier \<S> \<Longrightarrow> lqt (lqb \<S>) = True"
  sorry
lemma (in lq) lq_rec [simp, concept_export]: "x \<in> lq.carrier \<S> \<Longrightarrow> lqt (lqd \<S>) = True"
  sorry

ML \<open>
val _ = ["lqc", "lqr"] |> List.app (fn site =>
  List.app (fn s => Test.out ("  copy at " ^ site ^ ": " ^ s)) (Test.copies \<^context> site));
val _ = Test.check "the equation of lqc is kept, so that it and lqba rewrite in a cycle"
  (Test.fact \<^context> "lqc.rewrites" "lqa lqc = lqb lqc");
val _ = Test.check "a cycle of an equation of lqc and a rule of concept_import_simp: the least term, the premise gone"
  (Test.holds \<^context> "lqc" "lqt (lqa lqc)");
val _ = Test.check "the same rule where nothing rewrites in a cycle"
  (Test.holds \<^context> "lqr" "lqt (lqa lqr)");
val _ = Test.check "a term that comes back inside its own result: the rule as it is, the premise kept"
  (Test.holds \<^context> "lqr" "?x \<in> lq.carrier lqr \<Longrightarrow> lqt (lqd lqr) = True");
\<close>

text \<open>making a copy in a cycle prints no warning of the loop (6.4 of CONCEPT_DESIGN_E_IMPORT.md):
  a rule without a declaration, whose copy copy_at makes now\<close>

lemma (in lq) lq_cyc_k: "lqk (lqb \<S>) = 0"
  sorry

ML_file "../thread_messages.ML"

ML \<open>
val (lq_copy, lq_warnings) =
  Thread_Messages.warnings (fn () =>
    Concept_Import.copy_at \<^context> {first = false} Position.none 1 @{thm lq.lq_cyc_k} @{thm lqc});
val _ = List.app (fn s => Test.out ("  warning: " ^ s)) lq_warnings;
val _ = Option.app (fn th => Test.out ("  copy_at: " ^ Test.shown \<^context> th)) lq_copy;
val _ = Test.check "a copy made in a cycle: the least term, and no warning"
  (null lq_warnings andalso
    (case lq_copy of
      SOME th => Test.shown \<^context> th = "lqk (lqa lqc) = 0"
    | NONE => false));
\<close>


section \<open>Premises that become True or False\<close>

text \<open>at tui, whose carrier is UNIV, a premise x \<in> carrier becomes True.  True is taken out of
  the inside of each premise, and a premise that is True is pruned; what the copy consumes and
  the names of its cases follow (6.4 of CONCEPT_DESIGN_E_IMPORT.md).  An elim or dest whose
  premises that its tool matches are all pruned is not declared so, also where it is marked,
  not held, and named where it is marked; a copy with a premise False, an empty one, gets no
  declaration and no name, also where it is marked (5 of CONCEPT_DESIGN_E_IMPORT.md)\<close>

consts tagu :: "'a \<Rightarrow> bool"  tagw :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"
  tagv :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a tu = carrier :: "'a set"

concept_instance tui: tu where carrier = "UNIV :: nat set" (transparent) by -

lemma (in tu) tuE [consumes 2, elim]:
  "x \<in> tu.carrier \<S> \<Longrightarrow> tagw (tu.carrier \<S>) x \<Longrightarrow> (tagu x \<Longrightarrow> P) \<Longrightarrow> P"
  sorry
lemma (in tu) tuD [dest]: "x \<in> tu.carrier \<S> \<Longrightarrow> tagv (tu.carrier \<S>) x x \<Longrightarrow> tagu x"
  sorry
declare (in tu) tuD [concept_export]
lemma (in tu) tuDm [dest, concept_export]:
  "x \<in> tu.carrier \<S> \<Longrightarrow> tagw (tu.carrier \<S>) x \<Longrightarrow> tagv (tu.carrier \<S>) x x"
  sorry
lemma (in tu) tuD0 [dest]: "x \<in> tu.carrier \<S> \<Longrightarrow> tagv (tu.carrier \<S>) x x"
  sorry
lemma (in tu) tuE1 [elim]: "x \<in> tu.carrier \<S> \<Longrightarrow> (tagw (tu.carrier \<S>) x \<Longrightarrow> P) \<Longrightarrow> P"
  sorry
lemma (in tu) tuI [intro]:
  "(\<And>y. y \<in> tu.carrier \<S> \<Longrightarrow> tagu y) \<Longrightarrow> (\<And>y. tagu y \<Longrightarrow> y \<in> tu.carrier \<S>) \<Longrightarrow>
    tagw (tu.carrier \<S>) x"
  sorry
lemma (in tu) tuF [simp, concept_export]:
  "x \<notin> tu.carrier \<S> \<Longrightarrow> tagw (tu.carrier \<S>) x = tagu x"
  sorry
lemma (in tu) tuP [intro]:
  "x \<in> tu.carrier \<S> \<Longrightarrow> y \<in> tu.carrier \<S> \<Longrightarrow> tagv (tu.carrier \<S>) x y"
  sorry
lemma tuN [consumes 1, case_names a b, intro]:
  "tu S \<Longrightarrow> tagu x \<Longrightarrow> x \<in> tu.carrier S \<Longrightarrow> tagu y \<Longrightarrow> tagv (tu.carrier S) x y"
  sorry
lemma (in tu) tuC1 [case_names inside outside, concept_export]:
  "(x \<in> tu.carrier \<S> \<Longrightarrow> tagu x \<Longrightarrow> P) \<Longrightarrow> (x \<notin> tu.carrier \<S> \<Longrightarrow> P) \<Longrightarrow> P"
  sorry
lemma (in tu) tuC2 [case_names outside inside, concept_export]:
  "(x \<notin> tu.carrier \<S> \<Longrightarrow> P) \<Longrightarrow> (x \<in> tu.carrier \<S> \<Longrightarrow> tagv (tu.carrier \<S>) x x \<Longrightarrow> P) \<Longrightarrow> P"
  sorry
lemma tuG [consumes 1]: "x \<in> tu.carrier S \<Longrightarrow> tagu x \<Longrightarrow> tu S \<Longrightarrow> tagv (tu.carrier S) x x"
  sorry

lemmas oc_tuG = tuG[of_concept "tu tui"]

ML \<open>
(*the copies that a site holds with exactly this text*)
fun site_copies ctxt site text =
  Concept_Import.copies_at (Proof_Context.theory_of ctxt) (the (Test.site ctxt site))
  |> map #copy |> filter (fn copy => Test.shown ctxt copy = text);
fun is_classical ctxt text = member (op =) (Test.classical_rules ctxt "UNIV") text;
(*the names of the cases of a rule, as the cases method reads them*)
fun case_names ctxt label th =
  let
    val names = map (#1 o #1) (#cases (Rule_Cases.concept_get ctxt th));
    val _ = Test.out ("  cases of " ^ label ^ ": " ^ commas names);
  in names end;

val tuE_copy = "\<lbrakk>tagw UNIV ?x; tagu ?x \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P";
val _ = Test.check "tui: an elim that consumes 2, one of them pruned: an elim that consumes 1"
  (is_classical \<^context> tuE_copy andalso
    map Rule_Cases.get_consumes (site_copies \<^context> "tui" tuE_copy) = [1]);

val tuD_copy = "tagv UNIV ?x ?x \<Longrightarrow> tagu ?x";
val _ = Test.check "tui: a dest whose first premise is pruned: no dest, not held, and named where marked"
  (not (is_classical \<^context> tuD_copy) andalso not (Test.holds \<^context> "tui" tuD_copy) andalso
    Test.fact \<^context> "tui.tuD" tuD_copy);
val tuDm_copy = "tagw UNIV ?x \<Longrightarrow> tagv UNIV ?x ?x";
val _ = Test.check "tui: a dest marked with it, its first premise pruned: no dest, not held, named"
  (not (is_classical \<^context> tuDm_copy) andalso not (Test.holds \<^context> "tui" tuDm_copy) andalso
    Test.fact \<^context> "tui.tuDm" tuDm_copy);
val _ = Test.check "tui: a dest whose only premise is pruned: no dest, not held"
  (not (is_classical \<^context> "tagv UNIV ?x ?x") andalso
    not (Test.holds \<^context> "tui" "tagv UNIV ?x ?x") andalso
    Test.shown \<^context> @{thm tu.tuD0[of_concept "tu tui"]} = "tagv UNIV ?x ?x");
val tuE1_copy = "(tagw UNIV ?x \<Longrightarrow> ?P) \<Longrightarrow> ?P";
val _ = Test.check "tui: an elim whose first premise is pruned: no elim, not held, named"
  (not (is_classical \<^context> tuE1_copy) andalso not (Test.holds \<^context> "tui" tuE1_copy) andalso
    Test.fact \<^context> "tui.tuE1" tuE1_copy);

val _ = Test.check "tui: True out of the inside of a premise, and a premise that only this makes True pruned"
  (is_classical \<^context> "(\<And>y. tagu y) \<Longrightarrow> tagw UNIV ?x");

val _ = Test.check "tui: a copy with a premise False, marked: no declaration, no name, not held"
  (null (Test.simp_rules \<^context> "tagw UNIV") andalso
    not (can (Proof_Context.get_thms \<^context>) "tui.tuF") andalso
    not (Test.has \<^context> "tui" "False"));

val _ = Test.check "tui: both premises pruned, none is left"
  (case site_copies \<^context> "tui" "tagv UNIV ?x ?y" of
    [copy] => Thm.no_prems copy andalso is_classical \<^context> "tagv UNIV ?x ?y"
  | _ => false);

(*tuN consumes tu S and tagu x, the attribute counting the premises that are not concept
  premises; its cases a and b are the other two premises*)
val _ = Test.check "tui: a pruned premise of a case: the name goes, the next case keeps its premise"
  (case site_copies \<^context> "tui" "\<lbrakk>tagu ?x; tagu ?y\<rbrakk> \<Longrightarrow> tagv UNIV ?x ?y" of
    [copy] =>
      let
        val (cases, consumes) = Rule_Cases.get copy;
        val _ = Test.out ("  cases: " ^ commas (map (#1 o #1) cases) ^ "; consumes " ^
          string_of_int consumes);
      in map (#1 o #1) cases = ["b"] andalso consumes = 1 end
  | _ => false);

(*tuC1 and tuC2 consume nothing: their cases are those of the own premises*)
val _ = Test.check "tui: a rule that consumes nothing, one case pruned: the name of that case goes"
  (Test.fact \<^context> "tui.tuC1" "(tagu ?x \<Longrightarrow> ?P) \<Longrightarrow> ?P" andalso
    case_names \<^context> "tui.tuC1" (Proof_Context.get_thm \<^context> "tui.tuC1") = ["inside"] andalso
    Test.fact \<^context> "tui.tuC2" "(tagv UNIV ?x ?x \<Longrightarrow> ?P) \<Longrightarrow> ?P" andalso
    case_names \<^context> "tui.tuC2" (Proof_Context.get_thm \<^context> "tui.tuC2") = ["inside"]);

(*tuG consumes x \<in> carrier S, which is pruned; of_concept fills its third premise*)
val _ = Test.check "of_concept at the third premise, the premise that it consumed pruned: it consumes none"
  (Test.shown \<^context> @{thm oc_tuG} = "tagu ?x \<Longrightarrow> tagv UNIV ?x ?x" andalso
    Rule_Cases.get_consumes @{thm oc_tuG} = 0);
\<close>

text \<open>UNIV_I and the equation d of zr taken out of the selector Simpset: a copy made afterwards
  keeps x \<in> UNIV, and the selector Simpset leaves dbl zr as it is.  of_concept makes its copy
  afresh, so that keeps x \<in> UNIV too\<close>

declare UNIV_I [concept_import_simp del]
declare zr.d [concept_import_simp del]

lemma (in tu) tuK [simp]:
  "x \<in> tu.carrier \<S> \<Longrightarrow> tagw (tu.carrier \<S>) x = tagv (tu.carrier \<S>) x x"
  sorry

lemmas oc_tuE1 = tu.tuE1[of_concept "tu tui"]
lemmas oc_tuD0 = tu.tuD0[of_concept "tu tui"]

ML \<open>
val _ = Test.check "zr.d [concept_import_simp del]: dbl zr 5 is left as it is"
  (Thm.is_reflexive (Concept_Type.selector_conv \<^context> \<^cterm>\<open>dbl zr (5::int)\<close>));
\<close>

declare UNIV_I [concept_import_simp]
declare zr.d [concept_import_simp]

ML \<open>
val _ = Test.check "tui: after UNIV_I [concept_import_simp del] the premise stays"
  (Test.simp_copy \<^context> "tui" "?x \<in> UNIV \<Longrightarrow> tagw UNIV ?x = tagv UNIV ?x ?x");
val _ = Test.out ("  oc_tuE1: " ^ Test.shown \<^context> @{thm oc_tuE1} ^ "; oc_tuD0: " ^
  Test.shown \<^context> @{thm oc_tuD0});
val _ = Test.check "tui: of_concept makes the copies of tuE1 and tuD0 without UNIV_I: the premise stays"
  (Test.shown \<^context> @{thm oc_tuE1} =
      "\<lbrakk>?x \<in> UNIV; tagw UNIV ?x \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P" andalso
    Test.shown \<^context> @{thm oc_tuD0} = "?x \<in> UNIV \<Longrightarrow> tagv UNIV ?x ?x");
val _ = Test.check "zr.d [concept_import_simp] again: dbl zr 5 is rewritten"
  (not (Thm.is_reflexive (Concept_Type.selector_conv \<^context> \<^cterm>\<open>dbl zr (5::int)\<close>)));
\<close>

text \<open>a view whose carrier is UNIV: a copy that is t = t there, or has a premise False, makes no
  note of the host, being so at every instance; tuE makes one.  A declaration on hold goes with
  no note of the host, as the premises stay lost at every instance (5 of
  CONCEPT_DESIGN_E_IMPORT.md); a marked note goes with its name\<close>

lemma (in tu) tuT [simp]: "tagw (tu.carrier \<S>) x = tagw UNIV x"
  sorry

concept 'a tuh = carrier :: "'a set" + v: "'a tu" where carrier = "UNIV"

ML \<open>
(*the notes of a concept made at a site whose name ends so, of a rule of tu by this name*)
fun made_at ctxt concept site name =
  Test.notes ctxt concept |> filter (fn {id, origin, ...} =>
    (case (id, origin) of
      (Concept_Import.Made (n, _), SOME (original, _)) =>
        String.isSuffix ("." ^ site) (hd (space_explode " " n)) andalso
        Long_Name.base_name (#1 (Thm.get_name_hint original)) = name
    | _ => false));
val _ = Test.check "tuh.v: no note of the host from a copy that is t = t or has a premise False"
  (null (made_at \<^context> "tuh" "tuh.v" "tuT") andalso
    null (made_at \<^context> "tuh" "tuh.v" "tuF") andalso
    not (null (made_at \<^context> "tuh" "tuh.v" "tuE")));
(*the rules of the notes of tuh, which have the copies at its view: as no match binds the variable
  of the premise of tuh, the site declares, and so holds, none but the marked*)
fun tuh_rules text =
  Test.notes \<^context> "tuh" |> map #rule |> filter (fn th => Test.shown \<^context> th = text);
val _ = Test.check "tuh.v: no declaration of a copy that leaves the structure open"
  (not (is_classical \<^context> "\<lbrakk>tuh ?\<S>; tagw UNIV ?x; tagu ?x \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P"));
val _ = Test.check "tuh.v: the copies with the premise of tuh in front consume one more"
  (map Rule_Cases.get_consumes
      (tuh_rules "\<lbrakk>tuh ?\<S>; tagw UNIV ?x; tagu ?x \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P") = [2] andalso
    (case tuh_rules "\<lbrakk>tuh ?\<S>; tagu ?x; tagu ?y\<rbrakk> \<Longrightarrow> tagv UNIV ?x ?y" of
      [copy] =>
        let val (cases, consumes) = Rule_Cases.get copy
        in map (#1 o #1) cases = ["b"] andalso consumes = 2 end
    | _ => false));
val _ = Test.check "tuh.v: a rule that consumes nothing, one case pruned: the name of that case goes"
  (map (case_names \<^context> "tuC1 at tuh.v")
      (site_copies \<^context> "tuh.v" "\<lbrakk>tuh ?\<S>; tagu ?x \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P") = [["inside"]] andalso
    map (case_names \<^context> "tuC2 at tuh.v")
      (site_copies \<^context> "tuh.v" "\<lbrakk>tuh ?\<S>; tagv UNIV ?x ?x \<Longrightarrow> ?P\<rbrakk> \<Longrightarrow> ?P") =
      [["inside"]]);
\<close>

concept_instance tuhi: tuh where carrier = "UNIV :: int set" (transparent) by -

ML \<open>
(*the facts below an instance with this base name, as they are shown*)
fun named_below ctxt instance base =
  Facts.dest_static false [] (Global_Theory.facts_of (Proof_Context.theory_of ctxt))
  |> filter (fn (name, _) =>
      (case Long_Name.explode name of
        _ :: i :: (more as _ :: _) => i = instance andalso List.last more = base
      | _ => false))
  |> map (fn (name, ths) =>
      let val texts = map (Test.shown ctxt) ths
      in Test.out ("  " ^ name ^ ": " ^ commas texts); texts end);
val _ = Test.check "tuhi: the marked dests are named there, not held, no dest"
  (not (is_classical \<^context> tuD_copy) andalso not (is_classical \<^context> tuDm_copy) andalso
    not (Test.holds \<^context> "tuhi" tuD_copy) andalso not (Test.holds \<^context> "tuhi" tuDm_copy) andalso
    named_below \<^context> "tuhi" "tuD" = [[tuD_copy]] andalso
    named_below \<^context> "tuhi" "tuDm" = [[tuDm_copy]]);
(*the copies at tui and at tuhi print the same*)
val _ = Test.check "tuhi: the rules that tuh.v leaves undeclared are declared, and named"
  (length (filter (fn t => t = "\<lbrakk>tagu ?x; tagu ?y\<rbrakk> \<Longrightarrow> tagv UNIV ?x ?y")
      (Test.classical_rules \<^context> "tagv UNIV ?x ?y")) = 2 andalso
    length (filter (fn t => t = tuE_copy) (Test.classical_rules \<^context> "tagw UNIV ?x")) = 2 andalso
    named_below \<^context> "tuhi" "tuP" = [["tagv UNIV ?x ?y"]]);
\<close>

text \<open>a view on a concept whose header has an assumption that becomes True: the copy of its
  header note is True \<equiv> True, which makes no note of the host\<close>

concept 'a pth = carrier :: "'a set" + pt :: 'a + vp: "'a pointed" where carrier = "UNIV"  point = pt

ML \<open>
val _ = Test.check "pth.vp: no note of the host from a header note whose copy is True \<equiv> True"
  (not (exists (fn note as {origin, ...} => is_some origin andalso Test.is_header \<^context> note)
    (Test.notes \<^context> "pth")));
\<close>

text \<open>an instance in tu whose carrier is UNIV: the notes of tu that it makes\<close>

concept_instance (in tu) whole: tu where carrier = "UNIV" (transparent) by -

ML \<open>
val _ = Test.check "tu.whole: the note of the host from the marked tuDm carries no dest"
  (case made_at \<^context> "tu" "tu.whole" "tuDm" of
    [{sources, marked, ...}] => null sources andalso marked
  | _ => false);
val _ = Test.check "tu.whole: the note of the host from tuE consumes the premises up to tagw UNIV x"
  (case made_at \<^context> "tu" "tu.whole" "tuE" of
    [{rule, ...}] =>
      let
        val n = Rule_Cases.get_consumes rule;
        val _ = Test.out ("  " ^ Test.shown \<^context> rule ^ "; consumes " ^ string_of_int n);
      in
        n > 0 andalso
        String.isPrefix "tagw UNIV" (Test.shown_term \<^context> (nth (Thm.prems_of rule) (n - 1)))
      end
  | _ => false);
val _ = Test.check "tu.whole: no note of the host from a copy that is t = t or has a premise False"
  (null (made_at \<^context> "tu" "tu.whole" "tuT") andalso
    null (made_at \<^context> "tu" "tu.whole" "tuF") andalso
    not (null (made_at \<^context> "tu" "tu.whole" "tuE")));
\<close>

section \<open>Which copies get declarations and names\<close>

text \<open>A copy whose concept premises have a variable is declared only where a match of the tool
  binds all their variables and shows a structure.  A copy that is made to be judged has the name
  of its fact where it is changed and its structure is so shown\<close>

consts ngp :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"
consts ngr :: "'a \<Rightarrow> bool"
consts ngs :: "'a \<Rightarrow> bool"
consts ngu :: "'a \<Rightarrow> 'a"

named_theorems ng_tool

setup \<open>
  Context.theory_map
    (Concept_Import.add_handler "ng_tool"
      {needed = Concept_Import.needed_by_part (fn _ => fn th => [Thm.concl_of th]),
       declare = Concept_Import.apply_attribute, gathered = false,
       part = fn _ => fn th => [Thm.concl_of th],
       rules = fn _ => fn th => [{prems = Thm.prems_of th, bound = [Thm.concl_of th]}],
       matches_own_premise = K (K false),
       known_by = fn _ => fn th => [Thm.full_prop_of th],
       tools = ["ng_tool"],
       at_own = Concept_Import.Nothing, at_sites = true,
       deletion_where_added = false, pruned_on_hold = false})
\<close>

concept 'a ngm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes ng_ax [simp]: "ngp carrier one" and ng_bx: "ngp carrier (mult one one)"

lemma (in ngm) ng_one [intro, ng_tool]: "ngm.one \<S> \<in> ngm.carrier \<S>"
  sorry
lemma (in ngm) ng_closed [intro]:
  "x \<in> ngm.carrier \<S> \<Longrightarrow> y \<in> ngm.carrier \<S> \<Longrightarrow> ngm.mult \<S> x y \<in> ngm.carrier \<S>"
  sorry
lemma (in ngm) ng_ne [intro]: "ngm.carrier \<S> \<noteq> {}"
  sorry
lemma (in ngm) ng_unit [intro]: "x \<in> ngm.carrier \<S> \<Longrightarrow> ngs x"
  sorry
lemma (in ngm) ng_dest [dest]: "ngm.mult \<S> x y \<in> ngm.carrier \<S> \<Longrightarrow> ngr y"
  sorry
lemma (in ngm) ng_iff [iff]: "ngm.mult \<S> x x \<in> ngm.carrier \<S> \<longleftrightarrow> ngr x"
  sorry
lemma (in ngm) ng_plain: "ngm.mult \<S> (ngm.one \<S>) (ngm.one \<S>) = ngm.one \<S>"
  sorry
lemma (in ngm) ng_two [simp]:
  "ngu (ngu x) = ngu x" "ngm.mult \<S> (ngm.one \<S>) x = ngu x"
  sorry
lemma (in ngm) ng_forced [intro, concept_export]: "ngm.mult \<S> (ngm.one \<S>) x \<in> ngm.carrier \<S>"
  sorry

concept_instance (in ngm) nsub: ngm
  where carrier = H (transparent)  mult = "ngm.mult \<S>" (transparent)  one = "ngm.one \<S>" (transparent)
  if h: "H \<subseteq> ngm.carrier \<S>"
  for H :: "'a set"
  sorry

text \<open>an instance whose copies name the structure of the block and the parameter both: they are not
  too general\<close>

concept_instance (in ngm) ncap: ngm
  where carrier = "K \<inter> ngm.carrier \<S>" (transparent)  mult = "ngm.mult \<S>" (transparent)
    one = "ngm.one \<S>" (transparent)
  if h: "ngm.one \<S> \<in> K"
  for K :: "'a set"
  sorry

concept_instance nzi: ngm
  where carrier = "{0::int..9}" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  sorry

ML \<open>
val _ = Test.check "ngm.nsub: the unit in an arbitrary set is no intro rule"
  (null (Test.classical_rules \<^context> "concept (ngm.nsub ?S ?H) \<Longrightarrow> ngm.one ?S \<in> ?H"));
val _ = Test.check "ngm.nsub: nor is closure"
  (null (Test.classical_rules \<^context> "\<Longrightarrow> ngm.mult ?S ?x ?y \<in> ?H"));
val _ = Test.check "ngm.nsub: a rule about the arbitrary set alone is none"
  (null (Test.classical_rules \<^context> "\<Longrightarrow> ?H \<noteq> {}"));
val _ = Test.check "ngm.nsub: the dest rule is not declared"
  (null (Test.classical_rules \<^context> "ngm.mult ?S ?x ?y \<in> ?H\<rbrakk> \<Longrightarrow> ngr ?y"));
val _ = Test.check "ngm.nsub: nor either half of iff"
  (null (Test.simp_rules \<^context> "ngm.mult ?S ?x ?x \<in> ?H") andalso
    null (Test.classical_rules \<^context> "ngm.mult ?S ?x ?x \<in> ?H"));
val _ = Test.check "ngm: no note of what is not declared at nsub"
  (not (Test.passed_on \<^context> "ngm" "ngm.one ?S \<in> ?H") andalso
    not (Test.passed_on \<^context> "ngm" "ngm.mult ?S ?x ?y \<in> ?H") andalso
    not (Test.passed_on \<^context> "ngm" "ngm.mult ?S ?x ?x \<in> ?H"));
val _ = Test.check "ngm.ncap: the unit is an intro rule"
  (length (Test.classical_rules \<^context>
    "concept (ngm.ncap ?S ?K) \<Longrightarrow> ngm.one ?S \<in> ?K \<inter> ngm.carrier ?S") = 1);
val _ = Test.check "ngm.ncap: so is closure"
  (length (Test.classical_rules \<^context>
    "\<Longrightarrow> ngm.mult ?S ?x ?y \<in> ?K \<inter> ngm.carrier ?S") = 1);
val _ = Test.check "ngm.ncap: the dest rule is declared"
  (length (Test.classical_rules \<^context>
    "ngm.mult ?S ?x ?y \<in> ?K \<inter> ngm.carrier ?S\<rbrakk> \<Longrightarrow> ngr ?y") = 1);
val _ = Test.check "ngm.ncap: the simp half of iff"
  (length (Test.simp_rules \<^context> "ngm.mult ?S ?x ?x \<in> ?K \<inter> ngm.carrier ?S") = 1);
val _ = Test.check "ngm: a note of the unit at ncap"
  (Test.passed_on \<^context> "ngm" "ngm.one ?S \<in> ?K \<inter> ngm.carrier ?S");
val _ = Test.check "nzi at ncap: neither declared nor named, as a match shows no structure"
  (null (Test.classical_rules \<^context> "0 \<in> ?K \<inter> {0..9}") andalso
    null (Test.simp_rules \<^context> "?x + ?x \<in> ?K \<inter> {0..9}") andalso
    Test.unnamed \<^context> "nzi.ncap.ng_one" andalso Test.unnamed \<^context> "nzi.ncap.ng_closed");
val _ = Test.check "nzi at nsub: no rule, as ngm has no note of it"
  (null (Test.classical_rules \<^context> "concept (ngm.nsub nzi ?H) \<Longrightarrow> 0 \<in> ?H") andalso
    null (Test.classical_rules \<^context> "\<Longrightarrow> ?x + ?y \<in> ?H") andalso
    null (Test.classical_rules \<^context> "?x + ?y \<in> ?H\<rbrakk>") andalso
    null (Test.simp_rules \<^context> "?x + ?x \<in> ?H"));
val _ = Test.check "nzi at nsub: but one that is marked concept_export"
  (length (Test.classical_rules \<^context> "concept (ngm.nsub nzi ?H) \<Longrightarrow> 0 + ?x \<in> ?H") = 1);
val _ = Test.check "nzi: the rules at the instance itself are declared"
  (length (Test.classical_rules \<^context> "?x + ?y \<in> {0..9}") >= 1 andalso
    length (Test.simp_rules \<^context> "0 + ?x \<equiv> ngu ?x") = 1);
val ng_tool_rules = Named_Theorems.get \<^context> \<^named_theorems>\<open>ng_tool\<close>;
val _ = Test.out ("  ng_tool: " ^ commas (map (Test.shown \<^context>) ng_tool_rules));
val _ = Test.check "a handler as of another package: the same is asked"
  (let fun is_there part = exists (String.isSubstring part o Test.shown \<^context>) ng_tool_rules
   in
    is_there "0 \<in> {0..9}" andalso not (is_there "ngm.one ?S \<in> ?H") andalso
      not (is_there "0 \<in> ?H")
   end);
\<close>

text \<open>a copy at an instance in a concept that only leaves the ambient structure open is a note of
  the concept all the same: at a global instance the premise has no variable left\<close>

consts ngv :: "'a set \<Rightarrow> bool"

concept_instance (in ngm) nall: ngm
  where carrier = UNIV (transparent)  mult = "ngm.mult \<S>" (transparent)  one = "ngm.one \<S>" (transparent)
  if h: "ngv (ngm.carrier \<S>)"
  sorry

lemma (in ngm) ng_all [intro, simp]: "ngv (ngm.carrier \<S>)"
  sorry

ML \<open>
val _ = Test.check "ngm.nall: not declared"
  (null (Test.classical_rules \<^context> "concept (ngm.nall ?S) \<Longrightarrow> ngv UNIV") andalso
    null (Test.simp_rules \<^context> "concept (ngm.nall ?S) \<Longrightarrow> ngv UNIV"));
val _ = Test.check "nzi at nall: declared"
  (length (Test.classical_rules \<^context> "concept (ngm.nall nzi) \<Longrightarrow> ngv UNIV") = 1 andalso
    length (Test.simp_rules \<^context> "concept (ngm.nall nzi) \<Longrightarrow> ngv UNIV") = 1);
\<close>

text \<open>the same at a view\<close>

consts ngx :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a ngw = carrier :: "'a set" + v: "'a ngm" where carrier = UNIV

lemma (in ngm) ng_view [intro]: "ngx (ngm.carrier \<S>) x"
  sorry

ML \<open>
val _ = Test.check "ngw.v: not declared"
  (null (Test.classical_rules \<^context> "\<Longrightarrow> ngx UNIV ?x" |> filter (String.isSubstring "ngw ")));
\<close>

concept_instance nwi: ngw
  where carrier = "{0::nat..3}" (transparent)  v.mult = "(+)" (transparent)  v.one = "0" (transparent)
  sorry

ML \<open>
val _ = Test.check "nwi: declared and named"
  (member (op =) (Test.classical_rules \<^context> "ngx UNIV") "ngx UNIV ?x" andalso
    Test.fact \<^context> "nwi.v.ng_view" "ngx UNIV ?x" andalso
    Test.unnamed \<^context> "ngw.v.ng_view");
val _ = Test.check "nwi.ng_unit: through the view as at nzi, named and no intro rule"
  (Test.fact \<^context> "nwi.v.ng_unit" "ngs ?x" andalso
    not (member (op =) (Test.classical_rules \<^context> "ngs ?x") "ngs ?x"));
\<close>

text \<open>where the site declares none, use_concept at a structure does\<close>

lemma
  fixes H :: "int set"
  assumes h [extract_concepts]: "ngm (ngm.nsub nzi H)"
  shows True
proof -
  use_concept K: "ngm (ngm.nsub nzi H)" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept: the unit at a subset of the integers is an intro rule"
      (length (Test.classical_rules \<^context> "0 \<in> H") = 1);
    val _ = Test.check
      "use_concept with a name: the fact has its name, a lemma without a declaration none"
      (Test.fact \<^context> "K.ng_one" "0 \<in> H" andalso Test.unnamed \<^context> "K.ng_plain");
  \<close>
  show ?thesis ..
qed

text \<open>a second call by the same name, at another structure: its copies have the names\<close>

lemma
  fixes H J :: "int set"
  assumes h [extract_concepts]: "ngm (ngm.nsub nzi H)"
    and j [extract_concepts]: "ngm (ngm.nsub nzi J)"
  shows True
proof -
  use_concept K: "ngm (ngm.nsub nzi H)" by concept_fact
  use_concept K: "ngm (ngm.nsub nzi J)" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept: a second call by the same name binds its own copies"
      (Test.fact \<^context> "K" "nzi J" andalso Test.fact \<^context> "K.ng_one" "0 \<in> J");
    val _ = Test.check "use_concept with a name: the copies have the mark of an import"
      (Concept_Import.is_imported (Proof_Context.get_thm \<^context> "K.ng_one"));
  \<close>
  show ?thesis ..
qed

text \<open>names\<close>

ML \<open>
val _ = Test.check "ngm.nsub: the facts whose rules are too general are named"
  (Test.fact \<^context> "ngm.nsub.ng_one" "ngm.one ?S \<in> ?H" andalso
    Test.fact \<^context> "ngm.nsub.ng_closed" "ngm.mult ?S ?x ?y \<in> ?H");
val _ = Test.check "ngm.nsub.ng_ne: no name, as no tool is shown its structure"
  (Test.unnamed \<^context> "ngm.nsub.ng_ne");
val _ = Test.check "nzi.nsub: no names either"
  (Test.unnamed \<^context> "nzi.nsub.ng_one" andalso Test.unnamed \<^context> "nzi.nsub.ng_closed");
val _ = Test.check "nzi.ng_unit: named, and no intro rule, as its conclusion is that of the rule"
  (Test.fact \<^context> "nzi.ng_unit" "?x \<in> {0..9} \<Longrightarrow> ngs ?x" andalso
    null (Test.classical_rules \<^context> "?x \<in> {0..9} \<Longrightarrow> ngs ?x"));
val _ = Test.check "nzi.ngm.ng_unit: with the segment of the concept"
  (Test.fact \<^context> "nzi.ngm.ng_unit" "ngs ?x");
val _ = Test.check "nzi.ng_plain: no copy is made for a name" (Test.unnamed \<^context> "nzi.ng_plain");
val _ = Test.check "nzi.ng_ax: the assumption of the header, not the rule of the package for it"
  (Test.fact \<^context> "nzi.ng_ax" "ngp {0..9} 0" andalso
    Test.fact \<^context> "nzi.ngm.ng_ax" "ngp {0..9} 0" andalso
    not (Test.fact \<^context> "nzi.ng_ax" "True"));
val _ = Test.check "nzi.ng_bx: an assumption without a declaration has no name"
  (Test.unnamed \<^context> "nzi.ng_bx");
val _ = Test.check "nzi.ng_two: both theorems in order, though the first is not changed"
  (case try (Proof_Context.get_thms \<^context>) "nzi.ng_two" of
    SOME ths =>
      map (Test.shown \<^context>) ths = ["ngu (ngu ?x) = ngu ?x", "0 + ?x = ngu ?x"]
  | NONE => false);
\<close>

declare (in ngm) ng_two [concept_export]

concept_instance nzj: ngm
  where carrier = "{0::int..8}" (transparent)  mult = "(-)" (transparent)  one = "0" (transparent)
  sorry

ML \<open>
val _ = Test.check "marked later: the name stays as it is, and a later instance has the same"
  (map (length o Proof_Context.get_thms \<^context>) ["nzi.ng_two", "nzj.ng_two"] = [2, 2] andalso
    map (Test.shown \<^context>) (Proof_Context.get_thms \<^context> "nzj.ng_two") =
      ["ngu (ngu ?x) = ngu ?x", "0 - ?x = ngu ?x"]);
\<close>

text \<open>declared later: the name that the theorem has names its copies, but not those of a rule made
  of it by of_concept, which states something else\<close>

declare (in ngm) ng_plain [simp]

lemma (in ngm) ng_at [simp]: "ngv (ngm.carrier \<S> - {ngm.one \<S>})"
  sorry

declare (in ngm)
  ng_at[of_concept "ngv (ngm.carrier \<S>) \<Longrightarrow> ngm (ngm.nall \<S>)", simp]

text \<open>one theorem of a fact declared alone gives the fact no name, so that a later mark finds it
  free\<close>

lemma (in ngm) ng_sep:
  "ngr (ngm.mult \<S> x x)" "ngr (ngm.mult \<S> (ngm.mult \<S> x x) x)"
  sorry

declare (in ngm) ng_sep(2) [simp]

ML \<open>
val _ = Test.check "nzi.ng_sep: no name, as one theorem of two is declared"
  (Test.unnamed \<^context> "nzi.ng_sep");
\<close>

declare (in ngm) ng_sep [concept_export]

concept_instance nzk: ngm
  where carrier = "{0::int..7}" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)
  sorry

ML \<open>
val _ = Test.check "nzi.ng_plain, declared later, is named at the open site and at a later one"
  (Test.fact \<^context> "nzi.ng_plain" "0 + 0 = 0" andalso
    Test.fact \<^context> "nzk.ng_plain" "1 * 1 = 1");
val _ = Test.check "nzk.ng_at is the copy of ng_at, not that of the rule made of it"
  (Test.fact \<^context> "nzk.ng_at" "ngv ({0..7} - {1})");
val _ = Test.check
  "ng_sep marked later: both theorems in order, at the open site and at a later one"
  (map (Test.shown \<^context>) (Proof_Context.get_thms \<^context> "nzi.ng_sep") =
      ["ngr (?x + ?x)", "ngr (?x + ?x + ?x)"] andalso
    map (Test.shown \<^context>) (Proof_Context.get_thms \<^context> "nzk.ng_sep") =
      ["ngr (?x * ?x)", "ngr (?x * ?x * ?x)"]);
\<close>

text \<open>a declaration on the copy of a view: its name stays below the view\<close>

concept 'a ngd = "'a ngm" + plus :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + zero :: 'a
  + add: "'a ngm" where carrier = carrier  mult = plus  one = zero

declare (in ngd) add.ng_one [simp]

concept_instance nzd: ngd
  where carrier = "{0::int..6}" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)  plus = "(+)" (transparent)  zero = "0" (transparent)
  sorry

ML \<open>
val _ = Test.check "nzd.ng_one is the copy of ngm's, that of the view is nzd.add.ng_one"
  (Test.fact \<^context> "nzd.ng_one" "1 \<in> {0..6}" andalso
    Test.fact \<^context> "nzd.add.ng_one" "0 \<in> {0..6}");
val _ = Test.check "the copies of a view, and those at an instance through it, have the mark"
  (forall (Concept_Import.is_imported o Proof_Context.get_thm \<^context>)
    ["ngd.add.ng_one", "nzd.add.ng_one"]);
\<close>

text \<open>a condition: with a parameter the premise has a variable, and a match shows no structure;
  without a parameter it asks the same at every match, and its rules are declared and named\<close>

concept_instance npc: ngm
  where carrier = "{0::nat..n}" (transparent)  mult = "max" (transparent)  one = "0" (transparent)
  if c: "n < 100"
  for n :: nat
  sorry

concept_instance ncn: ngm
  where carrier = "{0::nat..6}" (transparent)  mult = "min" (transparent)  one = "0" (transparent)
  if c: "(2::nat) < 3"
  sorry

ML \<open>
val _ = Test.check "npc: neither declared nor named"
  (null (Test.classical_rules \<^context> "concept (npc ?n) \<Longrightarrow> 0 \<in> {0..?n}") andalso
    Test.unnamed \<^context> "npc.ng_one");
val _ = Test.check "ncn: declared and named"
  (length (Test.classical_rules \<^context> "concept ncn \<Longrightarrow> 0 \<in> {0..6}") = 1 andalso
    Test.fact \<^context> "ncn.ng_one" "concept ncn \<Longrightarrow> 0 \<in> {0..6}");
\<close>

lemma True
proof -
  use_concept "ngm (npc 5)" by concept_fact
  ML_val \<open>
    val _ = Test.check "npc: use_concept at a number declares them"
      (length (Test.classical_rules \<^context> "0 \<in> {0..5}") = 1);
  \<close>
  show ?thesis ..
qed

text \<open>a variable of the premise that only the relation of the rule has is bound by a match\<close>

concept 'a nqm = qc :: "'a set" + qm :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + qr :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes qr_refl [cong "nqm.qr \<S>"]: "qr x x"
    and qr_trans [trans]: "qr x y \<Longrightarrow> qr y z \<Longrightarrow> qr x z"

definition nrel :: "'a nqm \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  where "nrel G N x y \<longleftrightarrow> x = y"

lemma nrel_refl: "nrel G N x x" and nrel_trans [trans]: "nrel G N x y \<Longrightarrow> nrel G N y z \<Longrightarrow> nrel G N x z"
  by (simp_all add: nrel_def)

declare nrel_refl [cong "nrel G N"]

lemma (in nqm) qm_cong [cong "nqm.qr \<S>"]:
  "nqm.qr \<S> x x' \<Longrightarrow> nqm.qr \<S> y y' \<Longrightarrow> nqm.qr \<S> (nqm.qm \<S> x y) (nqm.qm \<S> x' y')"
  sorry

lemma (in nqm) qm_idem [simp]: "nqm.qr \<S> (nqm.qm \<S> x x) x"
  sorry

concept_instance (in nqm) quot: nqm
  where qc = "nqm.qc \<S>" (transparent)  qm = "nqm.qm \<S>" (transparent)  qr = "nrel \<S> N" (transparent)
  if h: "N \<subseteq> nqm.qc \<S>"
  for N :: "'a set"
  sorry

ML \<open>
val _ = Test.check "nqm.quot: the cong rule of the relation with the parameter"
  (exists (String.isSubstring "nrel ?S ?N (nqm.qm ?S ?x ?y) (nqm.qm ?S ?x' ?y')")
    (extended_congs \<^context>));
val _ = Test.check "nqm.quot: the simp rule of that relation"
  (length (Test.simp_rules \<^context> "nrel ?S ?N (nqm.qm ?S ?x ?x) ?x") = 1);
\<close>

text \<open>two concept premises: the copy of a rule that says the same at an instance is not changed,
  though one premise is gone\<close>

consts nga :: "'a \<Rightarrow> 'b \<Rightarrow> bool"

lemma (in ngm) ng_both [simp]: "ngm H \<Longrightarrow> nga (ngu x) (ngm.one H)"
  sorry

lemma (in ngm) ng_both' [simp]: "ngm H \<Longrightarrow> nga (ngm.one \<S>) (ngm.one H)"
  sorry

ML \<open>
val _ = Test.check "nzi.ng_both: not changed, so no name" (Test.unnamed \<^context> "nzi.ng_both");
val _ = Test.check "nzi.ng_both': changed" (Test.fact \<^context> "nzi.ng_both'" "nga 0 (ngm.one ?H)");
\<close>

context nzi begin
ML \<open>
val _ = same_by_short_name \<^context> "nzi, a rule about two structures"
  (@{thm Import_Test.ngm.ng_both'[of_concept _]}, @{thm ng_both'[of_concept _]});
\<close>
end

text \<open>the mark that a search reads: on what an import names or declares, and not on what
  of_concept and xOF give, also where that states the copy that a site has\<close>

ML \<open>
val _ = Test.check "a named copy has the mark"
  (Concept_Import.is_imported @{thm nzi.ng_unit} andalso
    forall Concept_Import.is_imported @{thms nzi.ng_two});
val _ = Test.check "a declared copy has it in the claset and in a collection"
  (let
    val text = "0 \<in> {0..9}";
    val rules =
      Test.classical_thms \<^context> text @
        filter (String.isSubstring text o Test.shown \<^context>) ng_tool_rules;
  in length rules >= 2 andalso forall Concept_Import.is_imported rules end);
val _ = Test.check "the rule itself has none" (not (Concept_Import.is_imported @{thm ngm.ng_unit}));
val _ = Test.check "nor has the copy of the site as of_concept and xOF give it"
  (Thm.eq_thm_prop (@{thm nzi.ng_unit}, @{thm ngm.ng_unit[of_concept "ngm nzi"]}) andalso
    not (exists Concept_Import.is_imported
      [@{thm ngm.ng_unit[of_concept "ngm nzi"]}, @{thm ngm.ng_unit[xOF nzi.of_concept]}]));
\<close>

text \<open>the name of the copy that a fact means\<close>

ML \<open>
val name_of = Concept_Import.name_of_copy \<^theory>;
val _ = Test.check "name_of_copy: a copy that only has a name"
  (name_of @{thm ngm.ng_unit} \<^prop>\<open>ngm nzi\<close> = SOME ("Import_Test.nzi.ngm.ng_unit", 0));
val _ = Test.check "name_of_copy: one of a fact with two theorems"
  (name_of @{thm ngm.ng_sep(2)} \<^prop>\<open>ngm nzk\<close> = SOME ("Import_Test.nzk.ngm.ng_sep", 2));
val _ = Test.check "name_of_copy: a declared one, under a condition"
  (name_of @{thm ngm.ng_one} (Thm.prop_of @{thm ncn.of_concept}) =
    SOME ("Import_Test.ncn.ngm.ng_one", 0));
val _ = Test.check "name_of_copy: one that came through a view with a qualifier"
  (is_some (name_of @{thm order.le_refl} \<^prop>\<open>order (preorder.a natle)\<close>));
val _ = Test.check "name_of_copy: none under the premise of an instance in a concept"
  (is_none (name_of @{thm monoid.twice} \<^prop>\<open>monoid (monoid.sub zint (H :: int set))\<close>));
val _ = Test.check "name_of_copy: none for an unchanged copy"
  (is_none (name_of @{thm ngm.ng_both} \<^prop>\<open>ngm nzi\<close>));
val _ = Test.check "name_of_copy: none where no tool is shown the structure"
  (is_none (name_of @{thm ngm.ng_ne} (Thm.prop_of @{thm ngm.nsub.of_concept})));
\<close>
text \<open>a copy that says only what the rule of the concept that its note is made of says, at a
  structure where that concept holds, is not changed (5 of CONCEPT_DESIGN_E_IMPORT.md).  At rzr,
  whose parts rzm and rza do not unfold, the note of the view add of a rule that does not
  mention the shared carrier says at rza what the rule says there: no declaration and no name.
  The note of a rule that does mention it bridges the two writings of the carrier: declared and
  named, so that simp proves the goal\<close>

concept 'a rm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a rgp = "'a rm" + inv :: "'a \<Rightarrow> 'a"
concept 'a rr = "'a rm" + add: "'a rgp" where carrier = carrier

lemma (in rgp) rgp_r_zero [simp]:
  "x \<in> rm.carrier (rgp.rm \<S>) \<Longrightarrow> rm.mult (rgp.rm \<S>) x (rm.one (rgp.rm \<S>)) = x"
  sorry
lemma (in rgp) rgp_inv_one [simp]: "rgp.inv \<S> (rm.one (rgp.rm \<S>)) = rm.one (rgp.rm \<S>)"
  sorry

concept_instance rzm: rm where carrier = "UNIV :: int set"  mult = "(*)"  one = "1"
  by -
concept_instance rza: rgp where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"  inv = "uminus"
  by -
concept_instance rzr: rr where rm = rzm  add = rza
  sorry

ML \<open>
(*the facts below rzr whose names have this part*)
fun named_at_rzr thy part =
  let
    val prefix = Sign.full_name thy \<^binding>\<open>rzr\<close> ^ ".";
    val found =
      Facts.dest_static false [] (Global_Theory.facts_of thy) |> map #1
      |> filter (fn name => String.isPrefix prefix name andalso String.isSubstring part name);
  in Test.out ("  names at rzr with " ^ part ^ ": " ^ commas found); found end;
val _ = Test.check "rzr: a site, by its parts" (Test.is_open \<^context> "rzr");
val _ = Test.check "rzr: the bridge of rgp_r_zero is declared and named"
  (not (null (Test.simp_rules \<^context> "\<in> rm.carrier rzm \<Longrightarrow> rm.mult (rgp.rm rza)")) andalso
    not (null (named_at_rzr \<^theory> "rgp_r_zero")));
val _ = Test.check "rzr: simp proves the right unit of add on the carrier of the ring"
  (Test.by_simp \<^context>
    "x \<in> rm.carrier (rr.rm rzr) \<Longrightarrow> rm.mult (rgp.rm (rr.add rzr)) x (rm.one (rgp.rm (rr.add rzr))) = x");
val _ = Test.check "rzr: the copy of rgp_inv_one restates it at rza: not declared, not named"
  (null (Test.simp_rules \<^context> "rgp.inv rza") andalso null (named_at_rzr \<^theory> "rgp_inv_one"));
\<close>


text \<open>A further concept premise can be the only mention of the shared carrier. Both
  rules use a variable as the argument of inv, so rgp_inv_one does not apply.\<close>

concept 'a dd = valD :: "'a set"
consts wrapD :: "'a set \<Rightarrow> 'a dd"  fresh :: "'a \<Rightarrow> 'a"  unrelated :: "'a \<Rightarrow> 'a"

lemma (in rgp) shared [simp]:
  "dd (wrapD (rm.carrier (rgp.rm \<S>))) \<Longrightarrow> fresh (rgp.inv \<S> x) = rm.one (rgp.rm \<S>)"
  sorry
lemma (in rgp) unshared [simp]:
  "dd (wrapD {rm.one (rgp.rm \<S>)}) \<Longrightarrow> unrelated (rgp.inv \<S> x) = rm.one (rgp.rm \<S>)"
  sorry

ML \<open>
local
  val ctxt = \<^context>;
  val bridge = "dd (wrapD (rm.carrier rzm)) \<Longrightarrow> fresh (rgp.inv rza ?x) = rm.one (rgp.rm rza)";
in
val _ = Test.check "rzr: the extra concept premise on the shared carrier needs a declared, named copy"
  (Test.simp_copy ctxt "rzr" bridge andalso not (null (named_at_rzr \<^theory> ".shared")));
val _ = Test.check "rzr: simp uses the extra concept premise on the other carrier"
  (Test.by_simp ctxt "dd (wrapD (rm.carrier rzm)) \<Longrightarrow> fresh (rgp.inv rza x) = rm.one (rgp.rm rza)");
val _ = Test.check "rzr: the extra concept premise on one is unchanged: no declaration or name"
  (null (Test.simp_rules ctxt "unrelated (rgp.inv rza") andalso null (named_at_rzr \<^theory> ".unshared"));
val _ = Test.check "rzr: the original suffices on the unshared unit"
  (Test.by_simp ctxt "dd (wrapD {rm.one (rgp.rm rza)}) \<Longrightarrow> unrelated (rgp.inv rza x) = rm.one (rgp.rm rza)");
end
\<close>

text \<open>Distributivity on the two parts still applies once simp has rewritten them.\<close>

lemma (in rr) dist [simp]:
  "rm.mult (rr.rm \<S>) x (rm.mult (rgp.rm (rr.add \<S>)) y z) =
   rm.mult (rgp.rm (rr.add \<S>)) (rm.mult (rr.rm \<S>) x y) (rm.mult (rr.rm \<S>) x z)"
  sorry

lemma "rm.mult rzm x (rm.mult (rgp.rm rza) y z) =
       rm.mult (rgp.rm rza) (rm.mult rzm x y) (rm.mult rzm x z)"
  by simp

text \<open>A copy that says what the rule says, but on a structure term other than the one filled in,
  where the concept of the rule does not hold, is changed: the rule does not apply there, so the
  fact gets its name (3.2 of CONCEPT_DESIGN_E_IMPORT.md).  So at an instance in a concept whose
  fields are all those of the host, at a view of the same kind and at a global instance on the
  fields of another that do not unfold.  Not where the concept holds on that term, nor where a
  copy is the rule on its own structure term written otherwise\<close>

concept 'a um = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
consts uP :: "'a \<Rightarrow> bool"  uQ :: "'a \<Rightarrow> bool"
concept 'a ucm = "'a um"
  + assumes ucm_comm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"

lemma (in ucm) uc_cancel [simp]:
  "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> z \<in> carrier \<Longrightarrow> mult y x = mult z x \<longleftrightarrow> y = z"
  sorry
lemma (in ucm) uc_sq [intro]: "x \<in> carrier \<Longrightarrow> uP (mult x x)"
  sorry
text \<open>its conclusion does not mention the structure\<close>
lemma (in ucm) uc_q [intro]: "x \<in> carrier \<Longrightarrow> uQ x"
  sorry

concept_instance (in um) ucen: ucm
  where carrier = carrier (transparent)  mult = mult (transparent)  one = one (transparent)
  sorry

concept 'a uvh = "'a um" + uv: "'a ucm" where carrier = carrier  mult = mult  one = one

typedecl utk
consts ukc :: "utk set"  ukm :: "utk \<Rightarrow> utk \<Rightarrow> utk"  uk1 :: utk
concept_instance ug1: um where carrier = ukc  mult = ukm  one = uk1
  sorry
concept_instance ug2: ucm
  where carrier = "um.carrier ug1" (transparent)  mult = "um.mult ug1" (transparent)
    one = "um.one ug1" (transparent)
  sorry

text \<open>the host is a child of the concept, which holds there\<close>

concept 'a ucm2 = "'a ucm" + assumes ucm2_ne: "carrier \<noteq> {}"
concept_instance (in ucm2) ucen2: ucm
  where carrier = carrier (transparent)  mult = mult (transparent)  one = one (transparent)
  sorry

text \<open>a part that simp rewrites to the instance that it is taken from\<close>

concept 'a upm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a upg = "'a upm" + uinv :: "'a \<Rightarrow> 'a"
lemma (in upm) upr_one [simp]: "x \<in> carrier \<Longrightarrow> mult x one = x"
  sorry
lemma (in upg) upr_inv [simp]: "uinv (uinv x) = x"
  sorry
concept_instance uzm: upm where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"
  sorry
concept_instance uzg: upg where upm = uzm  uinv = "uminus" (transparent)
  sorry

ML \<open>
local
  val ctxt = \<^context>;
in
val _ = Test.check "um.ucen: the copies of the simp rule and of the intro rule are declared"
  (Test.simp_copy ctxt "um.ucen"
      "\<lbrakk>concept (um.ucen ?S); ?x \<in> um.carrier ?S; ?y \<in> um.carrier ?S; ?z \<in> um.carrier ?S\<rbrakk> \<Longrightarrow> (um.mult ?S ?y ?x = um.mult ?S ?z ?x) = (?y = ?z)" andalso
    length (Test.classical_rules ctxt
      "\<lbrakk>concept (um.ucen ?S); ?x \<in> um.carrier ?S\<rbrakk> \<Longrightarrow> uP (um.mult ?S ?x ?x)") = 1);
val _ = Test.check "um.ucen: their facts are named, though they say what the rules say on ?S"
  (Test.fact ctxt "um.ucen.uc_cancel" "(um.mult ?S ?y ?x = um.mult ?S ?z ?x) = (?y = ?z)" andalso
    Test.fact ctxt "um.ucen.uc_sq" "uP (um.mult ?S ?x ?x)");
val _ = Test.check "um.ucen.uc_q: no name, as no tool is shown its structure"
  (Test.unnamed ctxt "um.ucen.uc_q");
val _ = Test.check "name_of_copy: the copy at um.ucen, which says what the rule says on ?S"
  (Concept_Import.name_of_copy \<^theory> @{thm ucm.uc_cancel} (Thm.prop_of @{thm um.ucen.of_concept}) =
    SOME ("Import_Test.um.ucen.ucm.uc_cancel", 0));
val _ = Test.check "uvh.uv: named the same; uc_q not"
  (Test.fact ctxt "uvh.uv.uc_cancel" "(um.mult ?\<S> ?y ?x = um.mult ?\<S> ?z ?x) = (?y = ?z)" andalso
    Test.fact ctxt "uvh.uv.uc_sq" "uP (um.mult ?\<S> ?x ?x)" andalso Test.unnamed ctxt "uvh.uv.uc_q");
val _ = Test.check "ug2: declared and named on the fields of ug1"
  (Test.simp_copy ctxt "ug2"
      "\<lbrakk>?x \<in> um.carrier ug1; ?y \<in> um.carrier ug1; ?z \<in> um.carrier ug1\<rbrakk> \<Longrightarrow> (um.mult ug1 ?y ?x = um.mult ug1 ?z ?x) = (?y = ?z)" andalso
    Test.fact ctxt "ug2.uc_cancel" "um.mult ug1 ?y ?x" andalso
    Test.fact ctxt "ug2.uc_sq" "uP (um.mult ug1 ?x ?x)");
val _ = Test.check "ug2.uc_q: named, its statement being changed, and not held by the site"
  (Test.fact ctxt "ug2.uc_q" "?x \<in> um.carrier ug1 \<Longrightarrow> uQ ?x" andalso
    not (Test.has ctxt "ug2" "uQ"));
val _ = Test.check "ucm2.ucen2: the rules apply on the host: no copy, no name"
  (null (Test.copies ctxt "ucm2.ucen2") andalso Test.unnamed ctxt "ucm2.ucen2.uc_cancel" andalso
    Test.unnamed ctxt "ucm2.ucen2.uc_sq");
val _ = Test.check "uzg: upr_one is the rule on uzm written otherwise: no name; upr_inv has one"
  (Test.unnamed ctxt "uzg.upr_one" andalso Test.fact ctxt "uzg.upr_inv" "- (- ?x) = ?x");
end
\<close>

context um.ucen begin
ML \<open>
val _ = Test.check "um.ucen: by the short name, uc_cancel is the copy"
  (Thm.eq_thm_prop (Proof_Context.get_thm \<^context> "uc_cancel", @{thm um.ucen.uc_cancel}));
\<close>
end

text \<open>the membership rule of a substructure, at a view: the variable of its concept premise is
  given by a premise of the rule's own before it, which simp solves first, from a fact; so the
  copy is declared.  The same rule with the concept premise first is not\<close>

concept 'a sg5 = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

concept_instance (in sg5) ssub: sg5
  where carrier = H (transparent)  mult = "sg5.mult \<S>" (transparent)
  if subset: "H \<subseteq> sg5.carrier \<S>"
  for H :: "'a set"
  sorry

consts stag :: "'a \<Rightarrow> 'a set \<Rightarrow> bool"

lemma (in sg5) smem [simp]: "x \<in> H \<Longrightarrow> concept (sg5.ssub \<S> H) \<Longrightarrow> x \<in> sg5.carrier \<S>"
  sorry
lemma (in sg5) stagged [simp]:
  "concept (sg5.ssub \<S> H) \<Longrightarrow> x \<in> H \<Longrightarrow> stag x (sg5.carrier \<S>)"
  sorry

concept 'a sr5 = carrier :: "'a set" + radd :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + rmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  + add: "'a sg5" where carrier = carrier  mult = radd

ML \<open>
val _ = Test.check "sr5.add: the membership rule is declared, and simp proves its goal"
  (length (Test.simp_rules \<^context> "concept (sg5.ssub (sr5.add ?\<S>) ?H)" |>
      filter (String.isSubstring "?x \<in> sr5.carrier ?\<S> \<equiv> True")) = 1 andalso
    Test.by_simp \<^context>
      "sr5 (R :: 'a sr5) \<Longrightarrow> x \<in> A \<Longrightarrow> concept (sg5.ssub (sr5.add R) A) \<Longrightarrow> x \<in> sr5.carrier R");
val _ = Test.check "sr5.add: with the concept premise first, not declared"
  (null (Test.simp_rules \<^context> "stag ?x (sr5.carrier"));
\<close>


section \<open>concept_import_simp in a block\<close>

text \<open>in an open block a rule of concept_import_simp goes into the selector Simpset of the
  block's level as well (6.6 of CONCEPT_DESIGN_E_IMPORT.md): a concept_intro rule written there
  in the shape of the rule's left side, and a goal in the same shape, meet\<close>

consts wrapd :: "'a set \<Rightarrow> 'a b0"

context
begin

lemma ten [concept_import_simp]: "{0::nat..10} = {..10}"
  by auto

lemma to_b0d [concept_intro]: "b0 (wrapd {0::nat..10})"
  sorry

ML \<open>
val _ = Test.check "block: a goal in the shape of the left side of the rule is found"
  (Test.provable \<^context> "b0 (wrapd {0::nat..10})");
\<close>

end

section \<open>Copies that are too general\<close>

text \<open>Two tests withhold a declaration (5 of CONCEPT_DESIGN_E_IMPORT.md): the direction check,
  where the copy is more general than a rule that the tool has; the pattern test, by what a match
  of the copy binds.  What they withhold goes to the host where, asked with the host's structure
  variable left out, they withhold it no longer (3.4, 3.5 there).

  A test law that is to be judged by the direction check alone puts the parameter at a place that
  no pattern names, as in bQ carrier one\<close>

consts bP :: "'a \<Rightarrow> bool"
consts bM :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
consts bQ :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

ML \<open>
fun is_simp ctxt part = not (null (Test.simp_rules ctxt part));
fun is_intro ctxt part = not (null (Test.classical_rules ctxt part));
(*one text for both, which must not reach over the = of the law: a simp rule has \<equiv> there*)
fun withheld declared ctxt name text =
  Test.fact ctxt name text andalso not (declared ctxt text);
\<close>


subsection \<open>The direction check\<close>

text \<open>a rule of an ancestor, at a nested concept instance with a bare carrier: the copy writes the
  structure of the ancestor's type with a constant, which no match takes to a variable, so the
  rule is compared on the structure that the copy writes\<close>

concept 'a bs = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a bm = "'a bs" + one :: 'a
concept 'a bg = "'a bm" + inv :: "'a \<Rightarrow> 'a"

lemma (in bs) bs_closed [simp]:
  "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier" sorry
lemma (in bs) bs_Q [intro]: "bQ carrier (mult x y)" sorry

concept_instance (in bg) sub: bg
  where carrier = H (transparent) mult = mult (transparent) one = one (transparent)
    inv = inv (transparent)
  if sub: "H \<subseteq> carrier"
  for H :: "'a set"
  sorry

text \<open>a concept with a view of a monoid, and an instance of it with a bare set in a child concept
  of the monoid: the copy is compared with the rule of the ancestor itself, as the note names the
  structure by the view\<close>

concept 'a bh = src: "'a bm" + f :: "'a \<Rightarrow> 'a"

concept_instance (in bg) inc: bh
  where src = "bg.bm (sub H)" f = "\<lambda>x. x"
  if sub: "bg (sub H)"
  for H :: "'a set"
  sorry

ML \<open>
val _ = Test.check "bg.sub: closure, a rule of an ancestor, is not declared, and has its name"
  (withheld is_simp \<^context> "bg.sub.bs_closed" "concept (bg.sub ?S ?H)");
val _ = Test.check "bg.sub: nor is a rule whose place no pattern names"
  (not (is_intro \<^context> "bQ ?H (bs.mult (bm.bs (bg.bm ?S)) ?x ?y)") andalso
    Test.fact \<^context> "bg.sub.bs_Q" "bQ ?H" andalso
    not (Test.passed_on \<^context> "bg" "bQ ?H"));
val _ = Test.check "bg.inc: the rules that came through a view are not declared, and are named"
  (not (is_simp \<^context> "concept (bg.inc ?S ?H)") andalso
    not (is_intro \<^context> "concept (bg.inc ?S ?H)") andalso
    Test.fact \<^context> "bg.inc.src.bs_closed" "\<in> ?H" andalso
    Test.fact \<^context> "bg.inc.src.bs_Q" "bQ ?H");
\<close>

text \<open>rules under a registered relation, at instances with a bare carrier: declared where the
  instance gives the relation as a constant of its own, withheld where the relation stays\<close>

consts nfold :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a"

lemma (in nqm) nfold_cong [cong "nqm.qr \<S>"]:
  "nqm.qr \<S> x x' \<Longrightarrow> nqm.qr \<S> (nfold (nqm.qc \<S>) x) (nfold (nqm.qc \<S>) x')"
  sorry
lemma (in nqm) nfold_idem [simp]: "nqm.qr \<S> (nfold (nqm.qc \<S>) x) x"
  sorry

concept_instance (in nqm) part: nqm
  where qc = P (transparent)  qm = "nqm.qm \<S>" (transparent)  qr = "nqm.qr \<S>" (transparent)
  if h: "P \<subseteq> nqm.qc \<S>"
  for P :: "'a set"
  sorry

concept_instance (in nqm) pquot: nqm
  where qc = P (transparent)  qm = "nqm.qm \<S>" (transparent)  qr = "nrel \<S> N" (transparent)
  if h: "N \<subseteq> P"
  for P N :: "'a set"
  sorry

ML \<open>
val nqm_congs = extended_congs \<^context>;
fun is_nqm_cong part = exists (String.isSubstring part) nqm_congs;
val _ = Test.check "nqm.part: the relation stays, neither rule is declared, both are named"
  (not (is_nqm_cong "nqm.qr ?S (nfold ?P ?x)") andalso
    Test.fact \<^context> "nqm.part.nfold_cong" "nqm.qr ?S (nfold ?P ?x) (nfold ?P ?x')" andalso
    withheld is_simp \<^context> "nqm.part.nfold_idem" "nqm.qr ?S (nfold ?P ?x) ?x");
val _ = Test.check "nqm.pquot: another relation, both rules are declared"
  (is_nqm_cong "nrel ?S ?N (nfold ?P ?x) (nfold ?P ?x')" andalso
    is_simp \<^context> "nrel ?S ?N (nfold ?P ?x) ?x");
\<close>

text \<open>a copy that names its substructure and its parameter: the rule on that structure ends in the
  carrier of the substructure, so it is no instance of the copy\<close>

consts ngrep :: "'a ngm \<Rightarrow> 'a \<Rightarrow> 'a"

lemma (in ngm) ng_rep [intro]: "ngrep \<S> x \<in> ngm.carrier \<S>"
  sorry

ML \<open>
val _ = Test.check "ngm.nsub: a copy that names the instance and its set is declared"
  (length (Test.classical_rules \<^context> "ngrep (ngm.nsub ?S ?H) ?x \<in> ?H") = 1);
\<close>

text \<open>a field given as the identity goes out of the copy, which is then more general than the rule
  on the place's own structure; a match puts no term for a variable of a concept premise: declared\<close>

concept 'a bid = carrier :: "'a set" + f :: "'a \<Rightarrow> 'a" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

lemma (in bid) bid_f [intro]: "x \<in> carrier \<Longrightarrow> bP (f x)" sorry
lemma (in bid) bid_op [intro]: "bP (op (f x) (f y))" sorry

concept_instance bidn: bid
  where carrier = "{2::nat..}" (transparent) f = "\<lambda>x. x" (transparent) op = "(+)" (transparent)
  sorry
concept_instance bidp: bid
  where carrier = "{2::nat..}" (transparent) f = "\<lambda>x. x" (transparent) op = "\<lambda>x y. x + y + n"
  if c: "n < 100"
  for n :: nat
  sorry

ML \<open>
val _ = Test.check "bidn: a global instance with an identity: declared"
  (is_intro \<^context> "?x \<in> {2..} \<Longrightarrow> bP ?x");
val _ = Test.check "bidp: with a parameter and a condition, the operation not unfolded: declared"
  (is_intro \<^context> "concept (bidp ?n) \<Longrightarrow> bP (bid.op (bidp ?n) ?x ?y)");
\<close>

text \<open>a host without a field of its own, with a view of a richer concept: the note goes to the
  host, and its copy at an instance of the host is declared.  The copy of the law at a substructure
  of the richer concept is compared with the rule made there, by which alone it is withheld; at
  the global instance it is compared with that rule again, and declared\<close>

concept 'a dm = carrier :: "'a set" + one :: 'a
concept 'a dg = "'a dm" + inv :: "'a \<Rightarrow> 'a"
consts dfz :: "'a set \<Rightarrow> 'a"
lemma (in dg) dz [simp]: "dfz carrier = one" sorry
concept_instance (in dg) dcut: dg
  where carrier = "K \<inter> carrier" (transparent) one = one (transparent) inv = inv (transparent)
  if h: "one \<in> K"
  for K :: "'a set"
  sorry
concept 'a dh = "'a dm" + v: "'a dg" where carrier = carrier one = one inv = "\<lambda>x. x"
concept_instance dhi: dh where carrier = "UNIV :: int set" one = "0" (transparent)
  sorry

ML \<open>
val _ = Test.check "dh.v: not declared, named, a note of dh"
  (not (is_simp \<^context> "dfz (dm.carrier ?\<S>)") andalso
    Test.fact \<^context> "dh.v.dz" "dh ?\<S> \<Longrightarrow> dfz (dm.carrier ?\<S>) = dm.one ?\<S>" andalso
    Test.passed_on \<^context> "dh" "dfz (dm.carrier ?\<S>) = dm.one ?\<S>");
val _ = Test.check "dh.v: a rule declared at dg.dcut: the same"
  (is_simp \<^context> "dfz (?K \<inter> dm.carrier (dg.dm ?S)) \<equiv> dm.one (dg.dm ?S)" andalso
    withheld is_simp \<^context> "dh.v.dcut.dz" "dfz (?K \<inter> dm.carrier ?\<S>)" andalso
    Test.passed_on \<^context> "dh" "dfz (?K \<inter> dm.carrier ?\<S>)");
val _ = Test.check "dhi: declared" (is_simp \<^context> "dfz (dm.carrier dhi) \<equiv> 0");
val _ = Test.check "dhi: the rule of dg.dcut that came through dh.v: declared"
  (is_simp \<^context> "dfz (?K \<inter> dm.carrier dhi) \<equiv> 0");
val _ = Test.check "dhi: and named"
  (Test.fact \<^context> "dhi.v.dcut.dz" "dfz (?K \<inter> dm.carrier dhi) = 0");
\<close>

lemma
  fixes M :: "'a dm"
  assumes M [extract_concepts]: "dh M"
  shows "dfz (dm.carrier M) = dm.one M"
proof -
  ML_val \<open>
    val _ = Test.check "a fixed dh: simp does not prove it"
      (not (Test.by_simp \<^context> "dfz (dm.carrier M) = dm.one M"));
  \<close>
  use_concept "dg (dh.v M)" by concept_fact
  show ?thesis by simp
qed


subsection \<open>The unit group: a declaration that goes to the host\<close>

text \<open>an instance without parameters in a host that is an ancestor of its concept.  The
  cancellation is written in the host's fields, so on the instance it is the rule of every
  bg: it takes effect only where a site of the host gives those fields constants of its own\<close>

consts bU :: "'a bm \<Rightarrow> 'a set"
consts binv :: "'a bm \<Rightarrow> 'a \<Rightarrow> 'a"
consts bUc :: "'a bm \<Rightarrow> 'a \<Rightarrow> 'a set"

lemma (in bg) cancel [simp]:
  "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> z \<in> carrier \<Longrightarrow> mult x y = mult x z \<longleftrightarrow> y = z" sorry
lemma (in bg) one_one [simp]: "mult one one = one" sorry
lemma (in bg) one_Q [simp]: "mult one one = one \<and> bQ carrier one" sorry

typedecl bk
consts bkc :: "bk set"  bkm :: "bk \<Rightarrow> bk \<Rightarrow> bk"  bk1 :: bk
concept_instance bkmon: bm
  where carrier = bkc (transparent) mult = bkm (transparent) one = bk1 (transparent)
  sorry

concept 'a br = rc :: "'a set" + times :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + runit :: 'a
  + mul: "'a bm" where carrier = rc mult = times one = runit

concept_instance (in bm) units: bg
  where carrier = "bU \<S>" (transparent) mult = mult (transparent) one = one (transparent)
    inv = "binv \<S>" (transparent)
  sorry

text \<open>the same cut down by a parameter, which no match binds\<close>

concept_instance (in bm) gunits: bg
  where carrier = "bUc \<S> g" (transparent) mult = mult (transparent) one = one (transparent)
    inv = "binv \<S>" (transparent)
  for g :: 'a
  sorry

text \<open>and with a bare set\<close>

concept_instance (in bm) usub: bg
  where carrier = H (transparent) mult = mult (transparent) one = one (transparent)
    inv = "binv \<S>" (transparent)
  if sub: "H \<subseteq> bU \<S>"
  for H :: "'a set"
  sorry

text \<open>sites of the host that come later: a view that keeps the host's writing, a view of a host
  without a field of its own, a global group, a view of a group\<close>

concept 'a bp = pm: "'a bm" + tag :: 'a

concept 'a bmr = "'a bm" + assumes bmr_ne: "carrier \<noteq> {}"
concept_instance (in bmr) runits: bg
  where carrier = "bU \<S>" (transparent) mult = mult (transparent) one = one (transparent)
    inv = "binv \<S>" (transparent)
  sorry
concept 'a bq = "'a bm" + v: "'a bmr" where carrier = carrier mult = mult one = one

text \<open>and a global instance of it, the operation not unfolded: its copy of the cancellation is an
  instance of the rule of bm.units\<close>

concept_instance bqi: bq
  where carrier = bkc (transparent) mult = bkm one = bk1 (transparent)
  sorry

typedecl bl
consts blc :: "bl set"  blm :: "bl \<Rightarrow> bl \<Rightarrow> bl"  bl1 :: bl  bli :: "bl \<Rightarrow> bl"
concept_instance blgrp: bg
  where carrier = blc (transparent) mult = blm (transparent) one = bl1 (transparent)
    inv = bli (transparent)
  sorry
concept 'a bv = vc :: "'a set" + vt :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + vu :: 'a + vi :: "'a \<Rightarrow> 'a"
  + grp: "'a bg" where carrier = vc mult = vt one = vu inv = vi

ML \<open>
local
  val ctxt = \<^context>;
  fun cancels asm units times =
    Test.by_simp ctxt (asm ^ "a \<in> " ^ units ^ " \<Longrightarrow> b \<in> " ^ units ^ " \<Longrightarrow> c \<in> " ^ units ^
      " \<Longrightarrow> " ^ times ^ " a b = " ^ times ^ " a c \<longleftrightarrow> b = c");
in
val _ = Test.check "bm.units: the cancellation is not declared, has its name, goes to bm"
  (not (is_simp ctxt "bs.mult (bm.bs ?S) ?x ?y = bs.mult (bm.bs ?S) ?x ?z") andalso
    Test.fact ctxt "bm.units.cancel" "?x \<in> bU ?S" andalso
    Test.passed_on ctxt "bm" "concept (bm.units ?S); ?x \<in> bU ?S");
val _ = Test.check "bm.units: simp does not prove it at an arbitrary bm"
  (not (cancels "bm M \<Longrightarrow> " "bU M" "bs.mult (bm.bs M)"));
val _ = Test.check "bkmon, a global instance of the host: declared and named"
  (cancels "" "bU bkmon" "bkm" andalso Test.fact ctxt "bkmon.units.cancel" "bkm ?x ?y = bkm ?x ?z");
val _ = Test.check "br.mul, a view with constants of its own: declared and named"
  (cancels "br R \<Longrightarrow> " "bU (br.mul R)" "br.times R" andalso
    Test.fact ctxt "br.mul.units.cancel" "br.times ?\<S> ?x ?y = br.times ?\<S> ?x ?z");
val _ = Test.check "bp.pm, a view that keeps the host's writing: declared and named"
  (cancels "bp P \<Longrightarrow> " "bU (bp.pm P)" "bs.mult (bm.bs (bp.pm P))" andalso
    Test.fact ctxt "bp.pm.units.cancel" "bU (bp.pm ?\<S>)");
val _ = Test.check "bq.v, a view of a host without a field of its own: withheld, named, a note"
  (withheld is_simp ctxt "bq.v.runits.cancel"
      "bs.mult (bm.bs ?\<S>) ?x ?y = bs.mult (bm.bs ?\<S>) ?x ?z" andalso
    Test.passed_on ctxt "bq" "bs.mult (bm.bs ?\<S>) ?x ?y = bs.mult (bm.bs ?\<S>) ?x ?z");
val _ = Test.check "bqi: a rule withheld at bm.units and again at bq.v: declared and named"
  (is_simp ctxt
      "concept (bm.units (bq.v bqi)); ?x \<in> bU (bq.v bqi); ?y \<in> bU (bq.v bqi); ?z \<in>" andalso
    Test.fact ctxt "bqi.v.units.cancel" "bs.mult (bm.bs bqi) ?x ?y = bs.mult (bm.bs bqi) ?x ?z");
val _ = Test.check "blgrp, a global group: it has its own copy of the rule; the other is named"
  (not (is_simp ctxt "?z \<in> bU (bg.bm blgrp)") andalso
    Test.fact ctxt "blgrp.units.cancel" "blm ?x ?y = blm ?x ?z" andalso
    cancels "" "blc" "blm" andalso not (cancels "" "bU (bg.bm blgrp)" "blm"));
val _ = Test.check "bv.grp, a view of a group: the same, no note of bv"
  (withheld is_simp ctxt "bv.grp.units.cancel" "?z \<in> bU (bg.bm (bv.grp ?\<S>))" andalso
    not (Test.passed_on ctxt "bv" "?z \<in> bU (bg.bm (bv.grp ?\<S>))") andalso
    Test.passed_on ctxt "bv" "bv.vt ?\<S> ?x ?y \<in> bU (bg.bm (bv.grp ?\<S>))" andalso
    cancels "bv V \<Longrightarrow> " "bv.vc V" "bv.vt V");
val _ = Test.check "bm.gunits: the parameter left open: a note of bm, no declaration, no name at its sites"
  (Test.passed_on ctxt "bm"
      "concept (bm.gunits ?S ?g)\<rbrakk> \<Longrightarrow> bs.mult (bm.bs ?S) (bm.one ?S) (bm.one ?S) = bm.one ?S" andalso
    not (is_simp ctxt "concept (bm.gunits bkmon ?g) \<Longrightarrow> bkm bk1 bk1") andalso
    Test.unnamed ctxt "bkmon.gunits.one_one" andalso Test.unnamed ctxt "br.mul.gunits.one_one");
end;
\<close>

text \<open>a declaration is not split: at the bare set the first rule of one_Q would go to the host, the
  second not, so the declaration stays\<close>

ML \<open>
val _ = Test.check "bm.usub: closure stays: named, no note of bm, no name at its sites"
  (not (is_simp \<^context> "concept (bm.usub ?S ?H)") andalso
    Test.fact \<^context> "bm.usub.bs_closed" "?x \<in> ?H" andalso
    not (Test.passed_on \<^context> "bm" "bs.mult (bm.bs ?S) ?x ?y \<in> ?H") andalso
    Test.unnamed \<^context> "bkmon.usub.bs_closed" andalso
    Test.unnamed \<^context> "br.mul.usub.bs_closed");
val _ = Test.check "bm.usub: one_Q, two rules, stays"
  (not (is_simp \<^context> "bQ ?H (bm.one ?S)") andalso
    not (Test.passed_on \<^context> "bm" "bQ ?H"));
val _ = Test.check "bm.units: one_Q goes to the host"
  (Test.passed_on \<^context> "bm" "bQ (bU ?S)" andalso
    is_simp \<^context> "bQ (bU bkmon) bk1");
\<close>

text \<open>use_concept at a structure of the host that is neither a variable nor a site: the
  cancellation on its units is a simp rule, what stayed at the bare set is none; and at a fixed
  substructure, where no concept premise has a variable, closure is one\<close>

consts bmk :: "nat \<Rightarrow> 'a bm"

lemma
  fixes n :: nat and H :: "'a set"
  assumes M [extract_concepts]: "bm (bmk n :: 'a bm)"
    and S [extract_concepts]: "bg (bm.usub (bmk n :: 'a bm) H)"
  shows True
proof -
  use_concept "bm (bmk n :: 'a bm)" by concept_fact
  ML_val \<open>
    val _ = Test.check "use_concept at the host: the cancellation on its units"
      (Test.by_simp \<^context> ("a \<in> bU (bmk n :: 'a bm) \<Longrightarrow> b \<in> bU (bmk n) \<Longrightarrow> c \<in> bU (bmk n) \<Longrightarrow> " ^
        "bs.mult (bm.bs (bmk n)) a b = bs.mult (bm.bs (bmk n)) a c \<longleftrightarrow> b = c"));
    val _ = Test.check "use_concept at the host: no rule about an arbitrary set"
      (not (is_simp \<^context> "concept (bm.usub (bmk n) ?H)"));
    val _ = Test.check "a fixed substructure: closure is not proved before use_concept"
      (not (Test.by_simp \<^context>
        "a \<in> H \<Longrightarrow> b \<in> H \<Longrightarrow> bs.mult (bm.bs (bmk n)) a b \<in> H"));
  \<close>
  use_concept K: "bg (bm.usub (bmk n :: 'a bm) H)" by concept_fact
  ML_val \<open>
    val _ = Test.check "a fixed substructure: use_concept declares closure"
      (Test.by_simp \<^context> "a \<in> H \<Longrightarrow> b \<in> H \<Longrightarrow> bs.mult (bm.bs (bmk n)) a b \<in> H");
    val _ = Test.check "a fixed substructure: the cancellation on its units is named, no simp rule"
      (withheld is_simp \<^context> "K.units.cancel" "?z \<in> bU (bg.bm (bm.usub (bmk n) H))");
  \<close>
  show ?thesis ..
qed


subsection \<open>The pattern test: the shipped pattern\<close>

text \<open>at an instance in the host's own constants the direction check has no rule to compare with\<close>

lemma (in bg) neg_law [simp]: "(mult x x \<notin> carrier) = bP x" sorry
lemma (in bg) conj_law [simp]: "(x \<in> carrier \<and> mult x x \<in> carrier) = bP x" sorry
lemma (in bg) set_law [simp]: "bP {x \<in> carrier. inv x = x}" sorry
lemma (in bg) at_unit [simp]: "bQ carrier one" sorry

concept_instance (in br) isub: bm
  where carrier = I (transparent) mult = times (transparent) one = runit (transparent)
  if sub: "I \<subseteq> rc"
  for I :: "'a set"
  sorry
concept_instance (in br) gsub: bg
  where carrier = I (transparent) mult = times (transparent) one = runit (transparent)
    inv = "binv (br.mul \<S>)" (transparent)
  if sub: "I \<subseteq> bU (br.mul \<S>)"
  for I :: "'a set"
  sorry

ML \<open>
val _ = Test.check "br.isub: a membership in the bare set: withheld, named, no note of br"
  (withheld is_simp \<^context> "br.isub.bs_closed" "br.times ?S ?x ?y \<in> ?I" andalso
    not (Test.passed_on \<^context> "br" "br.times ?S ?x ?y \<in> ?I"));
val _ = Test.check "br.gsub: under a negation, in a conjunction, under a binder"
  (withheld is_simp \<^context> "br.gsub.neg_law" "br.times ?S ?x ?x \<notin> ?I" andalso
    withheld is_simp \<^context> "br.gsub.conj_law" "?x \<in> ?I \<and> br.times ?S ?x ?x \<in> ?I" andalso
    withheld is_simp \<^context> "br.gsub.set_law" "{x \<in> ?I. binv (br.mul ?S) x = x}");
val _ = Test.check "br.gsub: a place that no pattern names, and no rule for the check: declared"
  (is_simp \<^context> "bQ ?I (br.runit ?S)");
val _ = Test.check "bm.usub: the same place where the check has a rule: withheld"
  (withheld is_simp \<^context> "bm.usub.at_unit" "bQ ?H (bm.one ?S)");
\<close>

text \<open>a parameter that a view lays bare\<close>

concept_instance (in bm) cut: bm
  where carrier = "K \<inter> carrier" (transparent) mult = mult (transparent) one = one (transparent)
  if h: "one \<in> K"
  for K :: "'a set"
  sorry
concept 'a bw = wt :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + wu :: 'a
  + all: "'a bm" where carrier = UNIV mult = wt one = wu

ML \<open>
val _ = Test.check "bm.cut: closure names the parameter and the structure: declared, a note of bm"
  (is_simp \<^context> "bs.mult (bm.bs ?S) ?x ?y \<in> ?K" andalso
    Test.passed_on \<^context> "bm" "concept (bm.cut ?S ?K)");
val _ = Test.check "bw.all: the view lays the parameter bare: withheld, named, no note of bw"
  (withheld is_simp \<^context> "bw.all.cut.bs_closed" "bw.wt ?\<S> ?x ?y \<in> ?K" andalso
    not (Test.passed_on \<^context> "bw" "bw.wt ?\<S> ?x ?y \<in> ?K"));
\<close>

text \<open>the law of a map at a global instance: the parameter is applied to a term.  The first law is
  that of an ancestor.  The instance gives groups where the laws speak of their monoids, so the
  direction check has no rule to compare with\<close>

concept ('a, 'b) bmap = S: "'a bm" + T: "'b bm" + h :: "'a \<Rightarrow> 'b"
concept ('a, 'b) bmapc = "('a, 'b) bmap" + A: "'a bg" where bm = S + B: "'b bg" where bm = T
lemma (in bmap) map_M [simp]: "bM (h (bm.one S)) (bm.one T)" sorry
lemma (in bmapc) map_one [intro]: "h (bm.one S) = bm.one T" sorry

concept_instance bhom: "('a, 'b) bmapc"
  where A = G B = L h = f (transparent)
  if hom: "bg G \<and> bg L"
  for G :: "'a bg" and L :: "'b bg" and f :: "'a \<Rightarrow> 'b"
  sorry

ML \<open>
val _ = Test.check "bhom: neither law of the map is declared, both have their names"
  (withheld is_simp \<^context> "bhom.map_M" "bM (?f (bm.one (bg.bm ?G))) (bm.one (bg.bm ?L))" andalso
    withheld is_intro \<^context> "bhom.map_one" "?f (bm.one (bg.bm ?G)) = bm.one (bg.bm ?L)");
\<close>

text \<open>a rule of a block with a concept premise of its own, about an arbitrary set there: it is not
  declared at a view, at a global instance, whose copy has that premise only, nor by use_concept at
  a fixed structure\<close>

lemma (in bm) own_closed [simp]:
  "bg (bm.usub \<S> K) \<Longrightarrow> x \<in> K \<Longrightarrow> y \<in> K \<Longrightarrow> mult x y \<in> K" sorry

ML \<open>
val _ = Test.check "own_closed: not declared at br.mul, where it has its name, nor at bkmon"
  (Test.fact \<^context> "br.mul.own_closed" "br.times ?\<S> ?x ?y \<in> ?K" andalso
    not (is_simp \<^context> "br.times ?\<S> ?x ?y \<in> ?K \<equiv>") andalso
    not (is_simp \<^context> "bkm ?x ?y \<in> ?K \<equiv>"));
\<close>

lemma
  fixes R :: "'a br"
  assumes R [extract_concepts]: "br R"
  shows True
proof -
  use_concept K: "bm (br.mul R)" by concept_fact
  ML_val \<open>
    val _ = Test.check "own_closed: nor after use_concept at br.mul R, where it has its name"
      (Test.fact \<^context> "K.own_closed" "br.times R ?x ?y \<in> ?K" andalso
        not (is_simp \<^context> "br.times R ?x ?y \<in> ?K \<equiv>"));
  \<close>
  show ?thesis ..
qed

text \<open>clause (b), at an instance in the host's own constants whose inverse is a bare parameter:
  applied to the bound variable, it is not bare.  And a variable of the law itself, in no concept
  premise, does not count, whatever its argument is\<close>

concept_instance (in br) finv: bg
  where carrier = rc (transparent) mult = times (transparent) one = runit (transparent)
    inv = f (transparent)
  for f :: "'a \<Rightarrow> 'a"
  sorry
concept_instance (in bm) unitp: bg
  where carrier = "bU \<S>" (transparent) mult = mult (transparent) one = e (transparent)
    inv = "binv \<S>" (transparent)
  for e :: 'a
  sorry

lemma (in bg) inv_set [simp]: "{x \<in> carrier. inv x = inv one} = {one}" sorry
lemma (in bg) inv_one [simp]: "inv one = one" sorry
lemma (in bg) app_law [simp]: "bQ carrier (F one)" for F :: "'a \<Rightarrow> 'a" sorry

ML \<open>
val _ = Test.check "br.finv: the inverse applied to the bound variable too: declared"
  (is_simp \<^context> "{x \<in> br.rc ?S. ?f x = ?f (br.runit ?S)} \<equiv> {br.runit ?S}");
val _ = Test.check "br.finv: applied to the unit alone: withheld, named, no note of br"
  (not (is_simp \<^context> "concept (br.finv ?S ?f) \<Longrightarrow> ?f (br.runit ?S)") andalso
    Test.fact \<^context> "br.finv.inv_one" "?f (br.runit ?S) = br.runit ?S" andalso
    not (Test.passed_on \<^context> "br" "?f (br.runit ?S) = br.runit ?S"));
val _ = Test.check "bm.unitp: the applied variable is in no concept premise: declared"
  (is_simp \<^context> "bQ (bU ?S) (?F ?e)");
\<close>


subsection \<open>The pattern test: patterns of a user\<close>

text \<open>each pattern has a constant of its own, so that it judges no other copy.  First a pattern with
  a variable of each prefix, at an instance with a bare carrier and a bare unit, the rest in the
  host's own constants\<close>

consts bA :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
consts bB :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"
consts bC :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"
consts bD :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"
consts bE :: "'a \<Rightarrow> bool"
consts bF :: "'a \<Rightarrow> bool"
consts bL :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

concept_instance (in br) mx: bg
  where carrier = H (transparent) mult = times (transparent) one = e (transparent)
    inv = "binv (br.mul \<S>)" (transparent)
  if sub: "H \<subseteq> rc"
  for H :: "'a set" and e :: 'a
  sorry

lemma (in bg) early [simp]: "bA carrier one (inv (inv x))" sorry

declare [[concept_import_too_general "bA ?var_A ?bare_var_B _"]]

lemma (in bg) two_a [simp]: "bA carrier one (inv one)" sorry
lemma (in bg) two_b [simp]: "bA carrier one (inv x)" sorry
lemma (in bg) two_c [simp]: "bA carrier x (inv one)" sorry
lemma (in bg) two_d [simp]: "(x \<in> carrier \<and> bA carrier x (inv one)) = bP x" sorry
lemma (in bg) two_e [simp]: "(x \<in> carrier \<and> bA carrier one (inv one)) = bP x" sorry

ML \<open>
val _ = Test.check "a pattern declared after an instance does not change the instance"
  (is_simp \<^context> "bA ?H ?e (binv (br.mul ?S) (binv (br.mul ?S) ?x))");
val _ = Test.check "bA, two_a: the unit is not bare: declared"
  (is_simp \<^context> "bA ?H ?e (binv (br.mul ?S) ?e) \<equiv> True");
val _ = Test.check "bA, two_b: both conditions hold: withheld, named, no note of br"
  (withheld is_simp \<^context> "br.mx.two_b" "bA ?H ?e (binv (br.mul ?S) ?x)" andalso
    not (Test.passed_on \<^context> "br" "bA ?H ?e (binv (br.mul ?S) ?x)"));
val _ = Test.check "bA, two_c: a variable of no concept premise: declared"
  (is_simp \<^context> "bA ?H ?x (binv (br.mul ?S) ?e) \<equiv> True");
val _ = Test.check "two_d: the pattern does not fit, so it names no place of the set: declared"
  (is_simp \<^context> "?x \<in> ?H \<and> bA ?H ?x (binv (br.mul ?S) ?e)");
val _ = Test.check "two_e: it fits, does not match, and names the place: the shipped one withholds"
  (withheld is_simp \<^context> "br.mx.two_e" "?x \<in> ?H \<and> bA ?H ?e (binv (br.mul ?S) ?e)");
\<close>

text \<open>such a pattern and the host: its variable for the structure gets the host's structure
  variable, the other a parameter.  With _ for the structure it asks for the parameter alone\<close>

declare [[concept_import_too_general "bB (bU ?var_S) ?bare_var_E",
  concept_import_too_general "bC (bU _) ?bare_var_E"]]

lemma (in bg) host_law [simp]: "bB carrier one" sorry
lemma (in bg) stay_law [simp]: "bC carrier one" sorry

ML \<open>
val _ = Test.check "bB at bm.unitp: withheld, a note of bm, declared at a global instance of it"
  (not (is_simp \<^context> "bB (bU ?S) ?e") andalso
    Test.passed_on \<^context> "bm" "bB (bU ?S) ?e" andalso
    is_simp \<^context> "bB (bU bkmon) ?e");
val _ = Test.check "bC at bm.unitp: withheld, named, stays"
  (withheld is_simp \<^context> "bm.unitp.stay_law" "bC (bU ?S) ?e" andalso
    not (Test.passed_on \<^context> "bm" "bC (bU ?S) ?e") andalso
    not (is_simp \<^context> "bC (bU bkmon) ?e") andalso
    Test.unnamed \<^context> "bkmon.unitp.stay_law");
\<close>

text \<open>a pattern without a variable that asks for something withholds wherever it fits, also where
  the concept premises have no variable, and the declaration stays\<close>

declare [[concept_import_too_general "bD _ _"]]

lemma (in bg) no_var [simp]: "bD carrier (inv one)" sorry
lemma (in bm) no_var_v [simp]: "bD carrier one" sorry

ML \<open>
val _ = Test.check "bD at bm.usub: withheld, named"
  (withheld is_simp \<^context> "bm.usub.no_var" "bD ?H (binv ?S (bm.one ?S))");
val _ = Test.check "bD at bkmon, a global instance: withheld, named"
  (withheld is_simp \<^context> "bkmon.no_var_v" "bD bkc bk1");
val _ = Test.check "bD at br.mul, a view: withheld, named, no note of br"
  (not (is_simp \<^context> "bD (br.rc") andalso
    Test.fact \<^context> "br.mul.no_var_v" "bD (br.rc ?\<S>) (br.runit ?\<S>)" andalso
    not (Test.passed_on \<^context> "br" "bD (br.rc ?\<S>) (br.runit ?\<S>)"));
\<close>

concept_instance brglob: br
  where rc = bkc (transparent) times = bkm (transparent) runit = bk1 (transparent)
  sorry

ML \<open>
val _ = Test.check "bD: at a site of br neither a copy nor a name"
  (Test.unnamed \<^context> "brglob.mul.no_var_v" andalso
    not (Test.has \<^context> "brglob" "bD bkc bk1"));
\<close>

text \<open>a fact of two theorems, the first of which stays at a view: at a site of the host the fact is
  bound with the second alone, which is the first of the fact there\<close>

lemma (in bm) pair [simp]:
  "bg (bm.usub \<S> K) \<Longrightarrow> x \<in> K \<Longrightarrow> mult x x \<in> K" "mult one (mult one one) = one" sorry

ML \<open>
fun theorems name =
  let val ths = map (Test.shown \<^context>) (these (try (Proof_Context.get_thms \<^context>) name))
  in Test.out ("  " ^ name ^ ": " ^ space_implode "   and   " ths); ths end;
val _ = Test.check "br.mul.pair: both theorems" (length (theorems "br.mul.pair") = 2);
val _ = Test.check "brglob.mul.pair: the second alone"
  (theorems "brglob.mul.pair" = ["bkm bk1 (bkm bk1 bk1) = bk1"]);
\<close>

lemma
  fixes M :: "'a bm" and H :: "'a set"
  assumes S [extract_concepts]: "bg (bm.usub M H)"
  shows True
proof -
  use_concept K: "bg (bm.usub M H)" by concept_fact
  ML_val \<open>
    val _ = Test.check "bD after use_concept at a fixed substructure: withheld, named"
      (not (Test.by_simp \<^context> "bD H (binv M (bm.one M))") andalso
        Test.fact \<^context> "K.no_var" "bD H (binv M (bm.one M))");
  \<close>
  show ?thesis ..
qed

text \<open>a pattern of one variable at the place of the structure term, with a law of the richer
  concept written in the host's fields: at the instance without parameters nothing else withholds
  it and it goes to the host; at the bare set the direction check gives the set a term as well, and
  it stays\<close>

declare [[concept_import_too_general "bm.one ?var_S"]]

lemma (in bg) unit_law [simp]: "bQ carrier one = bE one" sorry

ML \<open>
val _ = Test.check "bm.units: withheld at the structure term, declared at bkmon and at bp.pm"
  (not (is_simp \<^context> "concept (bm.units ?S) \<Longrightarrow> bQ (bU ?S) (bm.one ?S) \<equiv> bE (bm.one ?S)") andalso
    is_simp \<^context> "bQ (bU bkmon) bk1 \<equiv> bE bk1" andalso
    is_simp \<^context>
      "bQ (bU (bp.pm ?\<S>)) (bm.one (bp.pm ?\<S>)) \<equiv> bE (bm.one (bp.pm ?\<S>))");
val _ = Test.check "bm.usub: it stays"
  (not (is_simp \<^context> "bQ ?H (bm.one ?S) \<equiv> bE (bm.one ?S)") andalso
    not (Test.passed_on \<^context> "bm" "bQ ?H (bm.one ?S) = bE (bm.one ?S)") andalso
    not (is_simp \<^context> "bQ ?H bk1 \<equiv> bE bk1"));
\<close>

declare [[concept_import_too_general del "bm.one ?var_S"]]

text \<open>a pattern with a binder: _ stands for the body, with the bound variable or without\<close>

declare [[concept_import_too_general "\<forall>x\<in>?var_A. _"]]

lemma (in bg) all_law [simp]: "(\<forall>x\<in>carrier. bP (inv x)) = bF one" sorry

ML \<open>
val _ = Test.check "br.gsub: a pattern with a binder: withheld, named"
  (withheld is_simp \<^context> "br.gsub.all_law" "\<forall>x\<in>?I. bP (binv (br.mul ?S) x)");
\<close>

declare [[concept_import_too_general del "\<forall>y\<in>?var_B. _"]]

text \<open>a variable that asks for a bare one, under the binders of a pattern: _ stands for a larger
  term with the bound variable, or for the bound variable alone, where the copy is
  eta-contracted.  The same law about bN', which no pattern names, is declared\<close>

consts bN :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
consts bN' :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
consts bO :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool"

declare [[concept_import_too_general "bO (\<lambda>x y. bN ?bare_var_A _ _) _"]]

lemma (in bg) under_1 [simp]: "bO (\<lambda>x y. bN carrier (mult x x) y) one" sorry
lemma (in bg) under_2 [simp]: "bO (\<lambda>x y. bN carrier x y) one" sorry
lemma (in bg) under_3 [simp]: "bO (\<lambda>x y. bN' carrier x y) one" sorry

ML \<open>
val _ = Test.check "br.gsub: ?bare_var_ under two binders, _ a larger term: withheld, named"
  (withheld is_simp \<^context> "br.gsub.under_1" "bN ?I (br.times ?S x x)");
val _ = Test.check "br.gsub: the same, _ the bound variables alone: withheld, named"
  (withheld is_simp \<^context> "br.gsub.under_2" "bO (bN ?I) (br.runit ?S)");
val _ = Test.check "br.gsub: the same law, which no pattern names: declared"
  (is_simp \<^context> "bO (bN' ?I) (br.runit ?S)");
\<close>

text \<open>the shipped pattern asks for a bare variable; with ?var_ it is withheld at every variable of a
  concept premise.  del takes out the pattern that differs in the names of its variables only, the
  prefix kept, and warns where there is none\<close>

consts bR :: "'a bg \<Rightarrow> 'a \<Rightarrow> 'a"

lemma (in bg) rep_1 [intro]: "bR \<S> one \<in> carrier" sorry

declare [[concept_import_too_general "_ \<in> ?var_X"]]

lemma (in bg) rep_2 [intro]: "bR \<S> (inv one) \<in> carrier" sorry

ML \<open>
val _ = Test.check "bm.usub: the set also stands in the structure term: declared under ?bare_var_"
  (is_intro \<^context> "bR (bm.usub ?S ?H) (bm.one ?S) \<in> ?H");
val _ = Test.check "bm.usub: and withheld under ?var_"
  (withheld is_intro \<^context> "bm.usub.rep_2" "bR (bm.usub ?S ?H) (binv ?S (bm.one ?S)) \<in> ?H");

(*the warnings of a text run on the theory, which must give no error*)
fun warnings_of text =
  let
    val (result, warnings) =
      Thread_Messages.warnings (fn () => Test.error_of \<^theory> text);
    val _ = warnings |> List.app (fn s => Test.out ("    warning: " ^ s));
  in if result = "no error" then warnings else error result end;
val _ = Test.check "del: no warning for a pattern that is declared by other names"
  (null (warnings_of "declare [[concept_import_too_general del \"_ \<in> ?var_Y\"]]") andalso
    null (warnings_of "declare [[concept_import_too_general del \"_ \<in> ?bare_var_A\"]]"));
val _ = Test.check "del: a warning for one that is not"
  (warnings_of "declare [[concept_import_too_general del \"_ \<notin> ?var_X\"]]" =
    ["Not a declared concept_import_too_general pattern:\n_ \<notin> ?var_X"]);
val _ = Test.check "del in a bundle that is unbundled twice: one warning"
  (warnings_of ("bundle b = [[concept_import_too_general del \"_ \<notin> ?var_X\"]] " ^
      "unbundle b unbundle b") =
    ["Not a declared concept_import_too_general pattern:\n_ \<notin> ?var_X"]);
\<close>

declare [[concept_import_too_general del "_ \<in> ?bare_var_A"]]

lemma (in bg) rep_3 [intro]: "bR \<S> (inv (inv one)) \<in> carrier" sorry

declare [[concept_import_too_general del "_ \<in> ?var_X"]]

lemma (in bg) closed_4 [simp]: "mult x (mult y z) \<in> carrier" sorry

declare [[concept_import_too_general "_ \<in> ?bare_var_X"]]

ML \<open>
val _ = Test.check "del of the shipped pattern leaves the other"
  (not (is_intro \<^context> "bR (bm.usub ?S ?H) (binv ?S (binv ?S (bm.one ?S))) \<in> ?H"));
val _ = Test.check "br.gsub: without both patterns, closure in the host's own constants is declared"
  (is_simp \<^context> "br.times ?S ?x (br.times ?S ?y ?z) \<in> ?I");
\<close>

text \<open>a pattern declared in the block of a concept withholds at a later instance too\<close>

context bg
begin
declare [[concept_import_too_general "bL ?var_A _"]]
end

lemma (in bg) late_law [simp]: "bL carrier (mult one one)" sorry

ML \<open>
val _ = Test.check "a pattern declared in a block: withheld at br.gsub, named"
  (not (is_simp \<^context> "bL ?I") andalso
    Test.fact \<^context> "br.gsub.late_law" "bL ?I (br.times ?S (br.runit ?S) (br.runit ?S))");
\<close>

text \<open>and what the block fixes is generalised in it: a pattern about the structure of the block
  withholds at an instance that is another structure of the concept.  The same law about bK',
  which no pattern names, is declared there\<close>

consts bK :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"
consts bK' :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"

lemma (in dm) free_law [simp]: "bK' carrier one" sorry

context dm
begin
declare [[concept_import_too_general "bK carrier _"]]
end

lemma (in dm) fixed_law [simp]: "bK carrier one" sorry

concept_instance dmi: dm where carrier = "UNIV :: int set" one = "0" (transparent)
  sorry

ML \<open>
val _ = Test.check "a pattern about the structure of a block: withheld at dmi, named"
  (is_simp \<^context> "bK' (dm.carrier dmi) 0" andalso
    not (is_simp \<^context> "bK (dm.carrier dmi)") andalso
    Test.fact \<^context> "dmi.fixed_law" "bK (dm.carrier dmi) 0");
\<close>

text \<open>a pattern deleted between two sites of a host, k1 and k2: what it withheld at the instance in
  the host does not come back there, and k2 takes the rule of the note for one that was declared
  there.  Declaring the copy of the instance gives what k2 lacks\<close>

concept 'a em = carrier :: "'a set" + one :: 'a
concept 'a eg = "'a em" + inv :: "'a \<Rightarrow> 'a"

typedecl ek
consts eU :: "'a em \<Rightarrow> 'a set"
consts einv :: "'a em \<Rightarrow> 'a \<Rightarrow> 'a"
consts eB :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"
consts k1c :: "ek set"  k1o :: ek  k2c :: "ek set"  k2o :: ek

declare [[concept_import_too_general "eB (eU ?var_S) ?bare_var_E"]]

lemma (in eg) e_law [simp]: "eB carrier one" sorry

concept_instance (in em) ue: eg
  where carrier = "eU \<S>" (transparent) one = e (transparent) inv = "einv \<S>" (transparent)
  for e :: 'a
  sorry
concept_instance k1: em where carrier = k1c (transparent) one = k1o (transparent)
  sorry

ML \<open>
val _ = Test.check "em.ue: withheld, named, a note of em"
  (withheld is_simp \<^context> "em.ue.e_law" "eB (eU ?S) ?e" andalso
    Test.passed_on \<^context> "em" "eB (eU ?S) ?e");
val _ = Test.check "k1, under the pattern: a simp rule" (is_simp \<^context> "eB (eU k1) ?e");
val _ = Test.check "k1: named" (Test.fact \<^context> "k1.ue.e_law" "eB (eU k1) ?e");
val _ = Test.check "k1: simp proves the law"
  (Test.by_simp \<^context> "concept (em.ue k1 E) \<Longrightarrow> eB (eU k1) E");
\<close>

declare [[concept_import_too_general del "eB (eU ?var_S) ?bare_var_E"]]

concept_instance k2: em where carrier = k2c (transparent) one = k2o (transparent)
  sorry

ML \<open>
val _ = Test.check "k2, after the pattern is deleted: no simp rule"
  (not (is_simp \<^context> "eB (eU k2) ?e"));
val _ = Test.check "k2: no name" (Test.unnamed \<^context> "k2.ue.e_law");
val _ = Test.check "k1 keeps its simp rule" (is_simp \<^context> "eB (eU k1) ?e");
val _ = Test.check "k1 keeps its name" (Test.fact \<^context> "k1.ue.e_law" "eB (eU k1) ?e");
val _ = Test.check "em.ue: still no simp rule" (not (is_simp \<^context> "eB (eU ?S) ?e"));
val _ = Test.check "k2: simp does not prove the law"
  (not (Test.by_simp \<^context> "concept (em.ue k2 E) \<Longrightarrow> eB (eU k2) E"));
\<close>

declare em.ue.e_law [simp]

ML \<open>
val _ = Test.check "k2: simp proves it once the copy of em.ue is declared"
  (Test.by_simp \<^context> "concept (em.ue k2 E) \<Longrightarrow> eB (eU k2) E");
\<close>


subsection \<open>A rule that comes to a site through two others\<close>

text \<open>the cancellation comes from cbm to kf by the view cm, which declares it, and from there to fr
  by the instance core, whose copy is more general than the rule of kf.cm, so that it is withheld
  and goes to the host.  At a site of fr it is compared with the rule of kf.cm.  A global kf has its
  own copy of that rule, or uses it as it is, and gets no second rule\<close>

concept 'a fm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
consts fU :: "'a fm \<Rightarrow> 'a set"
consts fi :: "'a fm \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a cbm = "'a fm" + assumes cbm_ne: "carrier \<noteq> {}"
lemma (in cbm) r_cancel [simp]:
  "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> z \<in> carrier \<Longrightarrow> mult y x = mult z x \<longleftrightarrow> y = z" sorry

concept 'a fr = rc :: "'a set" + times :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + runit :: 'a
  + mul: "'a fm" where carrier = rc mult = times one = runit
concept 'a kf = "'a fr" + rinv :: "'a \<Rightarrow> 'a"
  + cm: "'a cbm" where carrier = rc mult = times one = runit

concept_instance (in fr) core: kf
  where rc = "fU (fr.mul \<S>)" (transparent) times = times (transparent)
    runit = runit (transparent) rinv = "fi (fr.mul \<S>)" (transparent)
  sorry

text \<open>the sites of fr: a component of another concept; a global fr whose operation is not
  unfolded; a global kf, all unfolded, and one whose operation is not\<close>

concept 'a fw = r: "'a fr" + wf :: "'a \<Rightarrow> 'a"

typedecl fk
consts fkc :: "fk set"  fkm :: "fk \<Rightarrow> fk \<Rightarrow> fk"  fk1 :: fk
concept_instance brg: fr
  where rc = fkc (transparent) times = fkm runit = fk1 (transparent)
  sorry

typedecl fl
consts flc :: "fl set"  flm :: "fl \<Rightarrow> fl \<Rightarrow> fl"  fl1 :: fl  fli :: "fl \<Rightarrow> fl"
concept_instance kfg: kf
  where rc = flc (transparent) times = flm (transparent) runit = fl1 (transparent)
    rinv = fli (transparent)
  sorry
concept_instance kfn: kf
  where rc = flc (transparent) times = flm runit = fl1 (transparent) rinv = fli (transparent)
  sorry

ML \<open>
local
  val ctxt = \<^context>;
  fun cancels ctxt asm carrier times =
    Test.by_simp ctxt (asm ^ "a \<in> " ^ carrier ^ " \<Longrightarrow> b \<in> " ^ carrier ^ " \<Longrightarrow> c \<in> " ^ carrier ^
      " \<Longrightarrow> " ^ times ^ " b a = " ^ times ^ " c a \<longleftrightarrow> b = c");
in
val _ = Test.check "kfg: one cancellation rule with this left side"
  (length (Test.simp_rules ctxt "flm ?y ?x = flm ?z ?x \<equiv> ?y = ?z") = 1);
val _ = Test.check "kfg: simp cancels in the carrier" (cancels ctxt "" "flc" "flm");
val _ = Test.check "kfg: and not in the units"
  (not (cancels ctxt "" "fU (fr.mul (kf.fr kfg))" "flm"));
val _ = Test.check "kfg: in the units with the copy by its name"
  (cancels (Simplifier.add_simps (Proof_Context.get_thms ctxt "kfg.core.cm.r_cancel") ctxt)
    "" "fU (fr.mul (kf.fr kfg))" "flm");
val _ = Test.check "kfn: the copy through core: named, not declared"
  (withheld is_simp ctxt "kfn.core.cm.r_cancel"
    "fr.times (kf.fr kfn) ?y ?x = fr.times (kf.fr kfn) ?z ?x");
val _ = Test.check "kfn: simp does not cancel in the units"
  (not (cancels ctxt "" "fU (fr.mul (kf.fr kfn))" "fr.times (kf.fr kfn)"));
val _ = Test.check "brg: declared"
  (is_simp ctxt "fr.times brg ?y ?x = fr.times brg ?z ?x \<equiv> ?y = ?z");
val _ = Test.check "brg: named"
  (Test.fact ctxt "brg.core.cm.r_cancel" "fr.times brg ?y ?x = fr.times brg ?z ?x");
val _ = Test.check "brg: simp cancels in the units"
  (cancels ctxt "" "fU (fr.mul brg)" "fr.times brg");
val _ = Test.check "fw.r: declared"
  (is_simp ctxt "fr.times (fw.r ?\<S>) ?y ?x = fr.times (fw.r ?\<S>) ?z ?x \<equiv> ?y = ?z");
val _ = Test.check "fw.r: named"
  (Test.fact ctxt "fw.r.core.cm.r_cancel"
    "fr.times (fw.r ?\<S>) ?y ?x = fr.times (fw.r ?\<S>) ?z ?x");
val _ = Test.check "fw.r: simp cancels in the units"
  (cancels ctxt "fw R \<Longrightarrow> " "fU (fr.mul (fw.r R))" "fr.times (fw.r R)");
end;
\<close>


ML \<open>
val _ = Test.check "use_concept: after the block the simp rule is gone"
  (null (Test.simp_rules \<^context> "+ 2 * 3 - 2 * 3 \<equiv>"));
val _ = Test.dump \<^context> ["monoid", "group", "order", "preorder", "comm_monoid", "pointed", "wrap", "r0", "r1", "r2", "m4", "w4", "b0"];
\<close>


section \<open>The fixes of the audits (test 18 of CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md)\<close>

text \<open>I1: a copy's key and group land on the term that the fact gives, not on its frozen form.
  An instance whose parameter has the name of that of monoid.sub declares, its copies of the
  shape of those of one whose parameter has another name; a proof at an instance whose parameter
  has the name of that of an instance in the concept gains no rule of that instance\<close>

concept_instance hk18: "'b set monoid"
  where carrier = "Pow K" (transparent)  mult = "(\<union>)" (transparent)  one = "{}" (transparent)
  for K :: "'b set"
  sorry

ML \<open>
local
  val thy = \<^theory>;
  (*hp18 is declared in a copy of the theory, so that where it fails this one goes on*)
  val hp_text =
    "concept_instance hp18: \"'b set monoid\" where carrier = \"Pow H\" (transparent)  " ^
    "mult = \"(\<union>)\" (transparent)  one = \"{}\" (transparent)  for H :: \"'b set\" sorry";
  fun run [] st = SOME (Toplevel.theory_of st)
    | run (tr :: trs) st =
        (case Toplevel.command_errors tr st of
          ([], SOME st') => run trs st'
        | _ => NONE);
  val hp_thy =
    run (Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start hp_text)
      (Toplevel.make_state (SOME (Context.Theory thy)));
  val _ = Test.error_of thy hp_text;
  fun site_copies thy' name =
    (case Test.site (Proof_Context.init_global thy') name of
      SOME full => map #copy (Concept_Import.copies_at thy' full)
    | NONE => []);
  val hk = site_copies thy "hk18";
  val hp = (case hp_thy of SOME thy' => site_copies thy' "hp18" | NONE => []);
  val as_hk =
    Term.map_aterms (fn Const (c, T) =>
        if Long_Name.base_name c = "hp18" then Const (Sign.intern_const thy "hk18", T)
        else Const (c, T)
      | t => t);
  val _ = Test.out ("  copies at hk18: " ^ string_of_int (length hk) ^ "; at hp18: " ^
    string_of_int (length hp));
in
  val _ = Test.check "I1: hp18, its parameter named H, declares; its copies have the shape of hk18's"
    (not (null hp) andalso length hp = length hk andalso
      forall (fn th =>
        exists (fn th' => Pattern.equiv thy (as_hk (Thm.prop_of th), Thm.prop_of th')) hk) hp);
end
\<close>

text \<open>I1, a second case (zone E): an instance of a concept with two views whose parameter K has the
  name, at another type, of the parameter of an instance in a concept that it reaches by a view\<close>

concept 'a bm18 = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

lemma (in bm18) bm18_closed [simp]:
  "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
  sorry

concept ('a, 'b) bmap18 = S: "'a bm18" + T: "'b bm18" + h :: "'a \<Rightarrow> 'b"

concept_instance (in bm18) cut: bm18
  where carrier = "K \<inter> carrier" (transparent)  mult = mult (transparent)  one = one (transparent)
  if h: "one \<in> K"
  for K :: "'a set"
  sorry

ML \<open>
val _ = Test.check "I1: hb18 of bmap18, its parameter K named as that of bm18.cut, declares"
  (Test.error_of \<^theory>
    ("concept_instance hb18: \"('a, 'b) bmap18\" where S = G  T = K  h = f (transparent)  " ^
     "if hom: \"bm18 G \<and> bm18 K\"  for G :: \"'a bm18\" and K :: \"'b bm18\" and " ^
     "f :: \"'a \<Rightarrow> 'b\" sorry") = "no error");
\<close>

consts tag_s18 :: "'b \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a m18 = carrier :: "'a set" + one :: 'a

concept 'a r18 = "'a m18" + zero :: 'a + rv: "'a m18" where carrier = carrier

lemma (in r18) s_rule18 [simp]: "tag_s18 \<S> (r18.zero \<S>) = True"
  sorry

concept_instance (in r18) rs: r18
  where carrier = H (transparent)  one = "m18.one (r18.m18 \<S>)" (transparent)
    zero = "r18.zero \<S>" (transparent)  rv.one = "m18.one (r18.rv \<S>)" (transparent)
  if h: "r18.zero \<S> \<in> H"
  for H :: "'a set"
  sorry

concept_instance hr18: r18
  where carrier = H (transparent)  one = x (transparent)  zero = x (transparent)
    rv.one = x (transparent)
  for H :: "'a set" and x :: 'a
  sorry

lemma True
proof -
  fix A0 :: "nat set" and x0 :: nat
  use_concept "r18 (hr18 A0 x0)" sorry
  ML_val \<open>
    val rules =
      Simplifier.dest_simps (simpset_of \<^context>) |> map #2 |> filter (fn th =>
        Term.exists_subterm (fn Free (n, _) => String.isPrefix "A0" n | _ => false)
          (Thm.prop_of th));
    val _ = List.app (fn th => Test.out ("  simp rule with A0: " ^ Test.shown \<^context> th)) rules;
    val _ = Test.check "I1: use_concept at hr18, its parameter named as that of r18.rs: no rule of rs"
      (null rules);
  \<close>
  show ?thesis ..
qed

text \<open>I2: facts that differ in the names of their schematic variables are of the same group; a
  more general fact does not cover its instances (zone E's Fable, 2026-12-26)\<close>

axiomatization foo18 :: "int \<Rightarrow> int monoid" where foo18_monoid: "monoid (foo18 k)"

ML \<open>
local
  val ctxt = \<^context>;
  fun bound_by ctxt b th = Concept_Import.import_facts [(SOME b, Position.none, th)] ctxt;
  fun renamed a b th =
    Drule.infer_instantiate ctxt [((a, 0), Thm.cterm_of ctxt (Var ((b, 0), \<^typ>\<open>int\<close>)))] th;
  fun show label bound = Test.out ("  " ^ label ^ ": " ^ commas (map #1 bound));
  val th_n =
    Concept_Fact.prove_proposition ctxt ("monoid (shifted n)", Position.none)
    |> Drule.export_without_context;
  val th_k = Drule.export_without_context @{thm foo18_monoid};
  val th_5 = @{thm foo18_monoid[of 5]};
  val n_bound = #1 (bound_by ctxt \<^binding>\<open>K\<close> th_n);
  val m_bound = #1 (bound_by ctxt \<^binding>\<open>K\<close> (renamed "n" "m" th_n));
  val (_, ctxt_k) = bound_by ctxt \<^binding>\<open>K1\<close> th_k;
  val j_bound = #1 (bound_by ctxt_k \<^binding>\<open>K2\<close> (renamed "k" "j" th_k));
  val five_bound = #1 (bound_by ctxt_k \<^binding>\<open>K2\<close> th_5);
  val (first_5, ctxt_5) = bound_by ctxt \<^binding>\<open>K1\<close> th_5;
  val k_bound = #1 (bound_by ctxt_5 \<^binding>\<open>K2\<close> th_k);
  val _ = show "shifted ?n" n_bound;
  val _ = show "shifted ?m" m_bound;
  val _ = show "foo18 ?j after foo18 ?k" j_bound;
  val _ = show "foo18 5 after foo18 ?k" five_bound;
  val _ = show "foo18 5" first_5;
  val _ = show "foo18 ?k after foo18 5" k_bound;
in
  val _ = Test.check "I2: at the site shifted, the fact with ?n and with ?m binds nothing"
    (null n_bound andalso null m_bound);
  val _ = Test.check "I2: a second call on foo18 ?j after foo18 ?k binds nothing" (null j_bound);
  val _ = Test.check "I2: foo18 ?k, then foo18 5: the second binds names" (not (null five_bound));
  val _ = Test.check "I2: foo18 5, then foo18 ?k: both bind names"
    (not (null first_5) andalso not (null k_bound));
end
\<close>

text \<open>I4: of_concept in the context of an instance takes the fact of the instance by its rule,
  not by the name of a fact, which a fact of the proof may shadow\<close>

concept_instance zn18: monoid
  where carrier = "UNIV :: nat set" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)
  by (auto simp: algebra_simps)

ML \<open>
(*the theorem that name[of_concept] gives in the context, or its error*)
fun of_concept_text ctxt name =
  (case
    Exn.result (fn () =>
      Attrib.eval_thms ctxt
        [(Facts.named name,
          [Attrib.check_src ctxt (Token.make_src ("of_concept", Position.none) [])])]) ()
   of
    Exn.Res [th] => Test.shown ctxt th
  | Exn.Res ths => string_of_int (length ths) ^ " theorems"
  | Exn.Exn exn => "error: " ^ XML.content_of (YXML.parse_body (Runtime.exn_message exn)));
\<close>

context zint
begin

ML \<open>
val i4_zint = of_concept_text \<^context> "monoid.r_one";
val i4_conj = of_concept_text \<^context> "conjI";
val _ = Test.out ("  in context zint: monoid.r_one " ^ i4_zint ^ "; conjI " ^ i4_conj);
val _ = Test.check "I4: in context zint, r_one[of_concept] gives the copy"
  (not (String.isPrefix "error" i4_zint));
\<close>

lemma True
proof -
  have zint_axiom: "True" by simp
  ML_val \<open>
    val r = of_concept_text \<^context> "monoid.r_one";
    val c = of_concept_text \<^context> "conjI";
    val _ = Test.out ("  after zint_axiom: True: monoid.r_one " ^ r ^ "; conjI " ^ c);
    val _ = Test.check "I4: in context zint after a fact zint_axiom: True, r_one[of_concept] as before"
      (r = i4_zint);
    val _ = Test.check "I4: there conjI[of_concept] as before" (c = i4_conj);
  \<close>
  show True ..
qed

lemma True
proof -
  have zint_axiom: "monoid zn18" sorry
  ML_val \<open>
    val r = of_concept_text \<^context> "monoid.r_one";
    val _ = Test.out ("  after zint_axiom: monoid zn18: monoid.r_one " ^ r);
    val _ =
      Test.check "I4: in context zint after a fact zint_axiom: monoid zn18, r_one[of_concept] as before"
        (r = i4_zint);
  \<close>
  show True ..
qed

end

context cnd
begin

ML \<open>
val i4_cnd = of_concept_text \<^context> "monoid.r_one";
val _ = Test.out ("  in context cnd: monoid.r_one " ^ i4_cnd);
val _ = Test.check "I4: in context cnd, an instance under a condition, r_one[of_concept] gives the copy"
  (not (String.isPrefix "error" i4_cnd));
\<close>

lemma True
proof -
  have cnd_axiom: "True" by simp
  ML_val \<open>
    val r = of_concept_text \<^context> "monoid.r_one";
    val _ = Test.out ("  after cnd_axiom: True: monoid.r_one " ^ r);
    val _ = Test.check "I4: in context cnd after a fact cnd_axiom: True, r_one[of_concept] as before"
      (r = i4_cnd);
  \<close>
  show True ..
qed

end

text \<open>H1: the premises that the import assumes in a proof are declared in its context.  A procedure
  of the selector Simpset proves its equation by Goal.prove from a concept fact that
  concept_fact finds; import_facts at a fact with a premise (zone E's P_H1.thy, case B2)\<close>

concept 'a kc18 = carrier :: "'a set"

consts tag18 :: "'a set \<Rightarrow> bool"

axiomatization vn18 :: "'a kc18 \<Rightarrow> nat" and h18 :: "nat \<Rightarrow> 'a kc18"
  where vn18_eq: "kc18 K \<Longrightarrow> vn18 K = 0"

lemma (in kc18) rk18 [simp]: "tag18 (kc18.carrier \<S>) = True"
  sorry

ML \<open>
(*where concept_fact closes the condition of vn18_eq, the equation, by Goal.prove*)
fun vn18_value ctxt ct =
  let
    val eq = HOLogic.mk_Trueprop (HOLogic.mk_eq (Thm.term_of ct, \<^term>\<open>0 :: nat\<close>));
    val args =
      {instantiate = false, conditions = false, max_distance = NONE, warn_goal_limit = false};
    fun tac context =
      HEADGOAL (resolve_tac context @{thms vn18_eq} THEN'
        Concept_Fact.concept_fact_tac args context);
  in
    (case SINGLE (tac ctxt) (Goal.init (Thm.cterm_of ctxt eq)) of
      NONE => NONE
    | SOME _ =>
        SOME (Goal.prove ctxt [] [] eq (fn {context, ...} => tac context) RS @{thm eq_reflection}))
  end;
\<close>

simproc_setup passive vn18_value ("vn18 K") = \<open>K vn18_value\<close>

setup \<open>
  Context.theory_map
    (Concept_Type.map_selector_simpset (Simplifier.add_proc \<^simproc>\<open>vn18_value\<close>))
\<close>

concept_instance cp18: "'a kc18" where carrier = "kc18.carrier M" (transparent)  if c: "kc18 M"
  for M :: "'a kc18"
  sorry

lemma True
proof -
  fix K :: "nat kc18"
  have f: "kc18 K \<Longrightarrow> kc18 (cp18 (h18 (vn18 K)))" sorry
  ML_val \<open>
    val result =
      Exn.result (fn () =>
        Concept_Import.import_facts [(NONE, Position.none, @{thm f})] \<^context>) ();
    val _ =
      Test.out ("  import_facts at f: " ^
        (case result of
          Exn.Res _ => "no error"
        | Exn.Exn exn => XML.content_of (YXML.parse_body (Runtime.exn_message exn))));
    val _ = Test.check "H1: import_facts at a fact with a premise, a procedure proving by Goal.prove"
      (case result of Exn.Res _ => true | Exn.Exn _ => false);
  \<close>
  show ?thesis ..
qed

text \<open>of_concept where the condition left stands under a wrapper: the premises of the fact are
  assumed as they stand (concept B1, 2026-12-26)\<close>

axiomatization qk18 :: "nat kc18 \<Rightarrow> bool" and qR18 qH18 :: "nat \<Rightarrow> bool" and qs18 :: "nat kc18"
    and qt18 :: "nat \<Rightarrow> nat kc18"
  where quse18: "kc18 S \<Longrightarrow> qk18 S"
    and qsI18: "(\<And>x. qH18 x \<Longrightarrow> kc18 (qt18 x)) \<Longrightarrow> kc18 qs18"
    and qtI18: "qR18 x \<Longrightarrow> kc18 (qt18 x)"

declare qsI18 [concept_intro!] and qtI18 [concept_intro!]

ML \<open>
local
  val ctxt = \<^context>;
  val src =
    Attrib.check_src ctxt
      (Token.make_src ("of_concept", Position.none) [Token.make_string ("kc18 qs18", Position.none)]);
  val result = Exn.result (fn () => Attrib.eval_thms ctxt [(Facts.named "quse18", [src])]) ();
  val _ =
    Test.out ("  quse18[of_concept \"kc18 qs18\"]: " ^
      (case result of
        Exn.Res ths => commas (map (Test.shown ctxt) ths)
      | Exn.Exn exn => XML.content_of (YXML.parse_body (Runtime.exn_message exn))));
in
  val _ = Test.check "of_concept under a wrapper: the copy, the condition left as its premise"
    (case result of
      Exn.Res [th] =>
        Test.shown ctxt th = "(\<And>x. qH18 x \<Longrightarrow> qR18 x) \<Longrightarrow> qk18 qs18"
    | _ => false);
end
\<close>

text \<open>of_concept and xOF at a proposition with a parameter that leaves a condition: the condition
  keeps its own parameter (concept B1, 2026-12-27)\<close>

axiomatization qm18 :: "(nat \<Rightarrow> nat) \<Rightarrow> nat kc18" and qQ18 :: "(nat \<Rightarrow> nat) \<Rightarrow> bool"
    and qU18 :: "nat \<Rightarrow> bool" and qg18 :: "nat \<Rightarrow> nat \<Rightarrow> nat" and qtag18 :: "nat kc18 \<Rightarrow> bool"
  where qmI18: "qQ18 g \<Longrightarrow> kc18 (qm18 g)"
    and qtg18: "kc18 M \<Longrightarrow> qtag18 M"

declare qmI18 [concept_intro!]

ML \<open>
local
  val ctxt = \<^context>;
  fun eval text =
    let
      val toks = Token.explode (Thy_Header.get_keywords' ctxt) Position.none text |> filter Token.is_proper;
      val refs = the (Scan.read Token.stopper Parse.thms1 toks);
    in Exn.result (fn () => Attrib.eval_thms ctxt refs) () end;
  fun probe text expected =
    let
      val result = eval text;
      val _ =
        Test.out ("  " ^ text ^ ": " ^
          (case result of
            Exn.Res ths => commas (map (Test.shown ctxt) ths)
          | Exn.Exn exn => XML.content_of (YXML.parse_body (Runtime.exn_message exn))));
    in
      Test.check ("a parameter that leaves a condition: " ^ text)
        (case result of Exn.Res [th] => Test.shown ctxt th = expected | _ => false)
    end;
  val prop = "\<And>j. qU18 j \<Longrightarrow> kc18 (qm18 (qg18 j))";
  val expected =
    "\<lbrakk>\<And>j. qU18 j \<Longrightarrow> qQ18 (qg18 j); qU18 ?j\<rbrakk> \<Longrightarrow> qtag18 (qm18 (qg18 ?j))";
in
  val _ = probe ("qtg18[of_concept \"" ^ prop ^ "\"]") expected;
  val _ = probe ("qtg18[xOF [[concept_fact \"" ^ prop ^ "\"]]]") expected;
  val _ =
    probe "qtg18[of_concept \"\<And>j. kc18 (qm18 (qg18 j))\"]"
      "(\<And>j. qQ18 (qg18 j)) \<Longrightarrow> qtag18 (qm18 (qg18 ?j))";
end
\<close>

text \<open>the case tags of a copy, by Rule_Attributes.keep_cases (design A 8): a pruned case leaves no
  tags that cannot be read; a rule with case names and no count, filled by a fact with a premise,
  keeps its cases on its case premises\<close>

axiomatization pa18 :: "'a \<Rightarrow> bool" and P18 :: "'a \<Rightarrow> 'b \<Rightarrow> bool"

lemma (in monoid) r1_18 [case_names "" no, concept_export]:
  "(pa18 x \<Longrightarrow> P) \<Longrightarrow> monoid.one \<S> \<in> monoid.carrier \<S> \<Longrightarrow> P"
  sorry

lemma two_cases18 [case_names yes no]:
  "monoid M \<Longrightarrow> monoid N \<Longrightarrow> (P18 M N \<Longrightarrow> R) \<Longrightarrow> (\<not> P18 M N \<Longrightarrow> R) \<Longrightarrow> R"
  sorry

lemma mz_if18: "A \<Longrightarrow> monoid zint"
  sorry

text \<open>a rule with case names, its concept premise second, without a count and with consumes 0:
  filled by xOF; as a note of the theory, in the note of wrap made at its view m and at zint
  (not the forms that come through monoid.sub).  Without a count the premises in front of pa18
  are consumed, as the methods read the rule, and a is on pa18; with consumes 0 the same, the
  count stored.  The note of pzn18 stores 1; the count is 1 in either order of filling\<close>

axiomatization Pu18 Pz18 :: "'a \<Rightarrow> 'b \<Rightarrow> bool"

lemma pu18 [case_names a]: "pa18 x \<Longrightarrow> monoid M \<Longrightarrow> P18 M x"
  sorry

lemma pz18 [consumes 0, case_names a]: "pa18 x \<Longrightarrow> monoid M \<Longrightarrow> P18 M x"
  sorry

lemma pun18 [case_names a, concept_export]: "pa18 x \<Longrightarrow> monoid M \<Longrightarrow> Pu18 M x"
  sorry

lemma pzn18 [consumes 0, case_names a, concept_export]:
  "pa18 x \<Longrightarrow> monoid M \<Longrightarrow> Pz18 M x"
  sorry

lemma pa0_18: "pa18 (0::nat)"
  sorry

ML \<open>
local
  val ctxt = \<^context>;
  (*the cases as Rule_Cases.concept_get reads them, each name with its premise*)
  fun cases th =
    let
      val {cases = infos, positions, own_consumes, ...} = Rule_Cases.concept_get ctxt th;
      val own = subtract (op =) positions (1 upto Thm.nprems_of th) |> drop own_consumes;
    in
      map_index (fn (j, ((name, _), _)) =>
        (name, if j < length own then SOME (Thm.prem_of th (nth own j)) else NONE)) infos
    end;
  fun cases_text th =
    (case Exn.result cases th of
      Exn.Res cs =>
        commas (map (fn (name, prem) =>
          quote name ^ " = " ^ (case prem of SOME t => Test.shown_term ctxt t | NONE => "none")) cs)
    | Exn.Exn exn => "error: " ^ XML.content_of (YXML.parse_body (Runtime.exn_message exn)));
  fun gets th = can Rule_Cases.get th andalso can (Rule_Cases.concept_get ctxt) th;
  (*the count as the methods read it (Rule_Cases.concept_get)*)
  fun read_count th = Option.map #consumes (try (Rule_Cases.concept_get ctxt) th);
  fun count_text th =
    string_of_int (Rule_Cases.get_consumes th) ^
      (if AList.defined (op =) (Thm.get_tags th) "consumes" then "" else " (none stored)") ^
      ", read " ^ (case read_count th of SOME k => string_of_int k | NONE => "error");
  val r1 = @{thm zint.r1_18};
  val filled = @{thm two_cases18[xOF mz_if18]};
  val _ = Test.out ("  zint.r1_18: " ^ Test.shown ctxt r1 ^ "; cases " ^ cases_text r1 ^
    "; consumes " ^ count_text r1);
  val _ = Test.out ("  two_cases18[xOF mz_if18]: " ^ Test.shown ctxt filled ^ "; cases " ^
    cases_text filled ^ "; consumes " ^ count_text filled);
  fun has c th = Term.exists_Const (fn (c', _) => Long_Name.base_name c' = c) (Thm.prop_of th);
  fun hosted c =
    (case
      filter (fn {rule, origin, ...} => is_some origin andalso has c rule andalso
        not (has "sub" rule)) (Test.notes ctxt "wrap")
     of
      [{rule, ...}] => SOME rule
    | notes =>
        (Test.out ("  notes of wrap with " ^ c ^ ": " ^ string_of_int (length notes)); NONE));
  (*the copy at zint by its name*)
  fun at_zint name = try (Proof_Context.get_thm ctxt) ("zint.monoid." ^ name);
  (*without a count: the premises in front of pa18 consumed, a on pa18*)
  fun front_consumed th =
    let
      val k =
        find_index (Term.exists_Const (fn (c, _) => Long_Name.base_name c = "pa18"))
          (Thm.prems_of th);
    in
      k >= 0 andalso read_count th = SOME k andalso
        (case Exn.result cases th of
          Exn.Res [("a", SOME t)] => t aconv nth (Thm.prems_of th) k
        | _ => false)
    end;
  val untagged =
    [("pu18[xOF _ mz_if18]", SOME @{thm pu18[xOF _ mz_if18]}),
     ("pun18 in the note of wrap", hosted "Pu18"),
     ("pun18 at zint", at_zint "pun18")];
  val zero =
    [("pz18[xOF _ mz_if18]", SOME @{thm pz18[xOF _ mz_if18]}),
     ("pzn18 in the note of wrap", hosted "Pz18"),
     ("pzn18 at zint", at_zint "pzn18")];
  val own_note =
    (case
      filter (fn {rule, origin, ...} => is_none origin andalso has "Pz18" rule)
        (Test.notes ctxt "monoid")
     of
      [{rule, ...}] => SOME rule
    | notes => (Test.out ("  own notes with Pz18: " ^ string_of_int (length notes)); NONE));
  val orders =
    [("pz18[xOF pa0_18 mz_if18]", @{thm pz18[xOF pa0_18 mz_if18]}),
     ("pz18[xOF _ mz_if18, xOF _ pa0_18]", @{thm pz18[xOF _ mz_if18, xOF _ pa0_18]})];
  val _ = (untagged @ zero @ [("pzn18, its own note", own_note)] @ map (apsnd SOME) orders)
    |> List.app (fn (label, th) =>
    Test.out ("  " ^ label ^ ": " ^
      (case th of
        SOME th => Test.shown ctxt th ^ "; cases " ^ cases_text th ^ "; consumes " ^ count_text th
      | NONE => "none")));
in
  val _ = Test.check "tags: zint.r1_18, its case no pruned, reads its cases" (gets r1);
  val _ = Test.check "tags: two_cases18[xOF mz_if18] has yes and no on its two case premises"
    (case Exn.result cases filled of
      Exn.Res [("yes", SOME t), ("no", SOME u)] =>
        forall (Term.exists_Const (fn (c, _) => Long_Name.base_name c = "P18")) [t, u]
    | _ => false);
  val _ = Test.check "tags: two_cases18[xOF mz_if18] consumes 2 (design A 8)"
    (Rule_Cases.get_consumes filled = 2);
  val _ = untagged |> List.app (fn (label, th) =>
    Test.check ("tags: " ^ label ^ ", no count: the premises in front of pa18 consumed, a on it")
      (case th of SOME th => front_consumed th | NONE => false));
  val _ = (untagged ~~ zero) |> List.app (fn ((_, u), (label, z)) =>
    Test.check ("tags: " ^ label ^ ", consumes 0: as without a count, the count stored")
      (case (u, z) of
        (SOME u, SOME z) =>
          front_consumed z andalso read_count z = read_count u andalso
            cases_text z = cases_text u andalso
            AList.lookup (op =) (Thm.get_tags z) "consumes" =
              Option.map string_of_int (read_count z)
      | _ => false));
  val _ = Test.check "tags: the note of pzn18 stores consumes 1"
    (case own_note of
      SOME rule => AList.lookup (op =) (Thm.get_tags rule) "consumes" = SOME "1"
    | NONE => false);
  val _ = Test.check "tags: pz18 filled in either order consumes 1"
    (forall (fn (_, th) => Rule_Cases.get_consumes th = 1 andalso read_count th = SOME 1) orders);
end
\<close>


section \<open>A deletion written later, where the import has declared nothing\<close>

text \<open>A site holds what it declares, and the copy of a note with inner attributes, so a deletion
  written later is handed only those (4.6 of CONCEPT_DESIGN_E_IMPORT.md).  At zint the marked
  ckm_mk gets no declaration, and at tui the dest tuD0 is on hold: a rule of the same statement
  that the user has declared there by hand stays.  The copy of cdm_simp, which zint declares,
  goes\<close>

consts ckm :: "'a \<Rightarrow> 'a"  cdm :: "'a \<Rightarrow> 'a"

lemma (in monoid) ckm_mk [concept_export]: "monoid.mult \<S> (ckm x) (monoid.one \<S>) = ckm x"
  sorry
lemma (in monoid) cdm_simp [simp]: "monoid.mult \<S> (cdm x) (monoid.one \<S>) = cdm x"
  sorry

lemmas ckm_zint = monoid.ckm_mk[of_concept "monoid zint"]
declare ckm_zint [simp]
lemmas d0 = tu.tuD0[of_concept "tu tui"]
declare d0 [intro]

ML \<open>
val _ = Test.check "by hand: ckm_zint a simp rule, d0 a classical rule; zint declares cdm_simp"
  (length (Test.simp_rules \<^context> "ckm ?x + 0") = 1 andalso
    member (op =) (Test.classical_rules \<^context> "tagv UNIV ?x ?x") "tagv UNIV ?x ?x" andalso
    Test.simp_copy \<^context> "zint" "cdm ?x + 0 = cdm ?x");
\<close>

declare (in monoid) ckm_mk [simp del]
declare (in monoid) cdm_simp [simp del]
declare (in tu) tuD0 [rule del]

ML \<open>
val _ = Test.check "a deletion written later leaves ckm_zint, declared by hand where zint declares nothing"
  (length (Test.simp_rules \<^context> "ckm ?x + 0") = 1);
val _ = Test.check "rule del written later leaves d0, declared by hand where tui has the dest on hold"
  (member (op =) (Test.classical_rules \<^context> "tagv UNIV ?x ?x") "tagv UNIV ?x ?x");
val _ = Test.check "a deletion written later deletes the copy that zint declares"
  (null (Test.simp_rules \<^context> "cdm ?x + 0"));
\<close>

ML \<open>Test.finish ()\<close>

end
