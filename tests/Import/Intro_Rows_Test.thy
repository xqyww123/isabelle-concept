(*test of the concept_intro rules written in a theory that are rows (5.3 of
  CONCEPT_E_IMPORT_PLAN.md, concept E, 2026-12-07)*)
theory Intro_Rows_Test
  imports Concept.Concept
begin

ML \<open>
structure ITest =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "intro_rows_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);

fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

fun shown ctxt th =
  XML.content_of (YXML.parse_body
    (Syntax.string_of_term (Config.put show_types false ctxt) (Thm.prop_of th)));

fun rows ctxt concept =
  let
    val thy = Proof_Context.theory_of ctxt;
    val rs = Concept_Import.rows_of thy (Sign.intern_const thy concept);
    val _ = out ("  rows of " ^ concept ^ ": " ^ string_of_int (length rs));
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

(*the safety of the entries of the intro table with this conclusion*)
fun safety_of ctxt text =
  let val goal = Syntax.read_prop ctxt text in
    Concept_Reasoner.entries_for ctxt goal
    |> filter (fn {rule, ...} => Thm.concl_of rule aconv goal) |> map #safety
  end;

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("intro_rows_test: " ^ commas (rev (! failures))));

end
\<close>

concept 'a m5 = carrier :: "'a set" + one :: 'a
concept 'a r5 = "'a m5" + zero :: 'a

consts units5 :: "'a m5 \<Rightarrow> 'a m5"
consts units5' :: "'a m5 \<Rightarrow> 'a m5"

concept_instance zm5: m5 where carrier = "UNIV :: int set"  one = "1" by -
concept_instance zr5: r5 where super = zm5  zero = "0" by -

ML_val \<open>
  val _ = ITest.check "before the rule: concept_fact does not prove the goal on the source"
    (not (ITest.provable \<^context> "m5 (units5 zm5)"));
  val _ = ITest.rows \<^context> "r5";
\<close>

text \<open>the shape: a part of the variable, the view of the major parent, inside the term\<close>

lemma units_r5 [concept_intro]: "r5 R \<Longrightarrow> m5 (units5 (r5.m5 R))"
  sorry

ML_val \<open>
  val rs = ITest.rows \<^context> "r5";
  val _ = ITest.check "a rule of the shape in the theory is a row of r5" (length rs = 1);
  val _ = ITest.check "zr5 has the copy: concept_fact proves the goal on the source"
    (ITest.provable \<^context> "m5 (units5 zm5)");
  val _ = ITest.check "the entry of the copy is Unsafe"
    (ITest.safety_of \<^context> "m5 (units5 zm5)" = [Concept_Reasoner.Unsafe]);
\<close>

text \<open>with "!": the copy is Safe_By_User\<close>

lemma units_r5' [concept_intro!]: "r5 R \<Longrightarrow> m5 (units5' (r5.m5 R))"
  sorry

ML_val \<open>
  val _ = ITest.check "with !: a row, and the entry of the copy is Safe_By_User"
    (length (ITest.rows \<^context> "r5") = 2 andalso
      ITest.safety_of \<^context> "m5 (units5' zm5)" = [Concept_Reasoner.Safe_By_User]);
\<close>

text \<open>not of the shape: the part is the whole structure term; the variable only under a
  constant that is not a field or a view\<close>

consts mk5 :: "'a r5 \<Rightarrow> 'a m5"

lemma whole_r5 [concept_intro]: "r5 R \<Longrightarrow> m5 (r5.m5 R)"
  sorry
lemma made_r5 [concept_intro]: "r5 R \<Longrightarrow> m5 (units5 (mk5 R))"
  sorry

ML_val \<open>
  val _ = ITest.check "the part as the whole term, the variable under another constant: no row"
    (length (ITest.rows \<^context> "r5") = 2);
\<close>

text \<open>an instance declared after the rule gets the copy\<close>

concept_instance zm6: m5 where carrier = "UNIV :: nat set"  one = "1" by -
concept_instance zr6: r5 where super = zm6  zero = "0" by -

ML_val \<open>
  val _ = ITest.check "a later instance gets the copy"
    (ITest.provable \<^context> "m5 (units5 zm6)");
\<close>

text \<open>a rule of the block is a row by the note alone, not again by the hook\<close>

lemma (in r5) units_in [concept_intro]: "m5 (units5' (units5 (r5.m5 \<S>)))"
  sorry

ML_val \<open>
  val _ = ITest.check "a rule of the block: one row, not two"
    (length (ITest.rows \<^context> "r5") = 3);
\<close>

text \<open>a deletion in the theory is a row, and deletes the copies\<close>

declare units_r5 [concept_intro del]

ML_val \<open>
  val rs = ITest.rows \<^context> "r5";
  val _ = ITest.check "the deletion is a row" (length rs = 4);
  val _ = ITest.check "the copies are deleted"
    (not (ITest.provable \<^context> "m5 (units5 zm5)") andalso
      not (ITest.provable \<^context> "m5 (units5 zm6)"));
  val _ = ITest.check "the other rule stays"
    (ITest.provable \<^context> "m5 (units5' zm5)");
\<close>

text \<open>an instance declared after the deletion does not get the copy\<close>

concept_instance zm7: m5 where carrier = "UNIV :: bool set"  one = "True" by -
concept_instance zr7: r5 where super = zm7  zero = "False" by -

ML_val \<open>
  val _ = ITest.check "after the deletion a new instance has no copy of the rule"
    (not (ITest.provable \<^context> "m5 (units5 zm7)") andalso
      ITest.provable \<^context> "m5 (units5' zm7)");
\<close>

text \<open>a deletion by a theorem that states the rule with other names of variables reaches the copies
  (the reasoner knows a rule by its canonical proposition); a theory-level deletion of a rule of
  the block (2026-12-07, review BC8)\<close>

lemma units_r5'_again: "r5 Q \<Longrightarrow> m5 (units5' (r5.m5 Q))"
  sorry

ML_val \<open>
  val _ = ITest.check "before: the copies of units_r5' and of units_in are there"
    (ITest.provable \<^context> "m5 (units5' zm5)" andalso
      ITest.provable \<^context> "m5 (units5' (units5 zm5))");
\<close>

declare units_r5'_again [concept_intro del]
declare r5.units_in [concept_intro del]

ML_val \<open>
  val _ = ITest.check "a deletion with other names of variables deletes the copies"
    (not (ITest.provable \<^context> "m5 (units5' zm5)"));
  val _ = ITest.check "a theory-level deletion of a rule of the block deletes its copies"
    (not (ITest.provable \<^context> "m5 (units5' (units5 zm5))"));
\<close>

text \<open>the case of the hook inside a completion (2026-12-07, review BC2): a user's rule has the
  proposition of a declared copy at a view; when the rule upstream is deleted, the view deletes its
  copy, the reasoner calls the hook for the user's rule, and the hook completes the theory again
  while the outer completion declares\<close>

consts u6 :: "'a m5 \<Rightarrow> 'a m5"

concept 'a h6 = carrier :: "'a set" + v: "'a m5" where carrier = carrier

lemma (in m5) up6 [concept_intro]: "m5 (u6 \<S>)"
  sorry

lemma user6 [concept_intro]: "h6 S \<Longrightarrow> m5 (u6 (h6.v S))"
  sorry

ML \<open>val h6_rows = length (ITest.rows \<^context> "h6")\<close>

declare (in m5) up6 [concept_intro del]

ML_val \<open>
  val _ = ITest.check "the upstream deletion with a user's rule of the same proposition: it completes"
    (length (ITest.rows \<^context> "h6") > h6_rows);
\<close>

ML_val \<open>ITest.finish ()\<close>

end
