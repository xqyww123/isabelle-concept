(*test of the consumes of a copy of a header rule: it equals that of a copy of the same rule written
  as a lemma of the block, and counts the premises the site puts in front (concept E, 2026-12-23;
  wrong by one before contrib/concept 7f0cb6f)*)
theory Header_Consumes_Test
  imports Concept.Concept
begin

ML \<open>
structure HCTest =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "header_consumes_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);

fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

(*the fact of this name is one theorem, whose consumes is n*)
fun consumes ctxt name n =
  (case try (Proof_Context.get_thms ctxt) name of
    SOME [th] =>
      let val m = Rule_Cases.get_consumes th
      in out ("  " ^ name ^ ": consumes " ^ string_of_int m); m = n end
  | _ => (out ("  " ^ name ^ ": not one theorem"); false));

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("header_consumes_test: " ^ commas (rev (! failures))));

end
\<close>

concept 'a hr = carrier :: "'a set" + rel :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes c [consumes 1, case_names eq, concept_export]: "rel x y \<Longrightarrow> (x = y \<Longrightarrow> Q) \<Longrightarrow> Q"

lemma (in hr) d [consumes 1, case_names eq, concept_export]:
  "rel x y \<Longrightarrow> (x = y \<Longrightarrow> Q) \<Longrightarrow> Q"
  sorry


section \<open>A site with no premise in front\<close>

concept_instance hi: hr
  where carrier = "UNIV :: nat set" (transparent)  rel = "(=)" (transparent)
  sorry

ML \<open>
val _ = HCTest.check "hi: the copy of the header rule consumes its first premise"
  (HCTest.consumes \<^context> "hi.c" 1);
val _ = HCTest.check "hi: as the copy of the lemma of the block does"
  (HCTest.consumes \<^context> "hi.d" 1);
\<close>

text \<open>The fact is consumed by the first premise; the one case is named eq and has it\<close>

lemma assumes "a = (b::nat)" shows "b = a"
  using assms
proof (cases rule: hi.c)
  case eq
  then show ?thesis by simp
qed


section \<open>A site with a premise in front\<close>

concept_instance hj: hr
  where carrier = "UNIV :: nat set" (transparent)  rel = "(=)" (transparent)
  if p: "(2::nat) < 3"
  sorry

ML \<open>
val _ = HCTest.check "hj: the copy of the header rule also consumes the premise in front"
  (HCTest.consumes \<^context> "hj.c" 2);
val _ = HCTest.check "hj: as the copy of the lemma of the block does"
  (HCTest.consumes \<^context> "hj.d" 2);
val _ = HCTest.finish ();
\<close>

end
