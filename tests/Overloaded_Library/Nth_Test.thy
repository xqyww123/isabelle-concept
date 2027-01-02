theory Nth_Test
  imports Concept.Concept "HOL-Library.IArray" "HOL-Library.Stream"
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md): two parents
  without overloaded syntax share \<open>!!\<close> (2.5, test 5).  Both libraries import sessions of HOL
  alone, so they have no entry in the theory data of session \<open>Concept\<close>.  Every failed check fails
  the build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

consts third :: "bool \<Rightarrow> nat \<Rightarrow> bool"

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Nth_Test";
val sub = \<^const_name>\<open>IArray.sub\<close>;
val snth = \<^const_name>\<open>snth\<close>;
val third = \<^const_name>\<open>third\<close>;
val key = Concept_Notation.key_name
  [Concept_Notation.Term_Slot, Concept_Notation.Delimiter "!!", Concept_Notation.Term_Slot];
fun displaced thy cs =
  constants thy key = SOME (sort_strings cs, []) andalso
  own_infixes (Sign.syntax_of thy) key = 1 andalso
  forall (null o productions_of (Sign.syntax_of thy)) cs;
val examples =
 [("(a::'a iarray) !! n", "IArray.sub (a::'a iarray) n"),
  ("(s::'a stream) !! n", "snth (s::'a stream) n")];
val _ = check "displaced at the merge, with both constants"
  (displaced \<^theory> [sub, snth] andalso forall (reads \<^context>) examples);
(*2.8: both print through the symbol*)
val _ =
  [("a !! n", "IArray.sub (a::'a iarray) n"), ("s !! n", "snth (s::'a stream) n")]
  |> List.app (prints \<^context>);
(*2.3: a later notation joins*)
val (thy, ws) = run \<^theory> "notation third (infixl \<open>!!\<close> 100)";
val _ = check ("a later notation joins, got " ^ commas_quote ws)
  (null ws andalso displaced thy [sub, snth, third] andalso
   forall (reads (Proof_Context.init_global thy)) (("(P::bool) !! n", "third P n") :: examples));
\<close>

end
