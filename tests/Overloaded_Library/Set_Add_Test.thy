theory Set_Add_Test
  imports Concept.Concept "HOL-Algebra.AbelCoset"
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md): an indexed
  constant shares a symbol (2.3, test 12).  \<open>AbelCoset\<close> takes \<open>Plus\<close> off \<open><+>\<close> and gives it to
  \<open>set_add\<close> with an index; the merge with \<open>Concept\<close>, whose parent is \<open>Main\<close>, brings the
  production of \<open>Plus\<close> back, as the earliest.  Every failed check fails the build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Set_Add_Test";
val thy = \<^theory>;
val ctxt = \<^context>;
val plus = \<^const_name>\<open>Sum_Type.Plus\<close>;
val set_add = \<^const_name>\<open>set_add\<close>;
val key = Concept_Notation.key_name
  [Concept_Notation.Term_Slot, Concept_Notation.Delimiter "<+>", Concept_Notation.Term_Slot];
val _ = check "Plus is an original constant, set_add an indexed one"
  (constants thy key = SOME ([plus], [set_add]));
val _ = check ("in force, got " ^ in_force thy key) (in_force thy key = "infixr \<open><+>\<close> 65");
val _ = check "no production of theirs"
  (forall (null o productions_of (Sign.syntax_of thy)) [plus, set_add] andalso
   own_infixes (Sign.syntax_of thy) key = 1);

(*the warning of the merge, given again by the same imports: other symbols of HOL-Algebra can have
  rows too; then the sentence for <+> alone*)
val lib = Context.get_theory {long = false} thy;
val (_, ws) = begin "Again" [lib "Concept", lib "AbelCoset"];
val _ = check ("the warning at the theory line, got " ^ commas_quote ws)
  (exists (fn line =>
      String.isSubstring "\"<+>\"" line andalso String.isSubstring "infixr \<open><+>\<close> 65" line andalso
      String.isSubstring "infixl \<open><+>\<index>\<close> 60" line andalso
      String.isSubstring "of theory \"HOL-Algebra.AbelCoset\"" line)
    (maps split_lines (mixfix_warnings ws)));
val reg = the (Concept_Notation.registration thy key);
val one =
  Concept_Notation.displaced_warning_text thy [(#key (#template reg), reg)]
    (productions_of (Sign.syntax_of (lib "AbelCoset")) set_add);
val _ = check ("the sentence for <+>, got " ^ the_default "(none)" one)
  (one = SOME
    ("The mixfix syntax of \"<+>\" is already specified as infixr \<open><+>\<close> 65, and the incompatible specification \"infixl \<open><+>\<index>\<close> 60\" of theory \"HOL-Algebra.AbelCoset\" is ignored" ^
      "\nPlease use the attribute \"notation_precedence\" to give \"<+>\" another precedence"));

val _ = check "with an index, by the type of the structure"
  (reads ctxt ("I <+>\<^bsub>(R::('a, 'm) ring_scheme)\<^esub> J", "set_add (R::('a, 'm) ring_scheme) I J"));
val _ = check "without one, Plus"
  (reads ctxt ("(A::'a set) <+> (B::'b set)", "Sum_Type.Plus (A::'a set) (B::'b set)"));
(*2.8, design D 2.11: both print as they are read*)
val _ =
  [("I <+>\<^bsub>R\<^esub> J", "set_add (R::('a, 'm) ring_scheme) I J"),
   ("A <+> B", "Sum_Type.Plus (A::'a set) (B::'b set)")]
  |> List.app (prints ctxt);
\<close>

text \<open>A constant of the library given a second notation, on a displaced symbol, prints in it, the
  newest (2.8, test 11).\<close>

ML \<open>
val ctxt = Proof_Context.init_global (theory thy "notation DirProd (infixr \<open>\<times>\<close> 80)");
val _ =
  [("G \<times> H", "DirProd (G::'a monoid) (H::'b monoid)"),
   ("A \<times> B", "Product_Type.Times (A::'a set) (B::'b set)")]
  |> List.app (prints ctxt);
\<close>

end
