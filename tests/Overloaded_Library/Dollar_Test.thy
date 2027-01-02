theory Dollar_Test
  imports Concept.Concept "HOL-Analysis.Finite_Cartesian_Product"
    "HOL-Computational_Algebra.Formal_Power_Series"
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md): \<open>$\<close> of
  \<open>vec_nth\<close> at 90 and of \<open>fps_nth\<close> at 75 (2.3 and 2.4, test 4).  Every failed check fails the
  build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Dollar_Test";
val dollar = "_infix_dollar";
val vec_nth = \<^const_name>\<open>vec_nth\<close>;
val fps_nth = \<^const_name>\<open>fps_nth\<close>;
val _ = check "one constant before the bundle"
  (targets \<^theory> dollar = [vec_nth] andalso
   is_none (Concept_Notation.registration \<^theory> dollar));
(*the warning on the command*)
val (_, ws) = run \<^theory> "unbundle fps_syntax";
val _ = check ("the warning, got " ^ commas_quote ws)
  (ws =
    ["The mixfix syntax of \"$\" is already specified as infixl \<open>$\<close> 90 by \"vec_nth\", and the incompatible specification \"infixl \<open>$\<close> 75\" in the notation of \"fps_nth\" is ignored" ^
      "\nPlease use the attribute \"notation_precedence\" to give \"$\" another precedence"]);
\<close>

unbundle fps_syntax

ML \<open>
val thy = \<^theory>;
val ctxt = \<^context>;
val _ = check "$ is displaced, with 90 in force"
  (constants thy dollar = SOME (sort_strings [vec_nth, fps_nth], []) andalso
   in_force thy dollar = "infixl \<open>$\<close> 90" andalso own_infixes (Sign.syntax_of thy) dollar = 1 andalso
   forall (null o productions_of (Sign.syntax_of thy)) [vec_nth, fps_nth]);
val _ = check "f $ n ^ 2"
  (reads ctxt ("(f::'a::comm_ring_1 fps) $ n ^ 2", "(fps_nth (f::'a::comm_ring_1 fps) n) ^ 2"));
val _ = check "f $ (n ^ 2)"
  (reads ctxt ("(f::'a::comm_ring_1 fps) $ (n ^ 2)", "fps_nth (f::'a::comm_ring_1 fps) (n ^ 2)"));
val _ = check "v $ i"
  (reads ctxt ("(v::('a, 'n::finite) vec) $ i", "vec_nth (v::('a, 'n::finite) vec) i"));
(*2.8: both print through the symbol*)
val _ =
  [("v $ i", "vec_nth (v::('a, 'n::finite) vec) i"),
   ("f $ n ^ k", "(fps_nth (f::'a::comm_ring_1 fps) n) ^ k"),
   ("f $ (n ^ k)", "fps_nth (f::'a::comm_ring_1 fps) (n ^ k)")]
  |> List.app (prints ctxt);
\<close>

end
