theory Then_Test
  imports Then_Lib "HOL-Library.Monad_Syntax"
begin

text \<open>Overloaded syntax (ai-artifacts/overloaded_syntax_feature_2027-01-01/DESIGN.md): the
  production of a syntax constant that arrives at a displaced symbol stands beside it (2.3, test
  10): \<open>_thenM\<close> of \<open>Monad_Syntax\<close>, in both orders of the imports.  Every failed check fails the
  build.\<close>

ML_file "../thread_messages.ML"
ML_file "../overloaded_syntax_test.ML"

ML \<open>
open Overloaded_Syntax_Test;
val check = check "Then_Test";
val lib = Context.get_theory {long = false} \<^theory>;
val cs = [\<^const_name>\<open>ithen\<close>, \<^const_name>\<open>nthen\<close>];
val key = Concept_Notation.key_name
  [Concept_Notation.Term_Slot, Concept_Notation.Delimiter "\<then>", Concept_Notation.Term_Slot];
fun of_thenM (Syntax_Ext.XProd (_, _, c, _)) = c = "_thenM";
val imports = [lib "Then_Lib", lib "Monad_Syntax"];
val _ =
  [("this theory", \<^theory>), ("begun again", #1 (begin "Again" imports)),
   ("the other order", #1 (begin "Other" (rev imports)))]
  |> List.app (fn (name, thy) =>
    let val syn = Sign.syntax_of thy in
      check (name ^ ": the symbol stays displaced")
        (constants thy key = SOME (cs, []) andalso own_infixes syn key = 1 andalso
         forall (null o productions_of syn) cs);
      check (name ^ ": the production of _thenM stands beside it")
        (not (null (Syntax.get_xprods of_thenM syn)) andalso
         member (op =) (targets thy key) "_thenM")
    end);
(*without the two notations the production keeps the symbol as it is*)
val _ = check "in Monad_Syntax with Concept, nothing is displaced"
  (is_none (Concept_Notation.registration
    (#1 (begin "Alone" [lib "Concept", lib "Monad_Syntax"])) key));
\<close>

end
