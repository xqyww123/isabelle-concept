(* Three parents: a library theory that never hid, then two branches that hid the same locales.
   The first merge finds the hidden locales only on its right-hand side; the second merge brings
   no difference, so only what the first merge found keeps them to be hidden again. *)

theory Merge_Three
  imports "HOL-Library.Multiset" Branch_A Branch_B
begin

ML \<open>
local
  open Hiding_Test
  val ctxt = \<^context>
in
  val _ = check "hidden after the merges"
    (not (has_fact ctxt "monoid.left_neutral") andalso
      not (has_fact ctxt "linorder.sorted_list_of_multiset_empty") andalso
      has_fact ctxt "Multiset.linorder.sorted_list_of_multiset_empty")
  val _ = check "locale refused"
    (fails_with disabled (fn () =>
      Expression.add_locale_cmd (Binding.name "three_loc") Binding.empty [] ([], []) [] \<^theory>))
end
\<close>

end
