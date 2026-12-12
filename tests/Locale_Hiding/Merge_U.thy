(* A theory hiding the locales, merged with a library theory that never did: the merge shows
   names again, and the theory hides them at its beginning; Multiset's own linorder target names
   are hidden too. *)

theory Merge_U
  imports Hide_All_Test "HOL-Library.Multiset"
begin

ML \<open>
local
  open Hiding_Test
  val ctxt = \<^context>
in
  val _ = check "Main's names stay hidden after the merge"
    (not (has_fact ctxt "monoid.left_neutral") andalso const_of ctxt "ord.max" = NONE andalso
      not (has_locale ctxt "monoid"))
  val _ = check "the library's target names are hidden"
    (not (has_fact ctxt "linorder.sorted_list_of_multiset_empty") andalso
      has_fact ctxt "Multiset.linorder.sorted_list_of_multiset_empty" andalso
      invisible ctxt Markup.factN "Multiset.linorder.sorted_list_of_multiset_empty")
  val _ = check "the library's type class side stays" (has_fact ctxt "sorted_list_of_multiset_empty")
  val _ = check "locale still refused"
    (fails_with disabled (fn () =>
      Expression.add_locale_cmd (Binding.name "u_loc") Binding.empty [] ([], []) [] \<^theory>))
end
\<close>

end
