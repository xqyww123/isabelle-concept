(* Two branches that both hid the locales: the names stay hidden. *)

theory Merge_AB
  imports Branch_A Branch_B
begin

ML \<open>
local
  open Hiding_Test
  val ctxt = \<^context>
in
  val _ = check "hidden after the merge"
    (not (has_fact ctxt "monoid.left_neutral") andalso has_fact ctxt "Groups.monoid.left_neutral" andalso
      const_of ctxt "monoid" = NONE)
  val _ = check "locale still refused"
    (fails_with disabled (fn () =>
      Expression.add_locale_cmd (Binding.name "ab_loc") Binding.empty [] ([], []) [] \<^theory>))
end
\<close>

end
