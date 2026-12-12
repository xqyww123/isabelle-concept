(* Two siblings that each declared a class under the option: both classes' locales are hidden. *)

theory Sib_Merge
  imports Sib_A Sib_B
begin

ML \<open>
local
  open Hiding_Test
  val ctxt = \<^context>
in
  val _ = check "both hidden"
    (not (has_fact ctxt "sib_a.sa_ax") andalso not (has_fact ctxt "sib_b.sb_ax") andalso
      has_fact ctxt "Sib_A.sib_a.sa_ax" andalso has_fact ctxt "Sib_B.sib_b.sb_ax" andalso
      not (has_locale ctxt "sib_a") andalso not (has_locale ctxt "sib_b"))
  val _ = check "the option is still on" (Config.get ctxt Locale.hide_class_locales)
end
\<close>

end
