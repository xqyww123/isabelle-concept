(* hide_all on a theory with no locale still refuses new locales. *)

theory No_Locale_Test
  imports Pure
begin

setup \<open>Locale.hide_all\<close>

ML \<open>
  val _ =
    (Expression.add_locale_cmd (Binding.name "nl_loc") Binding.empty [] ([], []) [] \<^theory>;
      error "Check failed: locale not refused")
    handle ERROR msg =>
      if msg = "Locales are disabled and replaced by the concept command" then ()
      else error ("Check failed: " ^ msg)
\<close>

end
