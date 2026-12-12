(* The option hide_class_locales: each class declared after it hides its locale's names, its
   assumes, intro_of_class and what its body and later targets define; the type class side,
   instantiation and subclasses work; locale and experiment are not refused. *)

theory Class_Option_Test
  imports Locale_Hiding_Base
begin

declare [[hide_class_locales]]

class twice = fixes tw :: "'a \<Rightarrow> 'a" assumes tw_ff: "tw (tw x) = tw (tw x)"
begin

definition tw2 :: "'a \<Rightarrow> 'a" where "tw2 x = tw (tw x)"

ML \<open>
local
  open Hiding_Test
  val ctxt = \<^context>
in
  val _ = check "short names inside the body" (has_fact ctxt "twice.tw2_def")
  (*local facts are named local.*, so twice.tw_ff can only be the global fact*)
  val _ = check "the locale is hidden before the body opens"
    (not (has_fact ctxt "twice.tw_ff") andalso not (has_locale ctxt "twice") andalso
      const_of ctxt "class.twice" = NONE)
end
\<close>

end

context Class_Option_Test.twice
begin

definition tw3 :: "'a \<Rightarrow> 'a" where "tw3 x = tw2 x"

end

lemma (in Class_Option_Test.twice) tw_lemma: "tw2 x = tw (tw x)" by (simp add: tw2_def)

instantiation nat :: twice
begin
definition tw_nat_def: "tw = (id :: nat \<Rightarrow> nat)"
instance by standard simp
end

class twice2 = twice + assumes tw_id: "tw x = x"

locale plain_loc = fixes p :: nat

experiment
begin
lemma "True" by simp
end

ML \<open>
local
  open Hiding_Test
  val ctxt = \<^context>
  val T = "Class_Option_Test."
in
  val _ = check "the class's locale: only the full name"
    (not (has_locale ctxt "twice") andalso has_locale ctxt (T ^ "twice") andalso
      not (has_locale ctxt "twice2"))
  val _ = check "assumes, intro_of_class, the predicate: hidden"
    (not (has_fact ctxt "twice.tw_ff") andalso not (has_fact ctxt "twice.intro_of_class") andalso
      const_of ctxt "class.twice" = NONE)
  val _ = check "their full names read"
    (has_fact ctxt (T ^ "twice.tw_ff") andalso has_fact ctxt (T ^ "twice.intro_of_class") andalso
      const_of ctxt (T ^ "class.twice") = SOME (T ^ "class.twice"))
  val _ = check "the body and later targets: the locale side hidden"
    (const_of ctxt "twice.tw2" = NONE andalso const_of ctxt "twice.tw3" = NONE andalso
      not (has_fact ctxt "twice.tw_lemma") andalso has_fact ctxt (T ^ "twice.tw_lemma") andalso
      const_of ctxt (T ^ "twice.tw3") = SOME (T ^ "twice.tw3"))
  val _ = check "invisible"
    (invisible ctxt Markup.factN (T ^ "twice.tw_ff") andalso
      invisible ctxt Markup.factN (T ^ "twice.intro_of_class") andalso
      invisible ctxt Markup.constantN (T ^ "twice.tw2") andalso
      invisible ctxt Markup.localeN (T ^ "twice"))
  val _ = check "the type class side stays"
    (const_of ctxt "tw2" = SOME (T ^ "twice_class.tw2") andalso has_fact ctxt "tw_ff" andalso
      has_fact ctxt "tw_lemma" andalso has_fact ctxt "tw_id")
  val _ = check "a locale declared under the option alone is not hidden"
    (has_locale ctxt "plain_loc")
end
\<close>

end
