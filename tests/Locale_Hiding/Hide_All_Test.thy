(* Locale.hide_all on Main: only the full names stay, search does not find them, and nothing else
   is hidden; a target of a hidden locale hides its new names when it closes; print_locales,
   locale_deps; the commands that declare locales are refused. *)

theory Hide_All_Test
  imports Locale_Hiding_Base
begin

setup \<open>Locale.hide_all\<close>

ML \<open>
local
  open Hiding_Test
  val ctxt = \<^context>
  val thy = \<^theory>
  fun fact_name s = Facts.intern (Proof_Context.facts_of ctxt) s
  fun print_term s = Pretty.pure_string_of (Syntax.pretty_term ctxt (Syntax.read_term ctxt s))
in
  val _ = check "monoid no longer reads as the locale predicate" (const_of ctxt "monoid" = NONE)
  val _ = check "Groups.monoid reads" (const_of ctxt "Groups.monoid" = SOME "Groups.monoid")
  val _ = check "Groups.monoid prints as its full name" (print_term "Groups.monoid" = "Groups.monoid")
  val _ = check "ord.max hidden, its full name reads"
    (const_of ctxt "ord.max" = NONE andalso
      const_of ctxt "Orderings.ord.max" = SOME "Orderings.ord.max")
  val _ = check "short names of locale facts hidden"
    (not (exists (has_fact ctxt) ["monoid.left_neutral", "preorder.order_refl", "monoid_axioms.intro"]))
  val _ = check "full names of locale facts read"
    (forall (has_fact ctxt)
      ["Groups.monoid.left_neutral", "Orderings.preorder.order_refl", "Groups.monoid_axioms.intro"])
  val _ = check "locales: only the full name"
    (not (has_locale ctxt "monoid") andalso not (has_locale ctxt "order") andalso
      has_locale ctxt "Groups.monoid" andalso has_locale ctxt "Orderings.order")
  val _ = check "hidden names invisible on both sides"
    (invisible ctxt Markup.constantN "Groups.monoid" andalso
      invisible ctxt Markup.constantN "Orderings.ord.max" andalso
      invisible ctxt Markup.factN "Groups.monoid.left_neutral" andalso
      invisible ctxt Markup.localeN "Groups.monoid")

  (*nothing else*)
  val _ = check "the type class side stays"
    (const_of ctxt "max" = SOME "Orderings.ord_class.max" andalso has_fact ctxt "order_refl" andalso
      not (Search_Visibility.is_invisible (Context.Proof ctxt) Search_Visibility.Find
        (Markup.constantN, "Orderings.ord_class.max")))
  val _ = check "names shaped like locale names stay"
    (has_fact ctxt "finite.induct" andalso
      const_of ctxt "typerep.Typerep" = SOME "Typerep.typerep.Typerep")
  val _ = check "interpretation results stay readable and found"
    (forall (fn s => has_fact ctxt s andalso found ctxt (fact_name s))
      ["add.left_neutral", "sum.cong", "sum.comm_monoid_set_axioms", "add.monoid_axioms"])
  val _ = check "Sledgehammer keeps an interpretation result" (sledgehammer_has ctxt @{thm add.left_neutral})

  (*the search tools*)
  val _ = check "find_theorems drops the locale fact" (not (found ctxt "Groups.monoid.left_neutral"))
  val _ = check "find_consts drops the locale predicate" (not (const_found ctxt "Groups.monoid"))
  val _ = check "Sledgehammer drops the locale fact"
    (not (sledgehammer_has ctxt (Proof_Context.get_thm ctxt "Groups.monoid.left_neutral")))

  (*targets*)
  val _ = check "context order no longer opens the class"
    (not (can (Named_Target.init_cmd [] ("order", Position.none)) thy))
  val _ = check "context Orderings.order opens it"
    (can (Named_Target.init_cmd [] ("Orderings.order", Position.none)) thy)

  (*declaring locales*)
  val _ = check "locale refused"
    (fails_with disabled (fn () =>
      Expression.add_locale_cmd (Binding.name "hat_loc") Binding.empty [] ([], []) [] thy))
  val _ = check "experiment refused" (fails_with disabled (fn () => Experiment.experiment_cmd [] thy))
end
\<close>

text \<open>A target of a hidden locale: its new names keep their short names until it closes.\<close>

context Orderings.order
begin

definition hat_max :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" where "hat_max x y = max x y"

lemma hat_lemma: "hat_max x x = x" by (simp add: hat_max_def max_def)

typedecl hat_t

ML \<open>
  Hiding_Test.check "short names inside the target"
    (Hiding_Test.has_fact \<^context> "order.hat_lemma")
\<close>

text \<open>A switch to another target and back closes and reopens this one.\<close>

lemma (in Groups.monoid) hat_sw: "f z z = z" by (rule left_neutral)

definition hat_after :: "'a \<Rightarrow> 'a" where "hat_after x = x"

end

ML \<open>
local
  open Hiding_Test
  val ctxt = \<^context>
in
  val _ = check "after the target: the locale side hidden"
    (const_of ctxt "order.hat_max" = NONE andalso not (has_fact ctxt "order.hat_lemma") andalso
      not (has_type ctxt "order.hat_t"))
  val _ = check "after the target: full names read"
    (const_of ctxt "Hide_All_Test.order.hat_max" = SOME "Hide_All_Test.order.hat_max" andalso
      has_fact ctxt "Hide_All_Test.order.hat_lemma" andalso has_type ctxt "Hide_All_Test.order.hat_t")
  val _ = check "after the target: invisible"
    (invisible ctxt Markup.constantN "Hide_All_Test.order.hat_max" andalso
      invisible ctxt Markup.factN "Hide_All_Test.order.hat_lemma" andalso
      invisible ctxt Markup.type_nameN "Hide_All_Test.order.hat_t")
  val _ = check "the switch path: both targets' new names hidden"
    (not (has_fact ctxt "monoid.hat_sw") andalso has_fact ctxt "Hide_All_Test.monoid.hat_sw" andalso
      invisible ctxt Markup.factN "Hide_All_Test.monoid.hat_sw" andalso
      const_of ctxt "order.hat_after" = NONE andalso
      const_of ctxt "Hide_All_Test.order.hat_after" = SOME "Hide_All_Test.order.hat_after" andalso
      invisible ctxt Markup.constantN "Hide_All_Test.order.hat_after")
  val _ = check "after the target: the type class side stays"
    (const_of ctxt "hat_max" = SOME "Hide_All_Test.order_class.hat_max" andalso
      has_fact ctxt "hat_lemma")
end
\<close>

text \<open>A class and an interpretation still work; the class's own locale is not hidden (the option
  is off), its parent locale is.\<close>

class hat_c = order + fixes hat_op :: "'a \<Rightarrow> 'a"

definition hat_add :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "hat_add x y = x + y"

text \<open>A fresh instance: \<open>Groups.monoid (+) 0\<close> on \<open>nat\<close> is already registered, and an
  interpretation that adds nothing makes no facts.\<close>

interpretation hat_i: Groups.monoid hat_add "0::nat" by unfold_locales (auto simp: hat_add_def)

ML \<open>
local
  open Hiding_Test
  val ctxt = \<^context>
  val thy = \<^theory>
  val words = String.tokens Char.isSpace o Pretty.pure_string_of
  val nodes = Locale.pretty_locale_deps thy
in
  val _ = check "the interpretation's facts" (has_fact ctxt "hat_i.left_neutral")
  val _ = check "the new class's locale is not hidden" (has_locale ctxt "hat_c")
  val _ = check "print_locales leaves out the hidden ones"
    (not (member (op =) (words (Locale.pretty_locales thy false)) "Groups.monoid") andalso
      member (op =) (words (Locale.pretty_locales thy false)) "hat_c")
  val _ = check "print_locales! lists them"
    (member (op =) (words (Locale.pretty_locales thy true)) "Groups.monoid")
  val _ = check "locale_deps: no hidden node, hat_c without parent"
    (not (exists (fn {name, ...} => name = "Orderings.order") nodes) andalso
      exists (fn {name, parents, ...} => name = "Hide_All_Test.hat_c" andalso null parents) nodes)
end
\<close>

end
