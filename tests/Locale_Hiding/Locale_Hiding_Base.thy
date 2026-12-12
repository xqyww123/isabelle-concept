(* The checks' helpers, and what the names read as before anything is hidden. *)

theory Locale_Hiding_Base
  imports Main
begin

ML \<open>
structure Hiding_Test =
struct

fun check msg b = if b then () else error ("Check failed: " ^ msg);

fun const_of ctxt s =
  (case try (Syntax.read_term ctxt) s of
    SOME (Const (c, _)) => SOME c
  | _ => NONE);
fun has_fact ctxt s = can (Proof_Context.get_thms ctxt) s;
fun has_type ctxt s = can (Proof_Context.read_type_name {proper = true, strict = true} ctxt) s;
fun has_locale ctxt s = can (Locale.check_global (Proof_Context.theory_of ctxt)) (s, Position.none);

fun invisible ctxt kind name =
  Search_Visibility.is_invisible (Context.Proof ctxt) Search_Visibility.Find (kind, name) andalso
  Search_Visibility.is_invisible (Context.Proof ctxt) Search_Visibility.Semantic (kind, name);

(*find_theorems, find_consts, Sledgehammer's candidate facts*)
fun found ctxt name = member (op =) (map (#1 o #1) (Find_Theorems.all_facts_of ctxt)) name;
fun const_found ctxt c =
  Find_Consts.pretty_consts ctxt [(true, Find_Consts.Name c)]
  |> Pretty.pure_string_of
  |> String.isSubstring (c ^ " ::");
fun sledgehammer_has ctxt th =
  Sledgehammer_Fact.all_facts ctxt true (Thy_Header.get_keywords' ctxt) [] []
    (Sledgehammer_Fact.clasimpset_rule_table_of ctxt)
  |> exists (fn (_, th') => Thm.eq_thm_prop (th, th'));

fun fails_with msg f = (f (); false) handle ERROR msg' => msg' = msg;
val disabled = "Locales are disabled and replaced by the concept command";

end
\<close>

ML \<open>
local
  open Hiding_Test
  val ctxt = \<^context>
in
  val _ = check "monoid is the locale predicate" (const_of ctxt "monoid" = SOME "Groups.monoid")
  val _ = check "ord.max" (const_of ctxt "ord.max" = SOME "Orderings.ord.max")
  val _ = check "short names of locale facts"
    (forall (has_fact ctxt) ["monoid.left_neutral", "preorder.order_refl", "monoid_axioms.intro"])
  val _ = check "short locale names" (forall (has_locale ctxt) ["monoid", "order"])
  val _ = check "nothing invisible"
    (not (Search_Visibility.any_invisible (Context.Proof ctxt) Search_Visibility.Find))
  val _ = check "find_theorems has the locale fact" (found ctxt "Groups.monoid.left_neutral")
  val _ = check "find_consts has the locale predicate" (const_found ctxt "Groups.monoid")
end
\<close>

end
