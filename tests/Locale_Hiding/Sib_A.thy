(* One of two sibling theories that each declare a class under the option (Sib_Merge). *)

theory Sib_A
  imports Locale_Hiding_Base
begin

declare [[hide_class_locales]]

class sib_a = fixes sa :: "'a \<Rightarrow> 'a" assumes sa_ax: "sa x = sa x"

end
