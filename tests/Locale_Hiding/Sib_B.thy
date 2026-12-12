(* One of two sibling theories that each declare a class under the option (Sib_Merge). *)

theory Sib_B
  imports Locale_Hiding_Base
begin

declare [[hide_class_locales]]

class sib_b = fixes sb :: "'a \<Rightarrow> 'a" assumes sb_ax: "sb x = sb x"

end
