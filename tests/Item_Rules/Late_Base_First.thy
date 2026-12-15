(*Reach through a row filed under the predicate concept (2 of the plan of part c): Lb, whose only
  concept premise is concept ?M, gives comm_monoid zb at monoid zb; L3, filed under comm_monoid,
  stores there the item of cmx, moved to cmy zsb.  Lb and L3 first, then monoid zb*)
theory Late_Base_First
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

consts Pb :: "'a \<Rightarrow> bool"
axiomatization zb :: "int monoid" and zsb :: "int semigroup" where
  Lb: "concept (M :: 'a monoid) \<Longrightarrow> Pb M \<Longrightarrow> comm_monoid M"
  and usb: "monoid.semigroup zb = zsb" and mzb: "monoid zb"
setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms usb}))\<close>
declare Lb [concept_intro]

declare L3 [concept_intro]
declare mzb [concept_intro]

ML \<open>
  val thy = \<^theory>;
  val _ = S1.pass thy (Late.has_from thy \<^context> "cmy zsb" @{thm L3})
    ["Late_Base_First", "cmy zsb", "from L3"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
