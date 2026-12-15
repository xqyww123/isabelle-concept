(*Test 3 of the plan of part c: walked rows whose roads form items that they look at, which the
  theory has.  cgk zk, whose list has the item cg (gp zk), which the selector Simpset moves to
  cg zk2: the road forms it and looks at it, for cg reaches Lf; the theory has it, stored when
  cgk zk was taken apart, so the road does not follow it.  The older rule Lk, filed under cgk,
  runs on the road at cgk zk before Lf, which is filed under its ancestor cg; its road forms the
  four extra items cg (gq zk) to cg (gq4 zk), moved to cg zk5 to cg zk8, which the theory has as
  cgr zk \<Longrightarrow> cg zk5 and so on: its activation ends before Lf's new work is checked against the
  limit, which counts them if a road counts (the size of the chain bounds it by one less).  Pt zk3 \<Longrightarrow> cgk zk3 is the twin with
  premises: its road forms the item cgk zk3 \<Longrightarrow> cg zk4, which the theory has only with that
  premise.  Pb (zk9, ...) \<Longrightarrow> cgk zk9 and Pb (zk10, ...) \<Longrightarrow> cgk2 zk10 have a large premise, so that
  below them the count bounds Lf's chain before the size of its facts does; Lk runs at cgk zk9
  alone, and its road forms four items, moved to cg zk91 to cg zk94, which a road does not count.
  Each chain of Lf is on a structure of its own.  hc and the equation of FCS are recorded*)
theory Late_Road_A
  imports Late_FG_World
begin

ML \<open>S1.start \<^theory>\<close>

consts gp :: "'a group \<Rightarrow> 'a group" gq :: "'a group \<Rightarrow> 'a group"
  gq2 :: "'a group \<Rightarrow> 'a group" gq3 :: "'a group \<Rightarrow> 'a group" gq4 :: "'a group \<Rightarrow> 'a group"
  Pk :: "'a \<Rightarrow> bool" Pt :: "'a \<Rightarrow> bool" Pb :: "'a \<Rightarrow> bool"

concept 'a cgk = "'a cg" + assumes k: "cg (gp \<S>)"
concept 'a cgk2 = "'a cg" + assumes k2: "cg (gp \<S>)"
concept 'a cgr = "'a group" +
  assumes r: "cg (gq \<S>)" and r2: "cg (gq2 \<S>)" and r3: "cg (gq3 \<S>)" and r4: "cg (gq4 \<S>)"

axiomatization where Lk: "cgk G \<Longrightarrow> Pk G \<Longrightarrow> cgr G"
declare Lk [concept_intro]

axiomatization zk zk2 zk3 zk4 zk5 zk6 zk7 zk8 :: "int group" where
  gpk: "gp zk = zk2" and gqk: "gq zk = zk5" and gqk2: "gq2 zk = zk6" and gqk3: "gq3 zk = zk7"
  and gqk4: "gq4 zk = zk8" and cgk_zk: "cgk zk"
  and gpk3: "gp zk3 = zk4" and cgk_zk3: "Pt zk3 \<Longrightarrow> cgk zk3"

axiomatization zk9 zk91 zk92 zk93 zk94 zk10 :: "int group" where
  gq9: "gq zk9 = zk91" and gq92: "gq2 zk9 = zk92" and gq93: "gq3 zk9 = zk93"
  and gq94: "gq4 zk9 = zk94"
  and cgk_zk9: "Pb (zk9, zk9, zk9, zk9, zk9, zk9, zk9, zk9) \<Longrightarrow> cgk zk9"
  and cgk2_zk10: "Pb (zk10, zk10, zk10, zk10, zk10, zk10, zk10, zk10) \<Longrightarrow> cgk2 zk10"
setup \<open>Context.theory_map (Concept_Type.map_selector_simpset
  (Simplifier.add_simps @{thms gpk gqk gqk2 gqk3 gqk4 gpk3 gq9 gq92 gq93 gq94}))\<close>
declare cgk_zk [concept_intro] and cgk_zk3 [concept_intro]
declare cgk_zk9 [concept_intro] and cgk2_zk10 [concept_intro]

ML \<open>
  fun has s =
    let val p = S1.prop \<^context> s
    in exists (fn q => q aconv p) (Concept_Reasoner.theory_propositions \<^theory>) end;
  val _ = S1.pass \<^theory> (has "cg zk2") ["Road A", "the theory has cg zk2"];
  val _ = S1.pass \<^theory> (has "cgr zk \<Longrightarrow> cg zk5" andalso not (has "cg zk5"))
    ["Road A", "the theory has cgr zk \<Longrightarrow> cg zk5, and cg zk5 only so"];
  val _ = S1.pass \<^theory> (has "cgk zk3 \<Longrightarrow> cg zk4" andalso not (has "cg zk4"))
    ["Road A", "the theory has cgk zk3 \<Longrightarrow> cg zk4, and cg zk4 only so"];
\<close>

declare hc [concept_intro]
setup \<open>S1.feed (Concept_Reasoner.Concept_Definition "fc_eq") @{thms dfc}\<close>

ML \<open>S1.finish \<^theory>\<close>

end
