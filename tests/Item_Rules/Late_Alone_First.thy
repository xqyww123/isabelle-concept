(*The late pass in the completion (4.2 of the plan of part c; 32.5 of
  CONCEPT_DESIGN_B_REASONING.md): L3 before zq.  The source equation of zq completes the item row
  cgu ?S \<Longrightarrow> comm_monoid (un (group.monoid ?S)) to cgu zq \<Longrightarrow> comm_monoid (un zm), which is stored
  alone, so its walk for L3 stores cmy zs*)
theory Late_Alone_First
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

declare L3 [concept_intro]

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

ML \<open>
  val thy = \<^theory>;
  val _ = S1.pass thy (Late.has_from thy \<^context> "cmy zs" @{thm L3})
    ["Alone_First", "cmy zs", "from L3"];
  (*test 6: the product carries the depth note of the walked row, so that the declaration that
    made that row does not complete it again*)
  val _ = S1.pass thy
    (exists (fn l => String.isSubstring "cmy zs |" l andalso
        String.isSubstring "walked instance zq" l) (Late.table thy))
    ["Alone_First", "cmx (un zm) \<Longrightarrow> cmy zs has the note of the walked row: walked instance zq"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
