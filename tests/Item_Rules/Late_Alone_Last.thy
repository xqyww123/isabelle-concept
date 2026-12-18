(*The late pass at the registration of a rule (32.5 of CONCEPT_DESIGN_B_REASONING.md): L3
  after zq.  The completion cgu zq \<Longrightarrow> comm_monoid (un zm), stored alone, is walked for L3*)
theory Late_Alone_Last
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

declare L3 [concept_intro]

ML \<open>
  val thy = \<^theory>;
  val _ = S1.pass thy (Late.has_from thy \<^context> "cmy zs" @{thm L3})
    ["Alone_Last", "cmy zs", "from L3"];
  (*test 6: the product carries the depth note of the walked row, so that the declaration that
    made that row does not complete it again*)
  val _ = S1.pass thy
    (exists (fn l => String.isSubstring "cmy zs |" l andalso
        String.isSubstring "walked instance zq" l) (Late.table thy))
    ["Alone_Last", "cmx (un zm) \<Longrightarrow> cmy zs has the note of the walked row: walked instance zq"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
