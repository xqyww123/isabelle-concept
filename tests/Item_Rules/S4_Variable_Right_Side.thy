(*Step 4 of the completion and 32.9 of CONCEPT_DESIGN_B_REASONING.md: an equation whose right side
  is a variable, here pmon.monoid (monoid.wp ?S) = ?S of the instance wp in the concept monoid,
  whose source is the host.  What it completes is not stored where the structure term becomes that
  variable (the rule bare: no key for it), and is stored where the variable stands under a
  constant (the rule under: under the key fx), where concept_fact proves the goal in simp form*)
theory S4_Variable_Right_Side
  imports S4_World
begin

ML \<open>S1.start \<^theory>\<close>

lemma bare [concept_intro]: "Pc P \<Longrightarrow> comm_monoid (pmon.monoid P)" sorry
lemma under [concept_intro]: "Pc P \<Longrightarrow> comm_monoid (fx (pmon.monoid P))" sorry

concept_instance (in monoid) wp: pmon where monoid = "\<S>" (transparent)  pt = "monoid.one \<S>" (transparent) sorry

ML \<open>
  val thy = \<^theory>;
  val _ = S1.pass thy (S4.has_conclusion thy \<^context> "comm_monoid (fx ?S)")
    ["Variable_Right_Side, under: stored under the key fx"];
  val _ = S1.pass thy (not (S4.has_conclusion thy \<^context> "comm_monoid ?S"))
    ["Variable_Right_Side, bare: not stored"];
  val _ = S1.expect \<^context> "Variable_Right_Side, bare, written (control)"
    "monoid M \<Longrightarrow> Pc (monoid.wp M) \<Longrightarrow> comm_monoid (pmon.monoid (monoid.wp M))" true;
  val _ = S1.expect \<^context> "Variable_Right_Side, bare, simp form"
    "monoid M \<Longrightarrow> Pc (monoid.wp M) \<Longrightarrow> comm_monoid M" false;
\<close>

ML \<open>S4.check \<^context> "Variable_Right_Side, under" \<^const_name>\<open>monoid.wp\<close>
  "monoid M \<Longrightarrow> Pc (monoid.wp M) \<Longrightarrow> comm_monoid (fx (pmon.monoid (monoid.wp M)))"
  "monoid M \<Longrightarrow> Pc (monoid.wp M) \<Longrightarrow> comm_monoid (fx M)"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
