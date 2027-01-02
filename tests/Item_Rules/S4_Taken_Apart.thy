(*Step 4 of the completion and 32.4 of CONCEPT_DESIGN_B_REASONING.md: what the source equations of
  an instance complete of a theorem that is taken apart is stored alone, and what its rewrites
  complete of one is taken apart.  Both instances complete such a theorem to
  comm_group (group.sub (gq zm) zH), whose instance in the concept
  group gives the ambient group (gq zm) when it is taken apart: zs by its source equation, and
  taking apart gives none of its entries there; zw by its rewrite, and taking apart gives one*)
theory S4_Taken_Apart
  imports S4_World
begin

ML \<open>S1.start \<^theory>\<close>

consts gq :: "'a monoid \<Rightarrow> 'a group"  zH :: "int set"

lemma cg_s [concept_intro, extract_concepts]:
  "cg G \<Longrightarrow> comm_group (group.sub (gq (group.monoid G)) zH)" sorry
lemma pc_s [concept_intro]: "Pc M \<Longrightarrow> comm_group (group.sub (gq (fx M)) zH)" sorry

concept_instance zs: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

concept_instance zw: cg
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  rewrites f: "fx (group.monoid zw) = zm"
  sorry

ML \<open>
  val thy = \<^theory>;
  val completed = S1.prop \<^context> "comm_group (group.sub (gq zm) zH)";
  val ambient = S1.prop \<^context> "group (gq zm)";
  fun on c p = Logic.strip_imp_concl p aconv c;
  fun counts name =
    (length (filter (on completed) (S4.made_by_instance thy name)),
     length (filter (on ambient) (S4.given_by_instance thy name)));
  val (made_s, given_s) = counts \<^const_name>\<open>zs\<close>;
  val (made_w, given_w) = counts \<^const_name>\<open>zw\<close>;
  val _ = S1.pass thy (made_s > 0 andalso given_s = 0)
    ["Taken_Apart, the source equation of zs: stored alone",
     "completions " ^ string_of_int made_s, "given there " ^ string_of_int given_s];
  val _ = S1.pass thy (made_w > 0 andalso given_w > 0)
    ["Taken_Apart, the rewrite of zw: taken apart",
     "completions " ^ string_of_int made_w, "given there " ^ string_of_int given_w];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
