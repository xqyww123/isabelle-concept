(*A formed and reached item whose premise item was moved (CONCEPT_ITEM_RULES_PLAN.md 6, test 6
  of 13), with a conditional rewrite at its field: it is filed by its form alone.  What each check
  checks goes to items_side2_i1.out next to this theory*)
theory Items_Side2
  imports Items_Base
begin

text \<open>As in Items_Side (b): the gate refuses the nested item on the indexed field graded.comp
  (may_rewrite_at_head answers "may" at a field; the conditional rewrite egz3 there, whose condition
  never holds, does not decide it): comm_group (graded.comp (hold3.h (hinst3 G)) ?i), which is
  formed from the item as written, W = comm_group (graded.comp (hold3.h (hinst3 G)) ?i); the
  selector Simpset moves it to F = comm_group (graded.comp G ?i), which is app over u on the record
  G of its moved premise item: found reached, filed by its form F alone.  F (the row) and W (the
  expansion of the fact hold3 (hinst3 G)) are given once each.  Mutation: the item filed with its
  theorem as written: a row (F, W) more, W given twice.\<close>

concept 'a hold3 = h: "'a graded"

setup \<open>IT.inst "hinst3" ["'a"] "hold3" [("G", "'a graded")] [("h", "G")] ["graded G"]\<close>
setup \<open>IT.inst_facts "hinst3" [("hostg", "concept (hinst3 G) \<Longrightarrow> graded G")]
  "concept (hinst3 G) \<Longrightarrow> hold3 (hinst3 G)" "graded G \<Longrightarrow> hold3 (hinst3 G)"\<close>

axiomatization hgz3 :: "nat \<Rightarrow> 'a graded" and gz3 :: "nat \<Rightarrow> nat \<Rightarrow> 'a group"
  where egz3: "tp n \<Longrightarrow> graded.comp (hgz3 n) i = gz3 n i"

setup \<open>Context.theory_map
  (Concept_Reasoner.add_instance_equations
    {declaration = Concept_Reasoner.Instance "test: egz3", conditioned = true,
     rewrites = @{thms egz3}, pos = Position.none})\<close>

lemma
  fixes G :: "'a graded"
  assumes p: "hold3 (hinst3 G)"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_side2_i1.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms p} \<^context>;
    val listed = IT.given ctxt1 "comm_group";
    val _ = note ("(I1) hold3 (hinst3 G), comm_group, given: " ^ IT.show_list ctxt1 listed);
    val f = IT.times ctxt1 listed "comm_group (graded.comp G ?i)";
    val w = IT.times ctxt1 listed "comm_group (graded.comp (hold3.h (hinst3 G)) ?i)";
    val _ = note ("(I1) F given " ^ string_of_int f ^ " times, W " ^ string_of_int w ^ " times");
    val _ = check "(I1) graded G stored (the premise item moved)" (IT.has ctxt1 "graded G");
    val _ = check "(I1) the nested item not stored (found reached)"
      (not (IT.has ctxt1 "comm_group (graded.comp G ?i)") andalso
       not (IT.has ctxt1 "comm_group (graded.comp (hold3.h (hinst3 G)) ?i)"));
    val _ = check "(I1) F once, W once" (f = 1 andalso w = 1);
    val _ = check "(I1) F proved" (IT.proves ctxt1 "comm_group (graded.comp G j)");
    val _ = check "(I1) each offered proposition is that of its theorem" (IT.honest listed);
    val _ = finish ();
  \<close>
  show True ..
qed

end
