(*the context of an instance opened again in a later theory*)
theory Core_Test_Context2
  imports Core_Test_Context
begin

text \<open>The short names of the facts stored in the context of an instance in an earlier theory
  are found when it is opened again, and so is that of a fact that its declaration stored in
  an earlier theory (Core_Test).\<close>

context group.sub begin
ML \<open>
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm host}, @{thm group.sub.host}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm whole}, @{thm group.sub.whole}));
  val _ = \<^assert> (Thm.eq_thm_prop (@{thm closed}, @{thm group.sub.closed}));
\<close>
lemma host3: "group \<S>" by concept_fact
end

lemma "concept (group.sub G H) \<Longrightarrow> group G" by (rule group.sub.host3)

text \<open>The fact of an instance in a concept declared in the theory before, by its short name in
  a block of the concept: the prefix of that theory is in the lookup chain of the block.\<close>

context tagged begin
ML \<open>\<^assert> (Thm.eq_thm_prop (Proof_Context.get_thm \<^context> "tinst", @{thm tagged.tinst}))\<close>
end

end
