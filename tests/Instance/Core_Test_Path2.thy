(*tests of the context of an instance of a theory whose naming has a path of its own, opened in
  a later theory without that path*)
theory Core_Test_Path2
  imports Core_Test_Path
begin

text \<open>A short name finds the facts of the instance under the prefix of its declaration.  What
  is defined here is stored under the naming of this theory and the binding of the instance,
  as in the context of a locale.\<close>

context alg.group.sub2 begin
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm closed}, @{thm alg.group.sub2.closed}))\<close>
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm host}, @{thm alg.group.sub2.host}))\<close>
definition core2 where "core2 = H"
end

ML \<open>
  val _ = \<^assert> (\<^const_name>\<open>group.sub2.core2\<close> = "Core_Test_Path2.group.sub2.core2");
\<close>

context pa.comm_monoid begin
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm pc}, @{thm alg.pa.comm_monoid.pc}))\<close>
end

text \<open>The block of the host finds the facts of an instance in it by their short names here
  too: the declaration opened the block of group under the path of its theory, which recorded
  that prefix.\<close>

context group begin
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm sub2.closed}, @{thm alg.group.sub2.closed}))\<close>
end

end
