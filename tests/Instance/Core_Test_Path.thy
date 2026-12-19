(*tests of instances in a theory whose naming has a path of its own*)
theory Core_Test_Path
  imports Core_Test3
begin

setup \<open>Sign.mandatory_path "alg"\<close>

section \<open>An instance in a concept\<close>

text \<open>Its constant and its facts are stored under the path of the naming, then under its
  binding.  Its context stores under the same prefix, and a short name finds the facts of the
  instance there.\<close>

concept_instance (in group) sub2: group
  where carrier = "H" (transparent)
    mult = "monoid.mult (group.monoid \<S>)" (transparent)
    one = "monoid.one (group.monoid \<S>)" (transparent)
    inv = "group.inv \<S>" (transparent)
  if closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult (group.monoid \<S>) x y \<in> H"
    and one_in: "monoid.one (group.monoid \<S>) \<in> H"
    and inv_in: "\<And>x. x \<in> H \<Longrightarrow> group.inv \<S> x \<in> H"
    and subset: "H \<subseteq> monoid.carrier (group.monoid \<S>)"
  for H :: "'a set"
  by (simp_all add: closed one_in inv_in subsetD[OF subset]
    monoid.assoc[OF group.monoid[OF group_axiom]] group.monoid[OF group_axiom]
    group.l_inv[OF group_axiom])

text \<open>The prefix that its declaration records for the lookup chain is that of its facts.  The
  instance is an import site; it binds its named copies without the path of the naming and
  records that prefix after it (CONCEPT_DESIGN_E_IMPORT.md 7.4).\<close>

ML \<open>
  val _ = \<^assert> (\<^const_name>\<open>alg.group.sub2\<close> = "Core_Test_Path.alg.group.sub2");
  val _ =
    \<^assert> (Concept_Package.recorded_prefixes \<^theory> \<^const_name>\<open>alg.group.sub2\<close> =
      ["Core_Test_Path.alg.group.sub2", "Core_Test_Path.group.sub2"]);
\<close>

context alg.group.sub2 begin
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm closed}, @{thm alg.group.sub2.closed}))\<close>
lemma host: "group \<S>" by concept_fact
definition core where "core = H"
end

lemma "concept (alg.group.sub2 G H) \<Longrightarrow> group G" by (rule alg.group.sub2.host)
lemma "alg.group.sub2.core H = H" by (rule alg.group.sub2.core_def)

ML \<open>
  val _ = \<^assert> (Thm.nprems_of @{thm alg.group.sub2.host} = 1);
  val _ = \<^assert> (\<^const_name>\<open>alg.group.sub2.core\<close> = "Core_Test_Path.alg.group.sub2.core");
\<close>


section \<open>A global instance outside any family\<close>

concept_instance pz: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  by (auto simp: algebra_simps)

context alg.pz begin
lemma whole: "group alg.pz" by (rule pz_axiom)
end

lemma "group alg.pz" by (rule alg.pz.whole)

text \<open>It is an instance by the name pz: the family pz cannot be declared.\<close>

ML \<open>
  val _ =
    \<^assert> (is_some (try (Concept_Instance.declare_family (Binding.name "px")) \<^theory>));
  val _ =
    \<^assert> (is_none (try (Concept_Instance.declare_family (Binding.name "pz")) \<^theory>));
\<close>


section \<open>The members of a family\<close>

text \<open>A member that defines no constant is opened from its fact, which is stored under the
  path of the naming too.\<close>

concept_family pa

concept_instance pa: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

concept_instance pa: comm_monoid
  by (auto simp: algebra_simps)

context alg.pa.monoid begin
lemma pm: "monoid alg.pa.monoid" by (rule monoid_axiom)
end

context pa.comm_monoid begin
lemma pc: "comm_monoid alg.pa.monoid" by (rule comm_monoid_axiom)
text \<open>The short name finds the lemma of the member that it continues.\<close>
ML \<open>val _ = \<^assert> (Thm.eq_thm_prop (@{thm pm}, @{thm alg.pa.monoid.pm}))\<close>
end

lemma "comm_monoid alg.pa.monoid" by (rule alg.pa.comm_monoid.pc)

end
