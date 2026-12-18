(*A moment of step 1 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 1, and 32.1):
  the equation of the leaf carrier that the header of the concept ring2 maps (where carrier =
  carrier) completes the rule of the instance center in the concept group; the concept ring2 comes
  first and the instance center after it, so the rule of the instance center is completed when it
  is registered.  The goal in simp form is proved by concept_fact, and the goal as written by simp*)
theory S1_Leaf_Instance_Concept_First
  imports S1_World
begin

ML \<open>S1.start \<^theory>\<close>

concept 'a ring2 = "'a monoid" + add: "'a comm_group" where carrier = carrier

concept_instance (in group) center: comm_group
  where group = "group.sub \<S> {x \<in> carrier_struct.carrier (semigroup.carrier_struct (monoid.semigroup (group.monoid \<S>))). Pc x}" (transparent)
  if c: "Pc \<S>"
  sorry

ML \<open>S1.check \<^context> "Leaf_Instance Concept_First"
  "ring2 (r :: 'a ring2) \<Longrightarrow> Pc (ring2.add r) \<Longrightarrow> comm_monoid (group.monoid (group.center (ring2.add r)))"
  "ring2 (r :: 'a ring2) \<Longrightarrow> Pc (ring2.add r) \<Longrightarrow> comm_monoid (group.monoid (group.sub (ring2.add r) {x \<in> carrier_struct.carrier (semigroup.carrier_struct (monoid.semigroup (ring2.monoid r))). Pc x}))"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
