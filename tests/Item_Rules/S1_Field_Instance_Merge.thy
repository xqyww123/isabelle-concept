(*A moment of step 1 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 1, and 32.1):
  the value of the field carrier that the header of the concept ring2 maps (where carrier =
  carrier) completes the rule of the instance center in the concept group; the concept ring2 and
  the instance center are in two parents, so the beginning of the theory completes the rule of the
  instance center (32.6).  The goal in simp form is proved by concept_fact, and the goal as
  written by simp*)
theory S1_Field_Instance_Merge
  imports S1_Field_Instance_Merge_A S1_Field_Instance_Merge_B
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>S1.check \<^context> "Field_Instance Merge"
  "ring2 (r :: 'a ring2) \<Longrightarrow> Pc (ring2.add r) \<Longrightarrow> comm_monoid (group.monoid (group.center (ring2.add r)))"
  "ring2 (r :: 'a ring2) \<Longrightarrow> Pc (ring2.add r) \<Longrightarrow> comm_monoid (group.monoid (group.sub (ring2.add r) {x \<in> carrier_struct.carrier (semigroup.carrier_struct (monoid.semigroup (ring2.monoid r))). Pc x}))"\<close>

ML \<open>S1.finish \<^theory>\<close>

end
