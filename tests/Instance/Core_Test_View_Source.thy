(*tests of the sources of views with a qualifier recognised from others = t*)
theory Core_Test_View_Source
  imports Core_Test2
begin

text \<open>A ring whose major parent is the additive group, the multiplication a view with a
  qualifier; the same with a field of its own; and the ring of the plans, whose major parent is
  the multiplicative monoid, the additive group a view with a qualifier.\<close>

concept 'a ring = "'a comm_group" + mul: "'a monoid" where carrier = carrier
concept 'a pring = "'a comm_group" + mul: "'a monoid" where carrier = carrier + pt :: 'a
concept 'a ringm = "'a monoid" + add: "'a comm_group" where carrier = carrier

concept_instance int_r: ring
  where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"  inv = "uminus"
    mul.mult = "(*)"  mul.one = "1"
  by (auto simp: algebra_simps)

concept_instance int_pr: pring
  where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"  inv = "uminus"
    mul.mult = "(*)"  mul.one = "1"  pt = "0"
  by (auto simp: algebra_simps)

concept_instance int_rm: ringm
  where carrier = "UNIV :: int set"  mult = "(*)"  one = "1"
    add.mult = "(+)"  add.one = "0"  add.inv = "uminus"
  by (auto simp: algebra_simps)


section \<open>Recognised\<close>

text \<open>A leaf of the major chain changed: no node of it agrees, the view mul does; the user
  proves the additive group alone.\<close>

concept_instance r2: ring
  where mult = "\<lambda>x y. y + x"  others = int_r
  apply (tactic \<open>left (8, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

text \<open>The opposite ring: the additive group, a view, is taken from int_rm; the user proves the
  monoid of the multiplication alone, on a parameter too.\<close>

concept_instance rop: ringm
  where mult = "\<lambda>x y. y * x"  others = int_rm
  apply (tactic \<open>left (5, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

concept_instance rop2: ringm
  where mult = "\<lambda>x y. monoid.mult (ringm.monoid R) y x"  others = R
  if R: "'a ringm"
  apply (tactic \<open>left (5, 0) \<^context>\<close>)
  oops

text \<open>A field of its own changed: the source of the major chain is the group node, and the
  view mul is taken from int_pr; nothing is left, on a parameter too.  The view of the instance
  is then written as that of its source.\<close>

concept_instance r6: pring
  where pt = "1"  others = int_pr
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

lemma "pring.mul r6 = pring.mul int_pr" by simp

concept_instance r7: pring
  where pt = p  others = R
  if R: "'a pring"
  for p :: 'a
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

text \<open>The whole structure from a parameter of which only the two views are known: the source
  of the whole does not cover the view, which is taken from R.\<close>

concept_instance r5: ring = R
  if a: "comm_group (ring.comm_group R)" and m: "monoid (ring.mul R)"
  for R :: "'a ring"
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

text \<open>Beside a source of the major chain given by super.\<close>

concept_instance r11: ring
  where super = "ring.comm_group int_r"  others = int_r
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done


section \<open>Not recognised\<close>

text \<open>The view given whole by a clause: its source is that term.\<close>

concept_instance r3: ring
  where mult = "\<lambda>x y. y + x"  mul = "ring.mul int_r"  others = int_r
  apply (tactic \<open>left (8, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

text \<open>A leaf of the view changed.\<close>

concept_instance r4: ring
  where mul.mult = "\<lambda>x y. y * x"  others = int_r
  apply (tactic \<open>left (5, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

text \<open>Every leaf of the view written, the shared carrier too: others gave none of them, so the
  user proves the monoid of the view.\<close>

concept_instance r7w: pring
  where pt = p  carrier = "monoid.carrier (group.monoid (pring.comm_group R))"
    mul.mult = "monoid.mult (pring.mul R)"  mul.one = "monoid.one (pring.mul R)"  others = R
  if R: "'a pring"
  for p :: 'a
  apply (tactic \<open>left (5, 0) \<^context>\<close>)
  using R monoid.closed[of "pring.mul R"] monoid.assoc[of "pring.mul R"]
    monoid.unit[of "pring.mul R"]
  by auto

text \<open>The carrier that the view shares comes from G by super, not from int_r: not every leaf
  of the view agrees with ring.mul int_r.\<close>

concept_instance r11b: ring
  where super = G  others = int_r
  if G: "comm_group G"
  for G :: "int comm_group"
  apply (tactic \<open>left (5, 0) \<^context>\<close>)
  oops

text \<open>A view whose header gives one of its leaves a value (no q = t can be written for it
  either): the declaration is made, the view built leaf by leaf.\<close>

concept 'a uring = "'a comm_group" + mul: "'a monoid" where carrier = "UNIV"

concept_instance int_u: uring
  where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"  inv = "uminus"
    mul.mult = "(*)"  mul.one = "1"
  by (auto simp: algebra_simps)

concept_instance u2: uring
  where mult = "\<lambda>x y. y + x"  others = int_u
  apply (tactic \<open>left (13, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

end
