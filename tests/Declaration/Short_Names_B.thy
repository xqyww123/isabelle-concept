theory Short_Names_B
  imports Short_Names_A "HOL-Eisbach.Eisbach"
begin

text \<open>A block of monoid that stores no theorem: only a bundle, a named_theorems, an attribute and
  an Eisbach method.  A block of group reads each of them by its short name, and the dynamic fact
  of the named_theorems: the prefix of a block is recorded where the block is opened, whatever it
  stores.\<close>

definition z0 :: nat where "z0 = 0"

context monoid begin
bundle b = z0_def [simp]
named_theorems nt
attribute_setup turned = \<open>Scan.succeed (Thm.rule_attribute [] (K (fn th => th RS sym)))\<close>
(*a body that names no fact: a fact named in it would reach the theory in the global form, with
  the premise monoid ?\<S>, and leave that premise as a subgoal where the method is used*)
method triv = simp
end

context group begin
lemma includes b shows "z0 = 0" by simp
lemma "z0 = 0"
proof -
  include b
  show ?thesis by simp
qed
lemma "0 = z0" by (rule z0_def [turned])
lemma [nt]: True by triv
lemma True apply triv done
ML_val \<open>\<^assert> (can (Proof_Context.get_thms \<^context>) "nt")\<close>
end

end
