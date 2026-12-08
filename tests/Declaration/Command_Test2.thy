(*tests of the block of a concept in a theory that imports the theory of the concept*)
theory Command_Test2
  imports Command_Test
begin

text \<open>the first block of a concept of another theory: the facts that it has just stored are read
  by their short names, the rules of a function too\<close>
context pointed begin
lemma fresh: "pointed.pt \<S> \<in> monoid.carrier (pointed.monoid \<S>)"
  by (rule pt_in) (rule pointed_axiom)
lemma uses_fresh: "pointed.pt \<S> \<in> monoid.carrier (pointed.monoid \<S>)"
  by (rule fresh) (rule pointed_axiom)
fun pw2 :: "'a \<Rightarrow> nat \<Rightarrow> 'a" where
  "pw2 x 0 = monoid.one (pointed.monoid \<S>)"
| "pw2 x (Suc n) = monoid.mult (pointed.monoid \<S>) x (pw2 x n)"
lemma pw2_one:
  "pointed.pw2 \<S> x (Suc 0) = monoid.mult (pointed.monoid \<S>) x (monoid.one (pointed.monoid \<S>))"
  using pointed_axiom by (simp add: pw2.simps)

text \<open>a short name that the theory of the concept has too is the fact of this theory: there
  "again" says another equation, which this rule does not prove\<close>
lemma again: "pointed.pt \<S> = pointed.pt \<S>" by simp
lemma uses_again: "pointed.pt \<S> = pointed.pt \<S>"
  by (rule again) (rule pointed_axiom)
end

text \<open>the block opened again in the same theory\<close>
context pointed begin
lemma uses_again2: "pointed.pt \<S> = pointed.pt \<S>"
  by (rule again) (rule pointed_axiom)
text \<open>a fact of the theory of the concept is still read\<close>
lemma uses_short_names: "pointed.pt \<S> \<in> monoid.carrier (pointed.monoid \<S>)"
  by (rule short_names) (rule pointed_axiom)
end

end
