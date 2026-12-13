theory Short_Names_A
  imports Concept.Concept
begin

text \<open>The concepts of the tests of Short_Names_B, Short_Names_Side and Short_Names_C, declared in
  a theory of their own: monoid, and group with monoid as its major parent.\<close>

concept 'a monoid = carrier :: "'a set" + one :: 'a
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"

end
