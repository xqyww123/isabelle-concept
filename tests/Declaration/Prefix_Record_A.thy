theory Prefix_Record_A
  imports Concept.Concept
begin

text \<open>The concept of the test of Prefix_Record_C, declared in a theory of its own.\<close>

concept 'a prm = carrier :: "'a set"

end
