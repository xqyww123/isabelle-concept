theory Overloaded_Lib_A
  imports Concept.Concept
begin

text \<open>A library with one constant on \<open>$\<close>, at 90 (the \<open>A\<close> of the design's 2.5).\<close>

consts la :: "nat \<Rightarrow> nat \<Rightarrow> nat"

notation la (infixl \<open>$\<close> 90)

end
