theory Overloaded_Lib_B
  imports Concept.Concept
begin

text \<open>Another library with one constant on \<open>$\<close>, at 75 (the \<open>B\<close> of the design's 2.5).\<close>

consts lb :: "int \<Rightarrow> nat \<Rightarrow> int"

notation lb (infixl \<open>$\<close> 75)

end
