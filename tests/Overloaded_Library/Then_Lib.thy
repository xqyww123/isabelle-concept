theory Then_Lib
  imports Concept.Concept
begin

text \<open>A library whose \<open>\<then>\<close> two constants share, without seeing \<open>HOL-Library.Monad_Syntax\<close>.\<close>

consts
  nthen :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  ithen :: "int \<Rightarrow> int \<Rightarrow> int"

notation nthen (infixl \<open>\<then>\<close> 54)
notation ithen (infixl \<open>\<then>\<close> 54)

end
