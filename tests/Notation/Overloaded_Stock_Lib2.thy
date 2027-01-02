theory Overloaded_Stock_Lib2
  imports Main
begin

text \<open>Another library without overloaded syntax, which does not see \<open>Overloaded_Stock_Lib\<close> and
  has one constant on its \<open>\<oplus>\<close>.\<close>

consts sq :: "nat \<Rightarrow> nat \<Rightarrow> nat"

notation sq (infixl \<open>\<oplus>\<close> 65)

end
