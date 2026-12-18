theory Stock_Lib
  imports Main
begin

text \<open>A library without concepts whose stock notation has the keys that \<open>Stock_Concept_Lib\<close>
  registers: \<open>\<otimes>\<close> with the priorities of the template, \<open>\<oplus>\<close> with the other associativity,
  \<open>\<odot>\<close> with another layout only, and an indexed \<open>\<circledast>\<close> with another priority.  A bundle
  declares the notation of \<open>smul\<close> again.\<close>

definition smul :: "nat \<Rightarrow> nat \<Rightarrow> nat" (infixl \<open>\<otimes>\<close> 70) where "smul m n = m * n"

bundle smul_syntax
begin
notation smul (infixl \<open>\<otimes>\<close> 70)
end

definition sadd :: "nat \<Rightarrow> nat \<Rightarrow> nat" (infixr \<open>\<oplus>\<close> 65) where "sadd m n = m + n"

definition spr :: "nat \<Rightarrow> nat \<Rightarrow> nat" (\<open>_ \<odot> _\<close> [70, 71] 70) where "spr m n = m"

record 'a ist = imul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

notation imul (infixl \<open>\<circledast>\<index>\<close> 65)

end
