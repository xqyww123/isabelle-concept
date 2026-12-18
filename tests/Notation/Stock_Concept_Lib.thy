theory Stock_Concept_Lib
  imports Concept.Concept
begin

text \<open>A concept library that gives \<open>\<otimes>\<close>, \<open>\<oplus>\<close>, \<open>\<odot>\<close> and \<open>\<circledast>\<close> templates without seeing
  \<open>Stock_Lib\<close>: no stock notation of these keys is in its grammar.\<close>

concept 'a sk = kmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<otimes>\<close> 70)
  + kadd :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<oplus>\<close> 65)
  + kpr :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<odot>\<close> 70)
  + kst :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<circledast>\<close> 70)
  + assumes sk_triv: "True"

end
