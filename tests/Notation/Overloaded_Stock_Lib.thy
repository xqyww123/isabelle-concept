theory Overloaded_Stock_Lib
  imports Main
begin

text \<open>A library without overloaded syntax: a theory that imports HOL alone has none of the theory
  data of session \<open>Concept\<close>, whose functor gives an empty value there, so its record is not
  complete.  On \<open>\<otimes>\<close> three constants of different precedence, in this order, on \<open>\<oplus>\<close> one.\<close>

consts
  sh :: "bool \<Rightarrow> bool \<Rightarrow> bool"
  sf :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  sg :: "int \<Rightarrow> int \<Rightarrow> int"
  sp :: "int \<Rightarrow> int \<Rightarrow> int"

notation sh (infixl \<open>\<otimes>\<close> 60)
notation sf (infixl \<open>\<otimes>\<close> 70)
notation sg (infixl \<open>\<otimes>\<close> 65)
notation sp (infixl \<open>\<oplus>\<close> 65)

end
