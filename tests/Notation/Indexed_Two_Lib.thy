theory Indexed_Two_Lib
  imports Main
begin

text \<open>A library in the style of HOL-Algebra whose constants have two indexed notations each: of
  the same shape (\<open>nmul\<close>), so that they share their rules, and of different shapes (\<open>kmul\<close>), so
  that only the infix's section rule is the infix's own.\<close>

record 'a nstruct = nmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

notation nmul (infixl \<open>\<oplus>\<index>\<close> 70)
notation nmul (infixr \<open>\<boxplus>\<index>\<close> 65)

record 'a kstruct = kmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

notation kmul (infixl \<open>\<circledast>\<index>\<close> 70)
notation kmul (\<open>\<lbrace>_ \<star>\<index> _\<rbrace>\<close>)

lemma "x \<oplus>\<^bsub>M\<^esub> y = nmul M x y" and "x \<boxplus>\<^bsub>M\<^esub> y = nmul M x y" and "(\<boxplus>\<^bsub>M\<^esub>) = nmul M"
  by simp_all

lemma "x \<circledast>\<^bsub>K\<^esub> y = kmul K x y" and "\<lbrace>x \<star>\<^bsub>K\<^esub> y\<rbrace> = kmul K x y"
  by simp_all

end
