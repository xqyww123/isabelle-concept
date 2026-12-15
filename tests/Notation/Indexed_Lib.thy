theory Indexed_Lib
  imports Main
begin

text \<open>A library in the style of HOL-Algebra: a structure as a record and an indexed notation.\<close>

record 'a mstruct = mmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

notation mmul (infixl \<open>\<odot>\<index>\<close> 70)

lemma "x \<odot>\<^bsub>M\<^esub> y = mmul M x y" ..

locale mloc = fixes M :: "'a mstruct" (structure)

end
