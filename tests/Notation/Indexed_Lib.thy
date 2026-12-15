theory Indexed_Lib
  imports Main
begin

text \<open>A library in the style of HOL-Algebra: a structure as a record and an indexed notation.\<close>

record 'a mstruct = mmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

notation mmul (infixl \<open>\<odot>\<index>\<close> 70)

lemma "x \<odot>\<^bsub>M\<^esub> y = mmul M x y" ..

locale mloc = fixes M :: "'a mstruct" (structure)

text \<open>An indexed abbreviation, as HOL-Algebra's \<open>.\<noteq>\<close>.\<close>

abbreviation mtwice :: "('a, 'b) mstruct_scheme \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<oslash>\<index>\<close> 70)
  where "x \<oslash>\<^bsub>M\<^esub> y \<equiv> mmul M x (mmul M x y)"

text \<open>A symbol that both a constant and the field of another structure have.\<close>

consts pl :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<oplus>\<close> 65)

record 'a pstruct = padd :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

notation padd (infixl \<open>\<oplus>\<index>\<close> 65)

locale ploc = fixes P :: "'a pstruct" (structure)

end
