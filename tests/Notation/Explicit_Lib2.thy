theory Explicit_Lib2
  imports Explicit_Test
begin

text \<open>A library with a concept that only adds an assumption to \<open>grp\<close>, and binds \<open>\<odot>\<close> to an
  operation of its own.  Explicit_Lib1 and Explicit_Lib2 do not import each other.\<close>

concept 'a ng = "'a grp" + assumes triv2: "True"

context ng
begin
definition nmult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" where "nmult x y = mon.mult (grp.mon \<S>) y x"
end

context ng
begin
definition pick :: "'b \<Rightarrow> 'b" where "pick y = (if mon.carrier (grp.mon \<S>) = {} then y else y)"
end

context ng
begin
definition center :: "'a set" where "center = mon.carrier (grp.mon \<S>)"
end

setup \<open>symbol \<^const_name>\<open>ng\<close> "nmult" (Infixl (Input.string "\<odot>", 70, Position.no_range))\<close>

context grp
begin
definition gm2 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" where "gm2 x y = y"
notation gm2 (infixl \<open>\<bowtie>\<close> 70)
end

context ng
begin
definition idf :: "'b \<Rightarrow> 'b" where "idf y = (if mon.carrier (grp.mon \<S>) \<noteq> {} then y else y)"
end

context grp
begin
definition bar :: "nat \<Rightarrow> 'b \<Rightarrow> 'b" where "bar n y = (if mon.carrier (grp.mon \<S>) = {} then y else y)"
definition foo :: "nat \<Rightarrow> nat" where "foo n = (if mon.carrier (grp.mon \<S>) = {} then n else n)"
end

text \<open>Before the merge, one meaning of \<open>pick\<^bsub>G\<^esub>\<close> (R2.4 dropped, its test 4).\<close>

ML \<open>
val ([_], ctxt) = Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn)] \<^context>;
val _ = check "Lib2: pick\<^bsub>G\<^esub> n" (reads ctxt "pick\<^bsub>G\<^esub> (n::nat)" "ng.pick G (n::nat)");
\<close>

end
