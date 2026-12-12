theory Explicit_Lib1
  imports Explicit_Test
begin

text \<open>A library with a concept that only adds an assumption to \<open>grp\<close>, and binds \<open>\<odot>\<close> to an
  operation of its own.  Explicit_Lib1 and Explicit_Lib2 do not import each other.\<close>

concept 'a cg = "'a grp" + assumes triv1: "True"

context cg
begin
definition cmult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" where "cmult x y = mon.mult (grp.mon \<S>) y x"
end

context cg
begin
definition pick :: "'a \<Rightarrow> 'a" where "pick x = mon.mult (grp.mon \<S>) x x"
end

text \<open>The owner \<open>grp\<close> defines \<open>center\<close> here; \<open>ng\<close> defines its own in Explicit_Lib2.\<close>

context grp
begin
definition center :: "'a set" where "center = {x \<in> mon.carrier (grp.mon \<S>). True}"
end

setup \<open>symbol \<^const_name>\<open>cg\<close> "cmult" (Infixl (Input.string "\<odot>", 70, Position.no_range))\<close>

context grp
begin
definition gm1 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" where "gm1 x y = x"
notation gm1 (infixl \<open>\<bowtie>\<close> 70)
end

context cg
begin
definition idf :: "'b \<Rightarrow> 'b" where "idf y = (if mon.carrier (grp.mon \<S>) = {} then y else y)"
end

text \<open>A symbol bound again with its type variables named otherwise: one key, the newer entry
  supersedes (6.11).\<close>

context gact
begin
definition act' :: "'c \<Rightarrow> 'a \<Rightarrow> 'a" where "act' c x = x"
notation act' (infixl \<open>\<otimes>\<close> 70)
end

(*the notation command names the type variable 'b, as for act: bound again directly with 'z*)
setup \<open>fn thy =>
  Concept_Notation.declare_notation
    {concept = \<^const_name>\<open>gact\<close>, name = "act'",
     term = Const (\<^const_name>\<open>gact.act'\<close>, \<^typ>\<open>'z \<Rightarrow> 'a \<Rightarrow> 'a\<close>),
     mixfix = Infixl (Input.string "\<otimes>", 70, Position.no_range)} thy\<close>

ML \<open>
val _ = check "bound again with renamed type variables: one entry"
  ((Concept_Notation.table \<^theory> \<^const_name>\<open>gact\<close>
    |> filter (fn e => #concept e = \<^const_name>\<open>gact\<close> andalso Concept_Notation.is_symbol_key (#key e))
    |> map (#1 o dest_Const o head_of o #term)) =
   [\<^const_name>\<open>gact.act'\<close>]);
\<close>

text \<open>The owner \<open>grp\<close> gives \<open>bar\<close> a term here and another one, at a type that is no instance of
  this one, in Explicit_Lib2.\<close>

context grp
begin
definition bar :: "'b \<Rightarrow> nat \<Rightarrow> 'b" where "bar y n = (if mon.carrier (grp.mon \<S>) = {} then y else y)"
definition foo :: "'b \<Rightarrow> 'b" where "foo y = (if mon.carrier (grp.mon \<S>) = {} then y else y)"
end

text \<open>A concept declares again a name that it declared in an imported theory: the newer entry
  supersedes (6.11).\<close>

context grp
begin
definition pw :: "'a \<Rightarrow> nat \<Rightarrow> 'a" where "pw x n = (if n = 0 then x else gi x)"
end

text \<open>Before the merge, one meaning of \<open>pick\<^bsub>G\<^esub>\<close> (R2.4 dropped, its test 4).\<close>

ML \<open>
val ([_], ctxt) = Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a grp\<close>, NoSyn)] \<^context>;
val _ = check "Lib1: a name declared again in a later theory"
  (reads ctxt "pw\<^bsub>G\<^esub> x n" "Explicit_Lib1.grp.pw G x n");
val _ = check "Lib1: pick\<^bsub>G\<^esub> y" (reads ctxt "pick\<^bsub>G\<^esub> y" "cg.pick G y");
val _ = check "Lib1: pick\<^bsub>G\<^esub> n, Isabelle's own error"
  (case message (fn () => Syntax.read_term ctxt "pick\<^bsub>G\<^esub> (n::nat)") of
    SOME m => String.isPrefix "Type unification failed" m
  | NONE => false);
\<close>

end
