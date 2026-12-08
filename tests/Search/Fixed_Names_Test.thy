(*the names of the variables that a search fixes, and the cache (WITH_CONCEPT_CACHE_PLAN.md,
  the end of 4.14): one condition at two places with one key, where the names that the context
  has taken differ*)
theory Fixed_Names_Test
  imports Search_Cache_Test
begin

text \<open>The rule \<open>nk_at\<close> leaves \<open>?b\<close> in its condition.  With
  \<open>concept_fact_instantiate_rule_variables = false\<close> the closing fixes it and rewrites
  \<open>nR (b + ba)\<close> with commutativity, which reads the name that \<open>b\<close> got against \<open>ba\<close>.  The
  simplifier asks for \<open>cgrp (nk G ba)\<close> once at the top and once under \<open>\<forall>b\<close>, where the name
  \<open>b\<close> is taken.\<close>

axiomatization nk :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp" and nR :: "nat \<Rightarrow> bool"
    and nF :: "'a grp \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" and nG :: "nat \<Rightarrow> nat" and nQ :: "nat \<Rightarrow> bool"
  where nk_at: "nR (b + a) \<Longrightarrow> cgrp (nk G a)"
    and nF_eq: "cgrp (nk G a) \<Longrightarrow> nF G a y = nG y"
    and nQ_G: "nQ (nG y)"

declare nk_at [concept_intro]

ML \<open>
  (*the proposition as simp leaves it with these facts for nR, with the cache and without, and
    the searches that the cache did not give*)
  fun both_ways ctxt facts ct =
    let
      val ctxt' =
        ctxt |> Config.put Concept_Search.instantiate_rule_variables false
        |> Raw_Simplifier.add_simps (@{thms nF_eq nQ_G add.commute} @ facts);
      fun rewritten c = Thm.term_of (Thm.rhs_of (Simplifier.asm_full_rewrite c ct));
      val (with_it, made) = in_table rewritten ctxt';
    in {with_it = with_it, without = rewritten (without_cache ctxt'), made = made} end;
\<close>

text \<open>The fact for \<open>nR\<close> has \<open>ba\<close> on the right: the condition is closed as it stands, at
  both places, whatever the fixed variable is called.\<close>

lemma
  fixes G :: "'a grp" and ba c :: nat
  assumes s: "\<And>z. nR (z + ba)"
  shows True
proof -
  ML_val \<open>
    val {with_it, without, made} =
      both_ways \<^context> @{thms s} \<^cprop>\<open>nQ (nF G ba c) \<and> (\<forall>b. nQ (nF G ba b))\<close>;
    val _ = \<^assert> (with_it aconv without);
    val _ = \<^assert> (without aconv \<^prop>\<open>True\<close>);
    val _ = \<^assert> (made = 1);
  \<close>
  show ?thesis ..
qed

text \<open>The fact for \<open>nR\<close> has \<open>ba\<close> on the left: it closes the condition only where
  commutativity turns \<open>b + ba\<close> around, that is, where the fixed variable sorts after \<open>ba\<close>.
  It sorts before \<open>ba\<close> at both places, so the condition is closed at neither.  (Under a name
  that is a variant among the names taken it was closed under the binder only, where the name
  \<open>b\<close> is taken, and the record of the top gave the other result there.)\<close>

lemma
  fixes G :: "'a grp" and ba c :: nat
  assumes s: "\<And>z. nR (ba + z)"
  shows True
proof -
  ML_val \<open>
    val ct = \<^cprop>\<open>nQ (nF G ba c) \<and> (\<forall>b. nQ (nF G ba b))\<close>;
    val {with_it, without, made} = both_ways \<^context> @{thms s} ct;
    val _ = \<^assert> (with_it aconv without);
    val _ = \<^assert> (without aconv Thm.term_of ct);
    val _ = \<^assert> (made = 1);
  \<close>
  show ?thesis ..
qed

end
