(*test of Concept_Package.conjoined_concept_facts (concept A1, 2026-12-06): the concept facts
  that a premise has inside a conjunction, for the checks of concept C (rewrites) and of the
  header*)
theory Conjoined_Test
  imports Command_Test
begin

ML \<open>
local

val ctxt = \<^context>;
fun check label prem expected =
  let val found = Concept_Package.conjoined_concept_facts ctxt prem in
    if eq_list (op aconv) (found, expected) then ()
    else
      error ("conjoined_concept_facts, " ^ label ^ ": " ^
        commas (map (Syntax.string_of_term ctxt) found) ^
        "\nexpected: " ^ commas (map (Syntax.string_of_term ctxt) expected))
  end;

in

(*one concept fact beside another conjunct, as a proposition and as a formula*)
val _ = check "a declared concept's predicate" \<^prop>\<open>group G \<and> P\<close> [\<^term>\<open>group G\<close>];
val _ = check "a formula of bool" \<^term>\<open>P \<and> group G\<close> [\<^term>\<open>group G\<close>];
val _ = check "the predicate concept" \<^prop>\<open>concept (G :: 'a group) \<and> P\<close>
  [\<^term>\<open>concept (G :: 'a group)\<close>];
(*nested conjunctions are flattened; the facts come in their order*)
val _ =
  check "two, nested on both sides"
    \<^prop>\<open>(P \<and> group G) \<and> Q \<and> monoid (M :: 'b monoid)\<close>
    [\<^term>\<open>group G\<close>, \<^term>\<open>monoid (M :: 'b monoid)\<close>];
(*the allowed form, a premise that is no conjunction, and a conjunction without a concept fact*)
val _ = check "a premise that is wholly a concept fact" \<^prop>\<open>group G\<close> [];
val _ = check "no conjunction" \<^prop>\<open>P\<close> [];
val _ = check "no concept fact" \<^prop>\<open>x \<in> A \<and> y \<in> B\<close> [];
(*nothing under a quantifier, an implication or a negation is looked at*)
val _ = check "under a quantifier" \<^prop>\<open>\<forall>x. group (f x) \<and> P x\<close> [];
val _ = check "under an implication" \<^prop>\<open>P \<longrightarrow> group G \<and> Q\<close> [];
val _ = check "under a meta implication" \<^prop>\<open>P \<Longrightarrow> group G \<and> Q\<close> [];
val _ = check "under a meta quantifier" \<^prop>\<open>\<And>x. group (f x) \<and> P x\<close> [];
val _ = check "a negated conjunct" \<^prop>\<open>\<not> group G \<and> P\<close> [];
(*a conjunct under a quantifier is no concept fact, beside one that is*)
val _ =
  check "a conjunct with a quantifier beside a fact"
    \<^prop>\<open>(\<forall>x. group (f x)) \<and> monoid (M :: 'b monoid)\<close>
    [\<^term>\<open>monoid (M :: 'b monoid)\<close>];

end
\<close>

end
