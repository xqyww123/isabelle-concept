(*The shapes of rule that concept_import_simp takes (33.6 of CONCEPT_DESIGN_B_REASONING.md): the
  left sides are those of the rewrite rules that the simplifier makes of a rule, so a rule that
  is no equation and a conditional one are followed too; a rule on a structure position, whose
  completion is at another key; one whose right side is a bare structure variable, of which
  nothing is stored; a place under a binder; a rule added in an open block; and one whose right
  side lacks a variable that a concept premise of the entry has, of which nothing is stored*)
theory Selector_Rule_Shapes
  imports Selector_Rule_World
begin

ML \<open>S1.start \<^theory>\<close>

text \<open>no equation: sfu_all is x \<in> sfu \<equiv> True\<close>

consts sfu :: "'a set"
lemma sfu_all: "x \<in> sfu" sorry
lemma n1 [concept_intro]: "sfm (sfp {x. x \<in> sfu \<and> x \<in> Pow A})" sorry

ML \<open>Selector_Rule.expect \<^theory> \<^theory> "no equation, before" "sfm (sfp {x. x \<in> Pow a})" false\<close>

declare sfu_all [concept_import_simp]

ML \<open>
local open Selector_Rule; val thy = \<^theory> in
  val _ =
    expect_completion thy thy "no equation" "sfm (sfp {x. x \<in> Pow ?A})"
      "sfm (sfp {x. x \<in> sfu \<and> x \<in> Pow ?A})";
  val _ = expect thy thy "no equation" "sfm (sfp {x. x \<in> Pow a})" true;
end
\<close>

text \<open>conditional: the premise of c1 gives the condition of sgd_eq; c2 has none, so its form is
  the old one\<close>

consts sgd :: "'a set \<Rightarrow> 'a set"
lemma sgd_eq: "Q A \<Longrightarrow> sgd A = A" sorry
lemma c1 [concept_intro]: "Q A \<Longrightarrow> sfg (sgp (sgd A))" sorry
lemma c2 [concept_intro]: "sfg (sgq (sgd A))" sorry

ML \<open>Selector_Rule.expect \<^theory> \<^theory> "conditional, before" "Q a \<Longrightarrow> sfg (sgp a)" false\<close>

declare sgd_eq [concept_import_simp]

ML \<open>
local open Selector_Rule; val thy = \<^theory> in
  val _ =
    expect_completion thy thy "conditional" "Q ?A \<Longrightarrow> sfg (sgp ?A)"
      "Q ?A \<Longrightarrow> sfg (sgp (sgd ?A))";
  val _ = expect thy thy "conditional" "Q a \<Longrightarrow> sfg (sgp a)" true;
  val _ = expect_entry thy thy "conditional, the condition not given" "sfg (sgq (sgd ?A))" true;
  val _ = expect_entry thy thy "conditional, the condition not given" "sfg (sgq ?A)" false;
end
\<close>

text \<open>on a structure position: the completion is at the key of sfq\<close>

consts sft :: "'a set set \<Rightarrow> 'a sfm"
lemma sft_eq: "sft X = sfq X" sorry
lemma t1 [concept_intro]: "sfm (sft (Pow A))" sorry

ML \<open>Selector_Rule.expect \<^theory> \<^theory> "a structure position, before" "sfm (sfq (Pow a))" false\<close>

declare sft_eq [concept_import_simp]

ML \<open>
local open Selector_Rule; val thy = \<^theory> in
  val _ =
    expect_completion thy thy "a structure position" "sfm (sfq (Pow ?A))" "sfm (sft (Pow ?A))";
  val _ = expect thy thy "a structure position" "sfm (sfq (Pow a))" true;
  val _ = expect thy thy "a structure position, as written" "sfm (sft (Pow a))" true;
end
\<close>

text \<open>a place under a binder, where the term that the left side gets has the bound variable\<close>

consts sfv :: "'a \<Rightarrow> 'a set" sfx :: "'a \<Rightarrow> 'a set"
lemma sfv_eq: "sfv y = sfx y" sorry
lemma b1 [concept_intro]: "sfm (sfp {x. \<exists>y. x = sfv y \<and> y \<in> A})" sorry

declare sfv_eq [concept_import_simp]

ML \<open>
local open Selector_Rule; val thy = \<^theory> in
  val _ =
    expect_completion thy thy "under a binder" "sfm (sfp {x. \<exists>y. x = sfx y \<and> y \<in> ?A})"
      "sfm (sfp {x. \<exists>y. x = sfv y \<and> y \<in> ?A})";
end
\<close>

text \<open>added in an open block: the entry of the theory is completed at once\<close>

consts sfb :: "'a set set \<Rightarrow> 'a sfm"
lemma b2 [concept_intro]: "sfm (sfb {x. x = A})" sorry

context
begin

lemma sfb_eq [concept_import_simp]: "sfb X = sfq X" sorry

ML \<open>
local open Selector_Rule; val thy = \<^theory> in
  val _ =
    expect_completion thy thy "in a block" "sfm (sfq {x. x = ?A})" "sfm (sfb {x. x = ?A})";
end
\<close>

end

ML \<open>
local open Selector_Rule; val thy = \<^theory> in
  val _ = expect thy thy "after the block" "sfm (sfq {x. x = a})" true;
end
\<close>

text \<open>a bare structure variable on the right: the form of w1 would be about any structure, so
  nothing is stored\<close>

consts sfw :: "'a sfm \<Rightarrow> 'a sfm"
lemma sfw_eq: "sfw M = M" sorry
lemma w1 [concept_intro]: "Q M \<Longrightarrow> sfm (sfw M)" sorry

ML \<open>val before_sfw_eq = \<^theory>\<close>

declare sfw_eq [concept_import_simp]

ML \<open>
  val _ =
    Selector_Rule.expect_added \<^theory> (before_sfw_eq, \<^theory>)
      "a bare structure variable on the right" [];
  val _ = Selector_Rule.expect_index \<^theory> \<^theory> "the shapes";
\<close>

text \<open>a right side without a variable that a concept premise of the entry has: the form of v1
  would leave it without value (33.1 of CONCEPT_DESIGN_B_REASONING.md), so nothing is stored\<close>

consts sfy :: "'b set \<Rightarrow> 'a set \<Rightarrow> 'a set"
lemma sfy_eq: "sfy B A = A" sorry
lemma v1 [concept_intro]: "sfg (sgq B) \<Longrightarrow> sfm (sfp {x. x \<in> Pow (sfy B A)})" sorry

ML \<open>val before_sfy_eq = \<^theory>\<close>

declare sfy_eq [concept_import_simp]

ML \<open>
  val _ =
    Selector_Rule.expect_added \<^theory> (before_sfy_eq, \<^theory>)
      "a right side without the variable of a concept premise" [];
  val _ =
    Selector_Rule.expect_entry \<^theory> \<^theory>
      "a right side without the variable of a concept premise, the entry as it was"
      "sfg (sgq ?B) \<Longrightarrow> sfm (sfp {x. x \<in> Pow (sfy ?B ?A)})" true;
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
