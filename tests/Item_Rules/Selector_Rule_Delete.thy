(*Deletions (33.6, 32.8 of CONCEPT_DESIGN_B_REASONING.md).  A rule deleted from the selector Simpset
  is not followed: what is stored stays, and entries are formed without it from then on; added
  again, it is followed again.  And a concept_intro rule deleted: its entry takes what an added
  rule has completed of it along, unless another source keeps the entry, which then has that
  completion again*)
theory Selector_Rule_Delete
  imports Selector_Rule_World
begin

ML \<open>S1.start \<^theory>\<close>

text \<open>d1 is registered while Pow_iff is in, d2 after its deletion\<close>

lemma d1: "sfm (sfq {x. x \<in> Pow A})" sorry
lemma d2: "Q A \<Longrightarrow> sfm (sfq {x. x \<in> Pow (Pow A)})" sorry

declare r1 [concept_intro]
declare Pow_iff [concept_import_simp]
declare d1 [concept_intro]
declare Pow_iff [concept_import_simp del]
declare d2 [concept_intro]

ML \<open>
local open Selector_Rule; val thy = \<^theory> in
  val _ = note_entries thy thy;
  val _ =
    expect_completion thy thy "deleted: the completion stays" "sfm (sfp {x. x \<subseteq> ?A})"
      "sfm (sfp {x. x \<in> Pow ?A})";
  val _ = expect thy thy "deleted: the completion stays" "sfm (sfp {x. x \<subseteq> a})" true;
  val _ =
    expect_entry thy thy "deleted: registered while it was in" "sfm (sfq {x. x \<subseteq> ?A})" true;
  val _ =
    expect_entry thy thy "deleted: registered after it" "Q ?A \<Longrightarrow> sfm (sfq {x. x \<in> Pow (Pow ?A)})"
      true;
  val _ =
    expect_entry thy thy "deleted: registered after it" "Q ?A \<Longrightarrow> sfm (sfq {x. x \<subseteq> Pow ?A})" false;
  (*a goal written with the left side does not reach what was registered while the rule was in*)
  val _ = expect thy thy "deleted: the goal that d1 states" "sfm (sfq {x. x \<in> Pow a})" false;
  val _ = expect_index thy thy "deleted";
end
\<close>

declare Pow_iff [concept_import_simp]

ML \<open>
local open Selector_Rule; val thy = \<^theory> in
  val _ =
    expect_completion thy thy "added again: followed" "Q ?A \<Longrightarrow> sfm (sfq {x. x \<subseteq> Pow ?A})"
      "Q ?A \<Longrightarrow> sfm (sfq {x. x \<in> Pow (Pow ?A)})";
  val _ = expect thy thy "added again: the goal that d1 states" "sfm (sfq {x. x \<in> Pow a})" true;
  val _ = expect_index thy thy "added again";
end
\<close>

text \<open>r1 and r5 have one form before the addition: one entry with two sources\<close>

ML \<open>
local
  open Selector_Rule;
  val out = \<^theory>;
  val old = "sfm (sfp {x. x \<in> Pow ?A})";
  val new = "sfm (sfp {x. x \<subseteq> ?A})";
  val thy0 =
    begun "Selector_Rule_Two_Sources" [\<^theory>\<open>Selector_Rule_World\<close>]
    |> intro "r1" |> intro "r5" |> add "Pow_iff";
  val thy1 = intro_del "r1" thy0;
  val thy2 = intro_del "r5" thy1;
in
  val _ = expect_completion out thy0 "two sources" new old;
  val _ = note_entries out thy1;
  val _ = expect_entry out thy1 "r1 deleted, r5 keeps the entry" old true;
  val _ = expect_completion out thy1 "r1 deleted, r5 keeps the entry" new old;
  val _ = expect_index out thy1 "r1 deleted";
  val _ = expect_entry out thy2 "both deleted" old false;
  val _ = expect_entry out thy2 "both deleted" new false;
  val _ = expect_index out thy2 "both deleted";
end
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
