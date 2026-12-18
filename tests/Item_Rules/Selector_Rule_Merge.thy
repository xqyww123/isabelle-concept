(*The beginning of a theory whose parents differ in a rule of the selector Simpset (33.6 and 32.6
  of CONCEPT_DESIGN_B_REASONING.md): a rule that the user has added in one parent is followed at
  the entries of the other; one that both have added is not followed again; one that one parent
  has deleted comes back, and is followed as an addition; a fixed rule that comes back is not,
  until the theory adds it itself*)
theory Selector_Rule_Merge
  imports Selector_Rule_World
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>
local
  open Selector_Rule;
  val out = \<^theory>;
  val world = \<^theory>\<open>Selector_Rule_World\<close>;
  val g1 = "sfg (sgp a)";
  val old = "sfm (sfp {x. x \<in> Pow ?A})";
  val new = "sfm (sfp {x. x \<subseteq> ?A})";
  val pow = add "Pow_iff";

  (*in one parent: the other has r1, and the first r2, registered after the addition, whose
    premise only the completion of r1 meets literally*)
  val rule = S1.child "Selector_Rule_One_A" [world] (pow #> intro "r2");
  val entry_old = S1.child "Selector_Rule_One_B" [world] (intro "r1");
  val _ =
    [("in one parent", begun "Selector_Rule_One_AB" [rule, entry_old]),
     ("in one parent, the other way round", begun "Selector_Rule_One_BA" [entry_old, rule])]
    |> List.app (fn (label, thy) =>
     (S1.note out ("-- " ^ label);
      note_entries out thy;
      expect_completion out thy label new old;
      expect out thy label g1 true;
      expect_index out thy label));

  (*in both: each has completed its own entries, and the merge makes nothing*)
  val both_a = S1.child "Selector_Rule_Both_A" [world] (intro "r1" #> pow);
  val both_b = S1.child "Selector_Rule_Both_B" [world] (intro "r4" #> pow #> intro "r2");
  val both = begun "Selector_Rule_Both" [both_a, both_b];
  val entries = R.theory_propositions;
  val _ = S1.note out "-- in both parents";
  val _ = note_entries out both;
  val _ =
    S1.pass out (subset (op aconv) (entries both, entries both_a @ entries both_b))
      ["in both parents", "the merge makes no entry"];
  val _ = expect_completion out both "in both parents" new old;
  val _ = expect out both "in both parents" g1 true;

  (*deleted in one: r1 is registered there without the rule*)
  val added = S1.child "Selector_Rule_Added" [world] pow;
  val deleted = S1.child "Selector_Rule_Deleted" [added] (del "Pow_iff" #> intro "r1");
  val kept = S1.child "Selector_Rule_Kept" [added] (intro "r2");
  val back = begun "Selector_Rule_Back" [deleted, kept];
  val _ = S1.note out "-- deleted in one parent";
  val _ = note_entries out back;
  val _ = expect_entry out deleted "the parent that deleted it" new false;
  val _ = expect_completion out back "deleted in one parent" new old;
  val _ = expect out back "deleted in one parent" g1 true;
  val _ = expect_index out back "deleted in one parent";

  (*deleted in both: it does not come back*)
  val deleted' = S1.child "Selector_Rule_Deleted_Too" [added] (del "Pow_iff" #> intro "r3");
  val gone = begun "Selector_Rule_Gone" [deleted, deleted'];
  val _ = expect_entry out gone "deleted in both parents" old true;
  val _ = expect_entry out gone "deleted in both parents" new false;

  (*a fixed rule deleted in one: r5 is stored there as it is written.  UNIV_I leaves the
    simpset of that theory too, else r5 would have the old form as its simplified shape; the
    merge brings it back into the simpset as well, so it leaves again before r5 is registered
    in the merged theory*)
  val written = "sfm (sfp {x. x \<in> UNIV \<and> x \<in> Pow ?A})";
  val fixed =
    S1.child "Selector_Rule_Fixed_Deleted" [world]
      (del "UNIV_I" #> declared "simp del" "UNIV_I" #> intro "r5");
  val other = S1.child "Selector_Rule_Other" [world] (intro "r3");
  val fixed_back = begun "Selector_Rule_Fixed_Back" [fixed, other];
  val _ = S1.note out "-- a fixed rule deleted in one parent";
  val _ = expect_entry out fixed_back "a fixed rule that comes back" written true;
  val _ = expect_entry out fixed_back "a fixed rule that comes back is not followed" old false;
  val _ =
    expect_entry out ((declared "simp del" "UNIV_I" #> intro "r5") fixed_back)
      "a fixed rule that comes back forms what is registered" old true;
  val _ =
    expect_completion out (add "UNIV_I" fixed_back) "a fixed rule that comes back, then added"
      old written;
in end
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
