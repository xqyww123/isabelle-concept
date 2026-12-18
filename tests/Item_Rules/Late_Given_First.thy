(*The rule at the put in the theory (block_deletion_plan.md 4.0 and 6; 25 of
  CONCEPT_DESIGN_B_REASONING.md), the rule first: the entailment Ecg stores at cg zq
  comm_monoid (un zm) and an item of its list, semigroup zs, each with Ecg as its only source;
  then comm_monoid (un zm) itself is given.  It is there only by Ecg, so it is activated as a new
  entry is, and semigroup zs is given too.  Late_Given_Last gives the fact before Ecg;
  Late_Delete_Given_First deletes Ecg; Late_Compare compares the tables, before the deletion and
  after it*)
theory Late_Given_First
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

declare Ecg [concept_intro]
declare cmun [extract_concepts]

ML \<open>Late.note_entries \<^context> "before the deletion" ["comm_monoid (un zm)", "semigroup zs"]\<close>

ML \<open>S1.finish \<^theory>\<close>

end
