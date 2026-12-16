(*Ecg deleted after Late_Given_First (block_deletion_plan.md 3 and 6): what was given keeps
  comm_monoid (un zm) and semigroup zs, as in Late_Delete_Given_Last*)
theory Late_Delete_Given_First
  imports Late_Given_First
begin

ML \<open>S1.start \<^theory>\<close>

declare Ecg [concept_intro del]

ML \<open>Late.note_entries \<^context> "after the deletion" ["comm_monoid (un zm)", "semigroup zs"]\<close>

ML \<open>S1.finish \<^theory>\<close>

end
