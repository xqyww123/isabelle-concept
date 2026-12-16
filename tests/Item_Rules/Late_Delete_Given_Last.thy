(*Ecg deleted after Late_Given_Last: the same deletion as in Late_Delete_Given_First*)
theory Late_Delete_Given_Last
  imports Late_Given_Last
begin

ML \<open>S1.start \<^theory>\<close>

declare Ecg [concept_intro del]

ML \<open>Late.note_entries \<^context> "after the deletion" ["comm_monoid (un zm)", "semigroup zs"]\<close>

ML \<open>S1.finish \<^theory>\<close>

end
