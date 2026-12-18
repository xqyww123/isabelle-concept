(*The other order of Late_Given_First: comm_monoid (un zm) given first, and activated, so that
  semigroup zs on its list is given too; then Ecg, which stores both again at cg zq*)
theory Late_Given_Last
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

declare cmun [extract_concepts]
declare Ecg [concept_intro]

ML \<open>Late.note_entries \<^context> "before the deletion" ["comm_monoid (un zm)", "semigroup zs"]\<close>

ML \<open>S1.finish \<^theory>\<close>

end
