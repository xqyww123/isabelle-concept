(*Reach through an item (2 of the plan of part c): L3 first, then cgw and the fact cgw zw2;
  the traversal of cgw zw2 fetches L3 at its item comm_monoid (un2 (group.monoid zw2))*)
theory Late_Item_Path_First
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

axiomatization zw2 :: "int group"

declare L3 [concept_intro]

concept 'a cgw = "'a group" + assumes w: "comm_monoid (un2 (group.monoid \<S>))"

axiomatization where cgw_zw2: "cgw zw2"
declare cgw_zw2 [concept_intro]

ML \<open>S1.finish \<^theory>\<close>

end
