(*Reach through an item (2 of the plan of part c): cgw and the fact cgw zw2 first, then L3;
  cgw zw2 reaches L3 only through the item comm_monoid (un2 (group.monoid zw2)) of its list*)
theory Late_Item_Path_Last
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

axiomatization zw2 :: "int group"

concept 'a cgw = "'a group" + assumes w: "comm_monoid (un2 (group.monoid \<S>))"

axiomatization where cgw_zw2: "cgw zw2"
declare cgw_zw2 [concept_intro]

declare L3 [concept_intro]

ML \<open>S1.finish \<^theory>\<close>

end
