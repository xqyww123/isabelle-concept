(*The tables of the tests of the late pass, compared: each order of a moment gives the table
  of another*)
theory Late_Compare
  imports Late_Orders Late_Alone_First Late_Alone_Last Late_Delete_First Late_Delete_Last Late_Merge
    Late_Items_First Late_Items_Last Late_FG_Alone_First Late_FG_Alone_Last Late_FG_Apart_First
    Late_FG_Apart_Last Late_Put_Back_Intro Late_Put_Back_Extraction Late_Item_Path_First
    Late_Item_Path_Last Late_Ancestor_First Late_Ancestor_Last Late_Base_First Late_Base_Last
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>Late.check_named \<^context> "4.2" ["Late_Alone_First", "Late_Alone_Last"]\<close>
ML \<open>Late.check_named \<^context> "Deletion" ["Late_Delete_First", "Late_Delete_Last"]\<close>
ML \<open>Late.check_named \<^context> "Merge" ["Late_Rules_First", "Late_Merge"]\<close>
ML \<open>Late.check_named \<^context> "Item rows" ["Late_Items_First", "Late_Items_Last"]\<close>
ML \<open>
  (*test 7: the four theories of hd end with the same goals; the limit ends the chain of hd, so
    where it is cut depends on the order, and the tables are not compared*)
  val thy = \<^theory>;
  fun goals name =
    FG.goals (Proof_Context.init_global
      (the (find_first (fn a => Context.theory_base_name a = name) (Theory.ancestors_of thy))));
  val names = ["Late_FG_Alone_First", "Late_FG_Alone_Last", "Late_FG_Apart_First", "Late_FG_Apart_Last"];
  val _ = names |> List.app (fn name =>
    S1.pass thy (goals name = goals (hd names))
      ["hd", name ^ " proves the goals of " ^ hd names, commas (goals name)]);
\<close>
ML \<open>Late.check_named \<^context> "Put back" ["Late_Put_Back_Intro", "Late_Put_Back_Extraction"]\<close>
ML \<open>Late.check_named \<^context> "Item path" ["Late_Item_Path_First", "Late_Item_Path_Last"]\<close>
ML \<open>Late.check_named \<^context> "Ancestor" ["Late_Ancestor_First", "Late_Ancestor_Last"]\<close>
ML \<open>Late.check_named \<^context> "Base" ["Late_Base_First", "Late_Base_Last"]\<close>

ML \<open>S1.finish \<^theory>\<close>

end
