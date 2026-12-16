(*The tables of the tests of the late pass, compared: each order of a moment gives the table
  of another*)
theory Late_Compare
  imports Late_Orders Late_Alone_First Late_Alone_Last Late_Delete_First Late_Delete_Last Late_Merge
    Late_Items_First Late_Items_Last Late_FG_Alone_First Late_FG_Alone_Last Late_FG_Apart_First
    Late_FG_Apart_Last Late_Put_Back_Intro Late_Put_Back_Extraction Late_Item_Path_First
    Late_Item_Path_Last Late_Ancestor_First Late_Ancestor_Last Late_Base_First Late_Base_Last
    Late_Delete_Given_First Late_Delete_Given_Last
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
ML \<open>
  (*the entailment hd_all in the place of hd, in the same four ways, made here at the limit 30,
    which ends its chain.  In each the equation and hd_all take each other further: the table has
    group (FG (Suc (Suc ?k))), under a premise or not.  The goals are under Pl k: fgp alone leaves
    Pl (Suc k), so each needs what the equation completes*)
  local
    val thy = \<^theory>;
    val world =
      the (find_first (fn a => Context.theory_base_name a = "Late_FG_World")
        (Theory.ancestors_of thy));
    fun thm a = Global_Theory.get_thm world ("Late_FG_World." ^ a);
    fun intro a thy' =
      Thm.theory_attributes
        [Attrib.attribute_global thy' (Attrib.check_src (Proof_Context.init_global thy')
          (Token.make_src ("concept_intro", Position.none) []))]
        (thm a) thy' |> #2;
    fun equation declaration = S1.feed declaration [thm "dfg"];
    fun made name f =
      Theory.begin_theory (name, Position.none) [world]
      |> Context_Position.set_visible_global false
      |> Config.put_global Concept_Reasoner.extraction_limit 30 |> f;
    val alone = equation (Concept_Reasoner.Concept_Definition "fg_eq");
    val apart = equation (Concept_Reasoner.Instance "fg_eq");
    val orders =
      [("alone, hd_all first", made "FGE_Alone_First" (intro "hd_all" #> intro "fgp" #> alone)),
       ("alone, hd_all last", made "FGE_Alone_Last" (intro "fgp" #> alone #> intro "hd_all")),
       ("apart, hd_all first", made "FGE_Apart_First" (intro "hd_all" #> intro "fgp" #> apart)),
       ("apart, hd_all last", made "FGE_Apart_Last" (intro "fgp" #> apart #> intro "hd_all"))];
    val goals =
      ["Pl k \<Longrightarrow> group (FG (Suc k))", "Pl k \<Longrightarrow> has_derived (FG (Suc k))",
       "Pl k \<Longrightarrow> group (FG (Suc (Suc k)))"];
  in
    val _ = orders |> List.app (fn (order, thy') =>
      let val ctxt = Proof_Context.init_global thy' in
        S1.pass thy true
          ["hd_all, " ^ order, "ended", "entries " ^ string_of_int (length (Late.table thy'))];
        S1.pass thy (S4.has_conclusion thy' ctxt "group (FG (Suc (Suc ?k)))")
          ["hd_all, " ^ order, "the table has group (FG (Suc (Suc ?k)))"];
        goals |> List.app (fn s =>
          let val observed = S1.proves ctxt s in
            S1.pass thy (observed = "proved") ["hd_all, " ^ order, s ^ ": " ^ observed]
          end)
      end);
  end
\<close>
ML \<open>Late.check_named \<^context> "Put back" ["Late_Put_Back_Intro", "Late_Put_Back_Extraction"]\<close>
ML \<open>Late.check_named \<^context> "Item path" ["Late_Item_Path_First", "Late_Item_Path_Last"]\<close>
ML \<open>Late.check_named \<^context> "Ancestor" ["Late_Ancestor_First", "Late_Ancestor_Last"]\<close>
ML \<open>Late.check_named \<^context> "Base" ["Late_Base_First", "Late_Base_Last"]\<close>
ML \<open>
  (*G2 of block_deletion_plan.md (3), closed by the rule at the put (4.0): comm_monoid (un zm),
    there only by Ecg, is activated where it is given, so the two orders have the same table
    before the deletion of Ecg and after it*)
  val _ = Late.check_named \<^context> "G2 in the theory, before the deletion"
    ["Late_Given_First", "Late_Given_Last"];
  val _ = Late.check_named \<^context> "G2 in the theory, after the deletion"
    ["Late_Delete_Given_First", "Late_Delete_Given_Last"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
