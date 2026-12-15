(*Test 8b of the plan of part c (32.6 of CONCEPT_DESIGN_B_REASONING.md): at the beginning of a
  theory an entry is not walked for the rules due there where one parent has done them all.  The
  other parent sets the limit to 0, which the merge keeps, so a walk of cgk zk for Lf would be
  refused there (Late_Sweep): a parent that has done Lf everywhere gives no refusal; Late_Road_A,
  which has not, gives one (the control)*)
theory Late_Merge_Skip
  imports Late_Road_A
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>
local
  fun ancestor name =
    the (find_first (fn a => Context.theory_base_name a = name) (Theory.ancestors_of \<^theory>));
  val world = ancestor "Late_FG_World";
  fun child name parents f = Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));
  val low = child "Late_Skip_Low" [world] (Config.put_global Concept_Reasoner.extraction_limit 0);
  fun pieces thy = length (#pieces (Concept_Reasoner.stored_work thy));
  fun merged name other = Theory.begin_theory (name, Position.none) [other, low];
  fun with_lf thy =
    Thm.theory_attributes
      [Attrib.attribute_global thy (Attrib.check_src (Proof_Context.init_global thy)
        (Token.make_src ("concept_intro", Position.none) []))]
      (Global_Theory.get_thm thy "Late_FG_World.Lf") thy |> #2;
  val not_done = ancestor "Late_Road_A";
  val done = child "Late_Skip_Done_Lf" [not_done] with_lf;
  val low_lf =
    child "Late_Skip_Low_Lf" [world] (Config.put_global Concept_Reasoner.extraction_limit 0 #> with_lf);
  val skip = merged "Late_Skip_Done" done;
  val control = Theory.begin_theory ("Late_Skip_Control", Position.none) [not_done, low_lf];
in
  val _ = S1.pass \<^theory> (Config.get_global skip Concept_Reasoner.extraction_limit = 0)
    ["Merge skip", "the merge keeps the limit 0"];
  val _ = S1.pass \<^theory> (pieces skip = pieces done)
    ["Merge skip", "a parent has done Lf: no walk, no refusal",
     "pieces " ^ string_of_int (pieces done) ^ " -> " ^ string_of_int (pieces skip)];
  val _ = S1.pass \<^theory> (pieces control > pieces not_done)
    ["Merge skip, control", "no parent has done Lf: the walk is refused at the limit 0",
     "pieces " ^ string_of_int (pieces not_done) ^ " -> " ^ string_of_int (pieces control)];
end
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
