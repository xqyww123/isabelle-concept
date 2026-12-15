(*Test 3 of the plan of part c (32.5 of CONCEPT_DESIGN_B_REASONING.md): on a road nothing counts.
  Lf is registered late at the limits 0 to 30 on Late_Road_A and on Late_Road_B; at each limit the
  chain of FCS that its new work begins at the walked row goes as deep on both, though the road of
  cgk zk forms the item cg zk2 and that of cg zg forms nothing.  Below the large premises of zk9
  and zk10 the count bounds the chain: as deep on both, though Lk's road forms four items on zk9.  The road does not follow cg zk2,
  which the theory has: on each theory the walks keep as many pieces at every limit, one where
  each chain is refused; a road that followed it would begin Lf's work there too, refused at the
  higher limits*)
theory Late_Sweep
  imports Late_Road_A Late_Road_B
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>
local
  fun ancestor name =
    the (find_first (fn a => Context.theory_base_name a = name) (Theory.ancestors_of \<^theory>));
  (*the theory that the attribute text gives on th, as Arbitrary_Structure_Rules_Test applies one*)
  fun declared text th thy =
    let
      val ctxt = Proof_Context.init_global thy;
      val toks =
        Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
      val src =
        Attrib.check_src ctxt (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
    in #2 (Thm.theory_attributes [Attrib.attribute_global thy src] th thy) end;
  fun at base n =
    Theory.begin_theory ("Late_Sweep_" ^ string_of_int n, Position.none) [base]
    |> Context_Position.set_visible_global false
    |> Config.put_global Concept_Reasoner.extraction_limit n
    |> (fn thy => declared "concept_intro" (Global_Theory.get_thm thy "Late_FG_World.Lf") thy);
  val a = ancestor "Late_Road_A";
  val b = ancestor "Late_Road_B";
  val zk = Const (\<^const_name>\<open>zk\<close>, \<^typ>\<open>int group\<close>);
  val zg = Const (\<^const_name>\<open>zg\<close>, \<^typ>\<open>int group\<close>);
  val depths = map (fn n => (n, FG.depth zk (at a n), FG.depth zg (at b n))) (0 upto 30);
  val zk9 = Const (\<^const_name>\<open>zk9\<close>, \<^typ>\<open>int group\<close>);
  val zk10 = Const (\<^const_name>\<open>zk10\<close>, \<^typ>\<open>int group\<close>);
  val counted = map (fn n => (n, FG.depth zk9 (at a n), FG.depth zk10 (at a n))) (0 upto 30);
  fun pieces thy = length (#pieces (Concept_Reasoner.stored_work thy));
  fun kept base n = pieces (at base n) - pieces base;
  val kept_a = map (kept a) (0 upto 30);
  val kept_b = map (kept b) (0 upto 30);
in
  val _ = depths |> List.app (fn (n, da, db) =>
    S1.pass \<^theory> (da = db)
      ["Sweep", "limit " ^ string_of_int n, "depth on cgk zk " ^ string_of_int da,
       "on cg zg " ^ string_of_int db]);
  val _ = S1.pass \<^theory> (#2 (nth depths 3) < #2 (nth depths 30))
    ["Sweep", "the limit bounds the chain: deeper at 30 than at 3"];
  val _ = counted |> List.app (fn (n, d9, d10) =>
    S1.pass \<^theory> (d9 = d10)
      ["Sweep, by the count", "limit " ^ string_of_int n, "depth on zk9 " ^ string_of_int d9,
       "on zk10 " ^ string_of_int d10]);
  val _ = S1.pass \<^theory>
    (forall (fn k => k = hd kept_a) kept_a andalso forall (fn k => k = hd kept_b) kept_b)
    ["Sweep", "pieces kept at the limits 0 to 30 on cgk zk " ^ commas (map string_of_int kept_a),
     "on cg zg " ^ commas (map string_of_int kept_b)];
end
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
