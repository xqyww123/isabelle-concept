(*Test 2 of the plan of part c (3.2): a road that reaches a kept piece continues it.  With Lf, hc
  and the equation of FCS recorded, cg zx is declared at the limit 5: the chain of FCS zx stops
  and a piece is kept at its end.  At the limit 100, Ln, filed under has_dc, is declared: each
  chn (FCS zx k) of the table reaches it through hc, and is walked; the road of the last one
  reaches the kept piece, whose batch is run as part b runs it, every rule's work done.  So the
  piece is begun and the chain goes on*)
theory Late_Kept
  imports Late_FG_World
begin

ML \<open>S1.start \<^theory>\<close>

declare hc [concept_intro]
setup \<open>S1.feed (Concept_Reasoner.Concept_Definition "fc_eq") @{thms dfc}\<close>
declare Lf [concept_intro]

declare [[concept_extraction_limit = 5]]
axiomatization zx :: "int group" where cg_zx: "cg zx"
declare cg_zx [concept_intro]
declare [[concept_extraction_limit = 100]]

concept 'a cnw = "'a chn"
consts Pn :: "'a \<Rightarrow> bool"
axiomatization where Ln: "has_dc C \<Longrightarrow> Pn C \<Longrightarrow> cnw C"

ML \<open>
structure Kept =
struct
  val zx = Const (\<^const_name>\<open>zx\<close>, \<^typ>\<open>int group\<close>);
  fun on_zx t = exists_Const (fn (c, _) => c = \<^const_name>\<open>zx\<close>) t;
  fun pieces thy = #pieces (Concept_Reasoner.stored_work thy) |> map #key |> filter on_zx;
  fun begun thy = #begun (Concept_Reasoner.stored_work thy) |> map #2 |> filter on_zx;
  val before = \<^theory>;
end
\<close>

declare Ln [concept_intro]

ML \<open>
  val thy = \<^theory>;
  val (d0, d1) = (FG.depth Kept.zx Kept.before, FG.depth Kept.zx thy);
  val p0 = Kept.pieces Kept.before;
  val (b0, b1) = (Kept.begun Kept.before, Kept.begun thy);
  val _ = S1.pass thy
    (not (null p0) andalso null b0 andalso forall (member (op aconv) b1) p0)
    ["Kept", "the piece kept on the chain of FCS zx is begun",
     "kept before " ^ commas (map (S1.show \<^context>) p0),
     "begun after " ^ commas (map (S1.show \<^context>) b1)];
  val _ = S1.pass thy (d0 < d1)
    ["Kept", "the chain goes on", "depth " ^ string_of_int d0 ^ " -> " ^ string_of_int d1];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
