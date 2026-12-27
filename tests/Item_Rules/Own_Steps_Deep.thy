(*Two levels (13.3) below a stored item with premises (CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md 3.9),
  apart from Own_Steps_Item, as premised_item/probes/P/PI_Deep.thy has it: there mh's item
  bag (mh.mf ?x) and rb put sbag (mh.mf ?x) \<Longrightarrow> pt Pc into the theory, and rp declared on it puts
  spt Pc \<Longrightarrow> pu Uc into the theory's table before any hand-over.  hold has the item bag Bc, stored
  on Q \<Longrightarrow> hold Hc as Q \<Longrightarrow> bag Bc; the row rb at it gives sbag Bc \<Longrightarrow> pt Pc; under pt the
  forward-use rule pq and the row rp, which gives spt, whose list has pu Uc: "rp was applied"
  shows as the new entry spt Pc \<Longrightarrow> pu Uc.  At the limit 0 the stored item continues its batch,
  the batch at the item below is refused as a node below, named under the item handed over,
  which is capped and prints the line; the item below, handed over, continues it.  After the
  fact at 0 and the item at 0, the item at 100 does everything.  What the hand-overs leave goes
  to own_steps_item_deep.out*)
theory Own_Steps_Deep
  imports Own_Steps_Base
begin

concept 'a pu = uv :: "'a set"
axiomatization Uc :: "int pu"
concept 'a pt = pv :: "'a set"
axiomatization Pc :: "int pt"
concept 'a spt = "'a pt" + assumes ux: "pu (Uc :: int pu)"
concept 'a sbag = "'a bag" + assumes sx: "pt (Pc :: int pt)"
concept 'a hold = hs :: "'a set" + assumes hx: "bag (Bc :: int bag)"

axiomatization relp :: "'a pt \<Rightarrow> bool"
  where rb: "bag B \<Longrightarrow> sbag B"
    and rp: "pt P \<Longrightarrow> spt P"
    and pq: "pt P \<Longrightarrow> relp P"
declare rb [concept_intro] and rp [concept_intro] and pq [concept_extraction]

axiomatization Hc :: "int hold"

lemma
  fixes Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_item_deep.out";
    val ctxt0 = \<^context>;
    val (by_rb, by_rp) = ("sbag Bc \<Longrightarrow> pt Pc", "spt Pc \<Longrightarrow> pu Uc");
    val a = OS.hand note "the fact" 0 "Q \<Longrightarrow> hold Hc" ctxt0;
    val b = OS.next note "the stored item" 0 "Q \<Longrightarrow> bag Bc" a;
    val c = OS.next note "the item below" 0 by_rb b;
    val _ = check "before the item below: rp's entry is not in the table"
      (forall (fn ctxt => not (IT.has_rule ctxt "pu Uc" by_rp)) [ctxt0, #ctxt a, #ctxt b]);
    val _ = check "at 0, the stored item: it continues its piece; rb applied"
      (OS.continued_at ctxt0 1 "Q \<Longrightarrow> bag Bc" b andalso OS.adds b by_rb);
    val _ = check "at 0, the stored item: the batch below refused, named under it; capped, the line"
      (OS.piece_named b "pt Pc \<Longrightarrow> pt Pc" "Q \<Longrightarrow> bag Bc" andalso
        OS.capped_fact b "Q \<Longrightarrow> bag Bc" = SOME 0 andalso OS.limit_line b);
    val _ = check "at 0, the item below: it continues that piece; rp applied, none left"
      (OS.continued_at ctxt0 1 by_rb c andalso OS.adds c by_rp andalso OS.no_pieces c);
    val d = OS.next note "the stored item at 100" 100 "Q \<Longrightarrow> bag Bc" b;
    val _ = check "the fact at 0, the item at 0, then the item at 100: everything, none left"
      (OS.adds d by_rp andalso OS.no_pieces d andalso OS.quiet d);
    val _ = finish ();
  \<close>
  show True ..
qed

end
