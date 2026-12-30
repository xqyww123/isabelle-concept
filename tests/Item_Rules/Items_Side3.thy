(*An item that the gate passes over on the record of a moved premise item (CONCEPT_ITEM_RULES_PLAN.md
  6, test 6 of 13; case 5 of M6), so that its record differs from the item as written on the
  fact.  What each check checks goes to items_side3_b.out next to this theory*)
theory Items_Side3
  imports Items_Base
begin

text \<open>hinst2 T is an instance of hold2 whose part h is T.  The item twin (hold2.h (hinst2 T)) of
  hold2 is refused by the gate (a view with a source), formed, moved to twin T and stored.  The
  nested item comm_group (twin.a (hold2.h (hinst2 T))), marked by twin's item rule, rests on it:
  twin.a is an ordinary field (the gate passes items on it, as in Items_Side (a)), so the gate
  passes the nested item over on the record T: its record is app over u = twin.a T.
  F = comm_group (twin.a T), W = comm_group (twin.a (hold2.h (hinst2 T))).  The expansion gives W
  on the fact hold2 (hinst2 T) and F on the stored twin T, each once.  (Items_Side (b) does not
  reach this path: an item on the indexed field graded.comp is refused by the gate there and
  formed.)\<close>

concept 'a hold2 = h: "'a twin"

setup \<open>IT.inst "hinst2" ["'a"] "hold2" [("T", "'a twin")] [("h", "T")] ["twin T"]\<close>
setup \<open>IT.inst_facts "hinst2" [("hostt", "concept (hinst2 T) \<Longrightarrow> twin T")]
  "concept (hinst2 T) \<Longrightarrow> hold2 (hinst2 T)" "twin T \<Longrightarrow> hold2 (hinst2 T)"\<close>

lemma
  fixes T :: "'a twin"
  assumes p: "hold2 (hinst2 T)"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_side3_b.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms p} \<^context>;
    val listed = IT.given ctxt1 "comm_group";
    val _ = note ("(b) hold2 (hinst2 T), comm_group, given: " ^ IT.show_list ctxt1 listed);
    val f = IT.times ctxt1 listed "comm_group (twin.a T)";
    val w = IT.times ctxt1 listed "comm_group (twin.a (hold2.h (hinst2 T)))";
    val _ = note ("(b) F given " ^ string_of_int f ^ " times, W " ^ string_of_int w ^ " times");
    val _ = check "(b) twin T stored (the premise item moved)" (IT.has ctxt1 "twin T");
    val _ = check "(b) the nested item not stored"
      (not (IT.has ctxt1 "comm_group (twin.a (hold2.h (hinst2 T)))"));
    val _ = check "(b) F once, W once" (f = 1 andalso w = 1);
    val _ = check "(b) W proved" (IT.proves ctxt1 "comm_group (twin.a (hold2.h (hinst2 T)))");
    val _ = check "(b) each offered proposition is that of its theorem" (IT.honest listed);
    val _ = finish ();
  \<close>
  show True ..
qed

end
