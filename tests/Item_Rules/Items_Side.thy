(*The facts given for a concept by context_facts {stated = false} where the gate passes items over
  or moves a premise item (CONCEPT_ITEM_RULES_PLAN.md 6, tests 6 and 17 of 13): each item that only
  the gate's path gives is given once; an item whose premise item was moved; only items marked by
  an item rule are expanded; every offered proposition is that of its theorem.  The lists, in
  full and in order, and what each check checks go to items_side_*.out next to this theory*)
theory Items_Side
  imports Items_Base
begin

concept 'a pp = x: "'a twinr"
concept 'a oct = u: "'a quad" + v: "'a quad"

section \<open>(a) facts whose items the gate passes over\<close>

text \<open>The expansion gives the items that the gate passed over, each once.\<close>

lemma
  fixes P :: "'a pp"
  assumes p: "twinr (pp.x P)"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_side_a1.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms p} \<^context>;
    val listed = IT.given ctxt1 "comm_group";
    val _ = note ("(a) twinr (pp.x P), comm_group, given: " ^ IT.show_list ctxt1 listed);
    val _ = note ("(a) twinr (pp.x P), comm_group ?G: " ^
      commas (IT.instances ctxt1 "comm_group (?G :: 'a group)"));
    val _ = check "(a) twin.a (pp.x P) given once" (IT.times ctxt1 listed "comm_group (twin.a (pp.x P))" = 1);
    val _ = check "(a) twin.b (pp.x P) given once" (IT.times ctxt1 listed "comm_group (twin.b (pp.x P))" = 1);
    val _ = check "(a) each offered proposition is that of its theorem" (IT.honest listed);
    val _ = finish ();
  \<close>
  show True ..
qed

lemma
  fixes Q :: "'a quad"
  assumes q: "dec (quad.p Q)"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_side_a2.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms q} \<^context>;
    val listed = IT.given ctxt1 "field";
    val _ = note ("(a) dec (quad.p Q), field, given: " ^ IT.show_list ctxt1 listed);
    val _ = note ("(a) dec (quad.p Q), field ?K: " ^ commas (IT.instances ctxt1 "field (?K :: 'a ring)"));
    val _ = check "(a) dec.d0 (quad.p Q) given once" (IT.times ctxt1 listed "field (dec.d0 (quad.p Q))" = 1);
    val _ = check "(a) dec.d1 (quad.p Q) given once" (IT.times ctxt1 listed "field (dec.d1 (quad.p Q))" = 1);
    val _ = check "(a) each offered proposition is that of its theorem" (IT.honest listed);
    val _ = finish ();
  \<close>
  show True ..
qed

lemma
  fixes Oc :: "'a oct"
  assumes q: "quad (oct.u Oc)"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_side_a3.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms q} \<^context>;
    val decs = IT.given ctxt1 "dec";
    val fields = IT.given ctxt1 "field";
    val _ = note ("(a) quad (oct.u Oc), dec, given: " ^ IT.show_list ctxt1 decs);
    val _ = note ("(a) quad (oct.u Oc), field, given: " ^ IT.show_list ctxt1 fields);
    (*quad's parts p and q are views: their items are marked by the rule of the view, not by an
      item rule, so the expansion does not give them (as in (d)); before item rules the view mark
      passed them over too.  Noted, not checked*)
    val _ = note ("(a) dec (quad.p (oct.u Oc)) given " ^
      string_of_int (IT.times ctxt1 decs "dec (quad.p (oct.u Oc))") ^ " times (a view's item)");
    val _ = check "(a) dec.d0 (quad.p (oct.u Oc)) given once"
      (IT.times ctxt1 fields "field (dec.d0 (quad.p (oct.u Oc)))" = 1);
    val _ = check "(a) each offered proposition is that of its theorem"
      (IT.honest decs andalso IT.honest fields);
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>(d) only items marked by an item rule are expanded\<close>

text \<open>The item comm_monoid (group.monoid (twin.a S)) is marked by the rule of the view group.monoid,
  not by an item rule: it is not given.  On a variable (the fast step) and on pp.x P (the gate).
  Before item rules it was not given either: items marked by the rule of a view were passed over.
  Mutation: an expansion that also takes the items marked by the rule of a view.\<close>

lemma
  fixes T :: "'a twin" and P :: "'a pp"
  assumes t: "twin T" and p: "twinr (pp.x P)"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_side_d.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms t p} \<^context>;
    val listed = IT.given ctxt1 "Items_Base.comm_monoid";
    val _ = note ("(d) comm_monoid, given: " ^ IT.show_list ctxt1 listed);
    val _ = note ("(d) comm_monoid ?M: " ^
      commas (IT.instances ctxt1 "Items_Base.comm_monoid (?M :: 'a monoid)"));
    val view_items =
      IT.times ctxt1 listed "Items_Base.comm_monoid (group.monoid (twin.a T))" +
      IT.times ctxt1 listed "Items_Base.comm_monoid (group.monoid (twin.b T))" +
      IT.times ctxt1 listed "Items_Base.comm_monoid (group.monoid (twin.a (pp.x P)))";
    val _ = note ("(d) items marked by the view rule given: " ^ string_of_int view_items);
    val _ = check "(d) no item marked by the rule of a view is given" (view_items = 0);
    val _ = check "(d) each offered proposition is that of its theorem" (IT.honest listed);
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>(b) an item whose premise item was moved\<close>

text \<open>hinst G is an instance of hold whose part h is G.  The item graded (hold.h (hinst G)) of hold is
  refused by the gate (a view with a source), formed, moved to graded G and stored.  The nested
  item comm_group (graded.comp (hold.h (hinst G)) ?i), marked by graded's item rule, rests on it.
  It is on an indexed field, so the gate refuses it too (see Items_Steps): it is formed from W, the
  item as written on the fact, moved to F = comm_group (graded.comp G ?i), which is app over u on
  the record G of its premise item, found reached and filed by its form (the same shape as
  Items_Side2 without the rewrite).  F (the row) and W (the expansion of the fact hold (hinst G))
  are given once each.  Mutation: the expansion not looking for the row of the item put by the
  activation: F given twice.  The case of a passed item on a moved premise (case 5 of M6, test 6)
  is Items_Side3.\<close>

concept 'a hold = h: "'a graded"

setup \<open>IT.inst "hinst" ["'a"] "hold" [("G", "'a graded")] [("h", "G")] ["graded G"]\<close>
setup \<open>IT.inst_facts "hinst" [("hostg", "concept (hinst G) \<Longrightarrow> graded G")]
  "concept (hinst G) \<Longrightarrow> hold (hinst G)" "graded G \<Longrightarrow> hold (hinst G)"\<close>

lemma
  fixes G :: "'a graded"
  assumes p: "hold (hinst G)"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_side_b5.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms p} \<^context>;
    val listed = IT.given ctxt1 "comm_group";
    val _ = note ("(b5) hold (hinst G), comm_group, given: " ^ IT.show_list ctxt1 listed);
    val f = IT.times ctxt1 listed "comm_group (graded.comp G ?i)";
    val w = IT.times ctxt1 listed "comm_group (graded.comp (hold.h (hinst G)) ?i)";
    val _ = note ("(b5) F given " ^ string_of_int f ^ " times, W " ^ string_of_int w ^ " times");
    val _ = check "(b5) graded G stored (the premise item moved)" (IT.has ctxt1 "graded G");
    val _ = check "(b5) F once, W once" (f = 1 andalso w = 1);
    val _ = check "(b5) F proved" (IT.proves ctxt1 "comm_group (graded.comp G j)");
    val _ = check "(b5) W proved" (IT.proves ctxt1 "comm_group (graded.comp (hold.h (hinst G)) j)");
    val _ = check "(b5) each offered proposition is that of its theorem" (IT.honest listed);
    val _ = finish ();
  \<close>
  show True ..
qed

end
