(*Candidates given once (CONCEPT_ITEM_RULES_PLAN.md 6, test 6 of 13): an item passed over, which
  the expansion of context_facts gives; a formed and reached item with a row of its own, which the
  expansion leaves out; their order.  What each check checks goes to items_e2_rows*.out next to
  this theory*)
theory Items_E2
  imports Items_Base
begin

text \<open>(1) graded (hg2 c): hg2 is an ordinary constant, so hg2 c counts as a variable skeleton and
  the fast step passes the item comm_group (graded.comp (hg2 c) ?i) over; the activation puts no
  row, and the expansion gives it, once.  Mutation: no expansion: it is listed 0 times.  This
  case does not reach the expansion's check for a row of the item's own.\<close>

axiomatization hg2 :: "'b \<Rightarrow> 'a graded"

lemma
  fixes c :: 'b
  assumes h: "graded (hg2 c :: 'a graded)"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_e2_rows.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms h} \<^context>;
    val listed = IT.given ctxt1 "comm_group";
    val _ = note ("rows: given for comm_group: " ^ IT.show_list ctxt1 listed);
    val n = IT.times ctxt1 listed "comm_group (graded.comp (hg2 c :: 'a graded) ?i)";
    val _ = note ("rows: comm_group (graded.comp (hg2 c) ?i) is listed " ^ string_of_int n ^ " times");
    val _ = check "rows: the item passed over is a candidate exactly once (not 0, not 2)" (n = 1);
    val _ = check "rows: each offered proposition is that of its theorem" (IT.honest listed);
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>(2) A formed and reached item with a row (P, P) of its own.  The conditional rewrite
  tp c \<Longrightarrow> twin.a (hw3 c) = gw3 c has twin.a and hw3 in its left side: hw3 c counts as a variable
  skeleton, but the fast step is off because that entry has every constant of its left side among
  those of the list and of the term (Concept_Type.other_rule_within); the gate refuses the item
  comm_group (twin.a (hw3 c)) (Concept_Type.may_rewrite_at_head); the item is formed; tp c does not
  hold, the rewrite does not fire, the form is what twin's item rule gives on the record of hw3 c,
  so the item is found reached and, its mark being an item rule, filed by its form.  The expansion
  of twin's items on the fact leaves it out because it has that usable row (P, P), so it is a
  candidate exactly once.  The item on twin.b is passed over by the gate, once.  Mutation: the
  expansion not looking for the row: the item on twin.a is a candidate twice.  The order is one of
  the differences that 6 of the plan lists, pinned: twin.a before twin.b, since the formed and
  reached item on twin.a is filed at the activation, after the fact, while the expansion gives
  twin.b at the fact's place; before item rules twin.b came first.\<close>

axiomatization hw3 :: "'b \<Rightarrow> 'a twin" and gw3 :: "'b \<Rightarrow> 'a group"
  where ew3: "tp c \<Longrightarrow> twin.a (hw3 c) = gw3 c"

setup \<open>Context.theory_map
  (Concept_Reasoner.add_instance_equations
    {declaration = Concept_Reasoner.Instance "test: ew3", conditioned = true,
     rewrites = @{thms ew3}, pos = Position.none})\<close>

lemma
  fixes c :: 'b
  assumes t: "twin (hw3 c :: 'a twin)"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_e2_rows2.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms t} \<^context>;
    val listed = IT.given ctxt1 "comm_group";
    val _ = note ("rows2: given for comm_group: " ^ IT.show_list ctxt1 listed);
    val a = IT.times ctxt1 listed "comm_group (twin.a (hw3 c :: 'a twin))";
    val b = IT.times ctxt1 listed "comm_group (twin.b (hw3 c :: 'a twin))";
    val _ = note ("rows2: twin.a listed " ^ string_of_int a ^ " times, twin.b " ^ string_of_int b ^ " times");
    val _ = check "rows2: the formed and reached item on twin.a is a candidate exactly once" (a = 1);
    val _ = check "rows2: the item on twin.b, passed over, is a candidate exactly once" (b = 1);
    val _ = check "rows2: the item on twin.a is not stored in the table"
      (not (IT.has ctxt1 "comm_group (twin.a (hw3 c :: 'a twin))"));
    val _ = check "rows2: the item on twin.a is proved" (IT.proves ctxt1 "comm_group (twin.a (hw3 c :: 'a twin))");
    val _ = check "rows2: each offered proposition is that of its theorem" (IT.honest listed);
    val pa = IT.place ctxt1 listed "comm_group (twin.a (hw3 c :: 'a twin))";
    val pb = IT.place ctxt1 listed "comm_group (twin.b (hw3 c :: 'a twin))";
    val _ = check "rows2: the order, a listed difference: twin.a before twin.b" (pa < pb);
    val _ = finish ();
  \<close>
  show True ..
qed

end
