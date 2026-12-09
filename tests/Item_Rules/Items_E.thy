(*Concept B2's test 2 (B2-2) and the repeat (CONCEPT_ITEM_RULES_PLAN.md 6, test 6 of 13): the
  items of a fact on an instance constant, on a skeleton that is not a variable, are expanded on the
  form of the fact; a proposition stated as written whose form is another is given twice, once
  stated and once expanded.  What each check checks goes to items_e_*.out next to this theory*)
theory Items_E
  imports Items_Base
begin

text \<open>B2-2: a fact whose structure term mentions an instance constant on a skeleton that is not a
  variable.  The gate refuses the item on pair G K, as twin.a has a source there; it is formed,
  moved to comm_group G and stored as that form.  The goal expands the item on the form of the
  fact as well (may_pass_over): comm_group (twin.a (pair G K)) is a candidate, the moved item too.
  The repeat: the same proposition stated as written, whose form is another: the stated row offers
  it as written, and the goal expands it again.  This pins the duplicate that 6 of the plan names:
  the row under the key (F, P) is not found by the lookup of (P, P), and there is no index by the
  second component of the key.\<close>

lemma
  fixes G K :: "'a group"
  assumes p: "twin (pair G K)"
  shows True
proof -
  ML_val \<open>
    val {note, check, finish} = IT.checker \<^theory> "items_e_2.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms p} \<^context>;
    val shown = map (IT.show ctxt1 o #1) (IT.facts false ctxt1 "comm_group");
    val _ = note ("B2-2: given: " ^ commas shown);
    val _ = check "B2-2: the item on pair G K is a candidate"
      (member (op =) shown "comm_group (twin.a (pair G K))");
    val _ = check "B2-2: the moved item is a candidate" (member (op =) shown "comm_group G");
    val _ = finish ();
  \<close>
  show True ..
qed

lemma
  fixes G K :: "'a group"
  assumes p: "twin (pair G K)" and q: "comm_group (twin.a (pair G K))"
  shows True
proof -
  ML_val \<open>
    val {note, check, finish} = IT.checker \<^theory> "items_e_repeat.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms p q} \<^context>;
    val p = "comm_group (twin.a (pair G K))";
    fun those stated =
      filter (fn (prop, _) => IT.show ctxt1 prop = p) (IT.facts stated ctxt1 "comm_group");
    val _ = note ("repeat: stated: " ^ commas (map (IT.show ctxt1 o #1)
      (IT.facts true ctxt1 "comm_group")) ^ "; given: " ^
      commas (map (IT.show ctxt1 o #1) (IT.facts false ctxt1 "comm_group")));
    val _ = check "repeat: offered as written among the stated" (length (those true) = 1);
    val _ = check "repeat: and expanded again among the given" (length (those false) = 1);
    val _ = check "repeat: the same proposition, from two facts (their hypotheses differ)"
      (case (those true, those false) of
        ([(_, a)], [(_, b)]) =>
          Thm.prop_of (a ()) aconv Thm.prop_of (b ()) andalso not (Thm.eq_thm (a (), b ()))
      | _ => false);
    val _ = finish ();
  \<close>
  show True ..
qed

end
