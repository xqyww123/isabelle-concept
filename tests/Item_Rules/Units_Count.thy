(*The count on an item whose premise item the fast step passed over (CONCEPT_ITEM_RULES_PLAN.md 4
  and 7, test 8 of 13; the concern R1-2 of the code review of step 3): the gate still judges the
  item, on the record of its premise item.  What each check checks goes to units_count.out next
  to this theory*)
theory Units_Count
  imports Items_Base
begin

text \<open>uq has a part up of concept ufield, whose item comm_group (units (ring.monoid S)) mentions the
  instance constant units and has its own item rule.  On uq Qs (Qs a variable: the fast step is
  on) the item ufield (uq.up Qs) is passed over by the fast step; the nested item
  comm_group (units (ring.monoid (uq.up Qs))) mentions an instance constant, so the fast step
  leaves it to the gate, on the record of its premise item: with the record that the fast step
  gives a passed item, the gate passes it over (nothing rewrites at units or at
  ring.monoid (uq.up Qs)); without it the item is formed.  The count, as in test 8: the least
  limit at which the rule step on the derived r1c (ffc c) gives group (kkc (ffc c)), beside uq Qs
  and alone; uq Qs counts 1 (itself).  Mutation: the fast step giving no record for a passed item
  ((Passed, NONE)): uq Qs counts 3.\<close>

concept 'a ufield = "'a field" + assumes uc: "comm_group (units (ring.monoid \<S>))"
concept 'a uq = up: "'a ufield"

axiomatization ffc :: "'b \<Rightarrow> 'b" and r0c :: "'b \<Rightarrow> bool" and r1c :: "'b \<Rightarrow> bool"
  and kkc :: "'b \<Rightarrow> 'b group"
  where r0_r1c: "r0c x \<Longrightarrow> r1c (ffc x)" and r1_kkc: "r1c x \<Longrightarrow> Items_Base.group (kkc x)"

declare r0_r1c [concept_extraction] and r1_kkc [concept_extraction]

lemma
  fixes Qs :: "'a uq" and c :: 'b
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "units_count.out";
    val goal = "Items_Base.group (kkc (ffc c) :: 'b group)";
    val beside = IT.least_limit \<^context> goal "uq Qs \<and> r0c c";
    val alone = IT.least_limit \<^context> goal "r0c c";
    val _ = note ("R1-2: the least limits: beside uq Qs " ^ IT.limit_text beside ^ ", alone " ^
      IT.limit_text alone);
    val _ = check "R1-2: uq Qs counts 1 (the units item is not formed)"
      (is_some alone andalso beside = Option.map (fn n => n + 1) alone);
    val big = IT.assumed_at_limit 100 \<^context> "uq Qs";
    val units = "comm_group (units (ring.monoid (uq.up Qs)))";
    val _ = check "R1-2: the units item not stored" (not (IT.has big units));
    val _ = check "R1-2: the units item proved" (IT.proves big units);
    val _ = finish ();
  \<close>
  show True ..
qed

end
