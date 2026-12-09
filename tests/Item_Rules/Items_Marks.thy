(*Tests 14 and 18 of CONCEPT_ITEM_RULES_PLAN.md 13: an item rule completed at an equation of
  rewrites, in both declaration orders; the marks (an item rule concludes its own item alone,
  descendant and nested items are marked and register nothing).  What each check checks goes to
  items_marks_*.out next to this theory*)
theory Items_Marks
  imports Items_Base
begin

section \<open>Test 14: completion of item rules\<close>

text \<open>The equation after the concept: the item rule of tf4 on f4 k4 (twin.a ?S) is completed at
  f4 k4 x = g4 x.  The equation before the concept: tf5's item rule, registered after the equation,
  is completed at its declaration.  Mutation: item rules registered past the completion.\<close>

axiomatization f4 :: "nat \<Rightarrow> 'a group \<Rightarrow> 'a group" and g4 :: "'a group \<Rightarrow> 'a group" and k4 :: nat

concept 'a tf4 = "'a twin" + assumes tf4a: "Items_Base.group (f4 k4 (twin.a \<S>))"

axiomatization where e4: "f4 k4 x = g4 x"

setup \<open>IT.equation false @{thm e4}\<close>

axiomatization f5 :: "nat \<Rightarrow> 'a group \<Rightarrow> 'a group" and g5 :: "'a group \<Rightarrow> 'a group" and k5 :: nat
  where e5: "f5 k5 x = g5 x"

setup \<open>IT.equation false @{thm e5}\<close>

concept 'a tf5 = "'a twin" + assumes tf5a: "Items_Base.group (f5 k5 (twin.a \<S>))"

ML \<open>
  val {check, note, finish} = IT.checker \<^theory> "items_marks_14.out";
  val ctxt = \<^context>;
  val _ = note ("14: rules for group (g4 (twin.a X)): " ^
    commas (map (IT.show ctxt) (IT.rules_for ctxt "Items_Base.group (g4 (twin.a (X :: 'a tf4)))")));
  val _ = check "14: the equation after the concept: the item rule completed"
    (IT.has_rule ctxt "Items_Base.group (g4 (twin.a (X :: 'a tf4)))"
      "tf4 ?S \<Longrightarrow> Items_Base.group (g4 (twin.a (?S :: 'a tf4)))");
  val _ = note ("14: rules for group (g5 (twin.a X)): " ^
    commas (map (IT.show ctxt) (IT.rules_for ctxt "Items_Base.group (g5 (twin.a (X :: 'a tf5)))")));
  val _ = check "14: the equation before the concept: the item rule completed"
    (IT.has_rule ctxt "Items_Base.group (g5 (twin.a (X :: 'a tf5)))"
      "tf5 ?S \<Longrightarrow> Items_Base.group (g5 (twin.a (?S :: 'a tf5)))");
  val _ = finish ();
\<close>

section \<open>Test 18: the marks\<close>

text \<open>twin's own item rules conclude their own items; the item on group.monoid (twin.a ?S) is
  marked by the rule of the view and has no item rule.  twinr's items are marked by twin's item
  rules (their premise twin ?S given by twinr ?S) and register nothing; quad's nested
  field (dec.d0 (quad.p ?S)) is marked by dec's item rule (its premise the item dec (quad.p ?S))
  and registers nothing.  Mutation: concluded not reading the item rules of other concepts
  (twinr and quad register their own).\<close>

ML \<open>
  val {check, note, finish} = IT.checker \<^theory> "items_marks_18.out";
  val ctxt = \<^context>;
  val _ = check "18: twin's item rule on twin.a"
    (IT.has_rule ctxt "comm_group (twin.a (X :: 'a twin))" "twin ?S \<Longrightarrow> comm_group (twin.a (?S :: 'a twin))");
  val _ = check "18: no item rule for the item marked by the view"
    (not (IT.has_rule ctxt "Items_Base.comm_monoid (group.monoid (twin.a (X :: 'a twin)))"
      "twin ?S \<Longrightarrow> Items_Base.comm_monoid (group.monoid (twin.a (?S :: 'a twin)))"));
  fun mark_of c p = (case find_first (fn (q, _) => q = p) (IT.items \<^theory> c) of SOME (_, m) => m | NONE => NONE);
  val _ = check "18: twinr's item is marked"
    (is_some (mark_of "twinr" "twinr ?\<S> \<Longrightarrow> comm_group (twin.a ?\<S>)"));
  val _ = check "18: twinr registers no item rule of its own"
    (not (IT.has_rule ctxt "comm_group (twin.a (X :: 'a twinr))"
      "twinr ?S \<Longrightarrow> comm_group (twin.a (?S :: 'a twinr))"));
  val _ = check "18: quad's nested item is marked"
    (is_some (mark_of "quad" "quad ?\<S> \<Longrightarrow> field (dec.d0 (quad.p ?\<S>))"));
  val _ = check "18: quad registers no item rule for the nested item"
    (not (IT.has_rule ctxt "field (dec.d0 (quad.p (X :: 'a quad)))"
      "quad ?S \<Longrightarrow> field (dec.d0 (quad.p (?S :: 'a quad)))"));
  val _ = note ("18: rules for field (dec.d0 (quad.p X)): " ^
    commas (map (IT.show ctxt) (IT.rules_for ctxt "field (dec.d0 (quad.p (X :: 'a quad)))")));
  val _ = finish ();
\<close>

end
