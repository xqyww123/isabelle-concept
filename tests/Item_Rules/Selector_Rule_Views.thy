(*An added rule whose left side is under a view of a major parent (33.6, 3.6 and 5.1 of
  CONCEPT_DESIGN_B_REASONING.md): beside the completion the theory registers the rule about
  concept that the equation proves, as for a rewrite of an instance.  So a fact on
  group.monoid (gc y) still gives concept (gc y) after the equation has taken it to mc y, whether
  the fact comes before the addition, where strengthening has stored concept (gc y) beside it,
  or after it, where the rule alone gives it.  A deletion leaves the rule.  Then what an added
  rule whose left side is a view of a structure does not give, a cost that 32.9 accepts, with
  its remedies*)
theory Selector_Rule_Views
  imports Selector_Rule_World
begin

ML \<open>S1.start \<^theory>\<close>

consts gc :: "'a \<Rightarrow> 'a group" mc :: "'a \<Rightarrow> 'a monoid"
lemma gc_monoid: "group.monoid (gc y) = mc y" sorry
lemma gc_fact: "Q y \<Longrightarrow> comm_monoid (group.monoid (gc y))" sorry

ML \<open>
local
  open Selector_Rule;
  val out = \<^theory>;
  val goal = "Q a \<Longrightarrow> concept (gc a)";
  val moved = "Q a \<Longrightarrow> comm_monoid (mc a)";
  val rule = "concept (mc ?y) \<Longrightarrow> concept (gc ?y)";
  val beside = "Q ?y \<Longrightarrow> concept (gc ?y)";
  (*the rule in the selector Simpset and no more, as a control*)
  fun only_in_simpset thy =
    Context.theory_map
      (Concept_Type.map_selector_simpset (Simplifier.add_simp @{thm gc_monoid})) thy;
in
  val _ =
    [("the fact before", intro "gc_fact" #> add "gc_monoid", true),
     ("the fact after", add "gc_monoid" #> intro "gc_fact", false)]
    |> List.app (fn (label, steps, fact_before) =>
      let val thy = steps \<^theory> in
        expect out thy label moved true;
        expect out thy label goal true;
        expect_entry out thy label rule true;
        expect_entry out thy label beside fact_before;
        expect out (del "gc_monoid" thy) (label ^ ", the rule deleted") goal true;
        expect_entry out (del "gc_monoid" thy) (label ^ ", the rule deleted") rule true;
        expect_index out thy label
      end);
  val _ =
    expect out ((only_in_simpset #> intro "gc_fact") \<^theory>)
      "the fact after, without the rule about concept (control)" goal false;
end
\<close>

text \<open>a rewrite with a premise that is no formula of HOL proves no such rule: the premise could not
  be left to the user as a condition\<close>

lemma gc_meta: "PROP P \<Longrightarrow> group.monoid (gc y) = mc y" sorry

ML \<open>
local
  open Selector_Rule;
  val out = \<^theory>;
  val thy = add "gc_meta" out;
in
  val _ =
    expect_entry out thy "a meta premise"
      "PROP ?P \<Longrightarrow> concept (mc ?y) \<Longrightarrow> concept (gc ?y)" false;
end
\<close>

text \<open>An added rule gives no variable of an entry a value (33.6), so it does not complete the rules
  that the theory has over an arbitrary structure ?S: those of views and of fields, and those of
  the user.  A fact on gc y itself therefore gives its view on mc y only where the rule comes
  first, for then the activation of the fact stores the item that the rule has moved.  At a
  merge of a theory with the fact and one with the rule it is as if the fact came first.  A rule
  with the premise monoid (group.monoid (gc y)), gc_premise, has that premise on mc y where it is
  registered after the addition, and then misses the fact too; registered before, it keeps the
  premise as it is written.  The same holds for a view with a qualifier, ring.add.  The
  remedies: the view stated as a rule, gc_part; or the equation in the rewrites of an instance,
  whose declaration gives values\<close>

lemma gc_group: "Q y \<Longrightarrow> group (gc y)" sorry
lemma gc_part: "group (gc y) \<Longrightarrow> monoid (mc y)" sorry
lemma gc_premise: "monoid (group.monoid (gc y)) \<Longrightarrow> sfg (sgp {y})" sorry
lemma pc_cm: "Pc S \<Longrightarrow> comm_monoid (group.monoid S)" sorry

consts rc :: "'a \<Rightarrow> 'a ring" ac :: "'a \<Rightarrow> 'a group"
lemma rc_add: "ring.add (rc y) = ac y" sorry
lemma rc_ring: "Q y \<Longrightarrow> ring (rc y)" sorry

ML \<open>
local
  open Selector_Rule;
  val out = \<^theory>;
  val part = "Q a \<Longrightarrow> monoid (mc a)";
  val as_instance = S1.feed (Concept_Reasoner.Instance "test: gc") @{thms gc_monoid};
  val field = "Q a \<Longrightarrow> comm_group (ac a)";
  val of_user = "Pc (gc a) \<Longrightarrow> comm_monoid (mc a)";
  (*a goal that meets the rule of the view only through its form, which gc_monoid changes*)
  val through_form = "Q a \<Longrightarrow> monoid (if True then group.monoid (gc a) else x)";
  val by_premise = "Q a \<Longrightarrow> sfg (sgp {a})";
  fun merge thy =
    begun "Selector_Rule_Views_Merge"
     [S1.child "Selector_Rule_Views_Fact" [thy] (intro "gc_group"),
      S1.child "Selector_Rule_Views_Rule" [thy] (add "gc_monoid")];
in
  val _ =
    [("gc_monoid, then gc_group", add "gc_monoid" #> intro "gc_group", part, true),
     ("gc_group, then gc_monoid", intro "gc_group" #> add "gc_monoid", part, false),
     ("gc_group, gc_monoid, then gc_part", intro "gc_group" #> add "gc_monoid" #> intro "gc_part",
       part, true),
     ("gc_group, then gc_monoid as an instance declares it", intro "gc_group" #> as_instance,
       part, true),
     ("gc_group, before the addition", intro "gc_group", through_form, true),
     ("gc_group, then gc_monoid", intro "gc_group" #> add "gc_monoid", through_form, false),
     ("gc_group in one parent, gc_monoid in the other", merge, part, false),
     ("gc_group, gc_monoid, then gc_premise", intro "gc_group" #> add "gc_monoid" #>
       intro "gc_premise", by_premise, false),
     ("gc_group, gc_premise, then gc_monoid (control)", intro "gc_group" #> intro "gc_premise" #>
       add "gc_monoid", by_premise, true),
     ("a view with a qualifier: rc_add, then rc_ring", add "rc_add" #> intro "rc_ring", field,
       true),
     ("a view with a qualifier: rc_ring, then rc_add", intro "rc_ring" #> add "rc_add", field,
       false),
     ("a rule of the user: gc_monoid, then pc_cm", add "gc_monoid" #> intro "pc_cm", of_user,
       false),
     ("a rule of the user: pc_cm, then gc_monoid", intro "pc_cm" #> add "gc_monoid", of_user,
       false)]
    |> List.app (fn (label, steps, goal, proved) =>
      expect out (steps \<^theory>) label goal proved);
end
\<close>

text \<open>the entry: unsafe, without a name, at the position of the attribute\<close>

declare gc_monoid [concept_import_simp]

ML \<open>
val _ =
  S1.pass \<^theory>
    (case Concept_Reasoner.entries_for \<^context> (S1.prop \<^context> "concept (gc a)") of
      [{safety, name, pos, ...}] =>
        safety = Concept_Reasoner.Unsafe andalso Thm_Name.is_empty name andalso
        is_some (Position.line_of pos)
    | _ => false)
    ["the entry of the rule about concept: unsafe, no name, at a position"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
