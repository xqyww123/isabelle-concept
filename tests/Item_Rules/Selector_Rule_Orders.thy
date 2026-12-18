(*A rule added to the selector Simpset in the middle of a theory (33.6 and 32.9 of
  CONCEPT_DESIGN_B_REASONING.md): the goals proved are the same wherever Pow_iff is added among
  the rules that it rewrites; an entry gets one new form, however many places of it the rule
  rewrites; that form is completed against the other declarations; what a rewritten premise
  costs; and what the rule does not do: it gives no variable of an entry a value*)
theory Selector_Rule_Orders
  imports Selector_Rule_World
begin

ML \<open>S1.start \<^theory>\<close>

text \<open>r1 and r2, on the two sides of the addition.  With r1 before it and r2 after it, r2 is
  registered with its premise in the new form, and only the completion of r1 meets it literally.
  The discharge at the match reads the table literally: the goals told on G1 are 1 where a fact
  in hand gives the premise of r2 there.  With r2 before and r1 after, the fact is in the new
  form and the premise in the old one, which are two goals more: the premise as it is written,
  and its form\<close>

ML \<open>
local
  open Selector_Rule;
  val out = \<^theory>;
  val g1 = "sfg (sgp a)";
  val g2 = "sfm (sfp {x. x \<in> Pow a})";
  val g3 = "sfm (sfp {x. x \<subseteq> a})";
  val old = "sfm (sfp {x. x \<in> Pow ?A})";
  val new = "sfm (sfp {x. x \<subseteq> ?A})";
  val pow = add "Pow_iff";
in
  (*each with: whether r1 comes before the addition, whether r2 does, the goals told on G1*)
  val _ =
    [("r1 and r2 before", intro "r1" #> intro "r2" #> pow, true, true, 1),
     ("r1 before, r2 after", intro "r1" #> pow #> intro "r2", true, false, 1),
     ("r2 before, r1 after", intro "r2" #> pow #> intro "r1", false, true, 3),
     ("r1 and r2 after", pow #> intro "r1" #> intro "r2", false, false, 1)]
    |> List.app (fn (label, steps, r1_before, r2_before, goals) =>
      let val thy = steps \<^theory> in
        S1.note out ("-- " ^ label);
        note_entries out thy;
        expect out thy label g1 true;
        expect out thy label g2 true;
        expect out thy label g3 true;
        expect_entry out thy label old r1_before;
        if r1_before then expect_completion out thy label new old
        else expect_entry out thy label new true;
        (*an entry of which a premise alone is rewritten is not stored again*)
        expect_entry out thy label "sfm (sfp {x. x \<subseteq> ?A}) \<Longrightarrow> sfg (sgp ?A)" (not r2_before);
        expect_goals out thy label g1 goals;
        expect_index out thy label
      end);

  val thy0 = (intro "r1" #> intro "r2") \<^theory>;
  val _ = expect out thy0 "before the addition" g1 true;
  val _ = expect out thy0 "before the addition" g3 false;
end
\<close>

text \<open>r4, and a goal G4 that meets it through its form alone.  After the addition the completion
  of r4 meets that form literally; without it, r4 would meet the form through value arguments, so
  only the entry check pins the completion\<close>

ML \<open>
local
  open Selector_Rule;
  val out = \<^theory>;
  val g4 = "sfm (sfp {x. x \<in> Pow (UNIV \<inter> sfc)})";
  val thy0 = intro "r4" \<^theory>;
  val thy1 = add "Pow_iff" thy0;
in
  val _ = S1.note out "-- r4";
  val _ = expect out thy0 "r4, before the addition" g4 true;
  val _ = note_entries out thy1;
  val _ = expect out thy1 "r4, after the addition" g4 true;
  val _ =
    expect_completion out thy1 "r4, after the addition" "sfm (sfp {x. x \<subseteq> sfc})"
      "sfm (sfp {x. x \<in> Pow sfc})";
  val _ =
    expect out ((add "Pow_iff" #> intro "r4") \<^theory>) "r4 registered after the addition" g4 true;
  val _ = expect_added out (thy1, add "Pow_iff" thy1) "r4, the rule added again" [];
end
\<close>

text \<open>r6: one new form, with both places rewritten, and the third as it was\<close>

ML \<open>
local
  open Selector_Rule;
  val thy0 = intro "r6" \<^theory>;
in
  val _ =
    expect_added \<^theory> (thy0, add "Pow_iff" thy0) "r6"
      ["sfm (sfp {x. x \<subseteq> ?A \<and> x \<subseteq> ?B \<and> x \<in> ?S})"];
end
\<close>

text \<open>The new form is completed against the other declarations that the theory has recorded: the
  equation sfz_monoid, declared as an instance declares it, gives H a value, and G too once
  wm_eq has brought group.monoid there.  So sfm (sfh sfy sfy) is proved in each order of the
  three.  With h1 and the equation before wm_eq, wm_eq rewrites also what the equation has
  completed of h1, an entry with a record\<close>

consts wm :: "'a group \<Rightarrow> 'a monoid" sfz :: "'a group" sfy :: "'a monoid"
  sfh :: "'a monoid \<Rightarrow> 'a monoid \<Rightarrow> 'a sfm"
lemma wm_eq: "wm G = group.monoid G" sorry
lemma sfz_monoid: "group.monoid sfz = sfy" sorry
lemma h1: "sfm (sfh (wm G) (group.monoid H))" sorry

ML \<open>
local
  open Selector_Rule;
  val out = \<^theory>;
  val goal = "sfm (sfh sfy sfy)";
  val entry = intro "h1";
  val equation = S1.feed (Concept_Reasoner.Instance "test: sfz") @{thms sfz_monoid};
  val rule = add "wm_eq";
in
  val _ =
    [("entry, equation, rule", entry #> equation #> rule),
     ("entry, rule, equation", entry #> rule #> equation),
     ("equation, entry, rule", equation #> entry #> rule),
     ("equation, rule, entry", equation #> rule #> entry),
     ("rule, entry, equation", rule #> entry #> equation),
     ("rule, equation, entry", rule #> equation #> entry)]
    |> List.app (fn (label, steps) =>
      let val thy = steps \<^theory> in
        S1.note out ("-- " ^ label);
        note_entries out thy;
        expect out thy label goal true;
        expect_index out thy label
      end);
  val _ =
    expect out ((entry #> equation) \<^theory>) "entry, equation, without the rule (control)" goal false;
end
\<close>

text \<open>An entry of which a premise alone is rewritten, where no fact in hand gives that premise: q1,
  which proves it, has a premise itself.  The premise of q2', registered after the addition, is
  told as a goal in its new form; that of q2 as it is written and in its form: one goal more\<close>

ML \<open>
local
  open Selector_Rule;
  val out = \<^theory>;
  val thy = (intro "q2" #> add "Pow_iff" #> intro "s1" #> intro "q1" #> intro "q2'") \<^theory>;
in
  val _ = S1.note out "-- a premise as a goal";
  val _ = note_entries out thy;
  val _ =
    expect_entry out thy "a premise as a goal" "sfm (sfq {x. x \<subseteq> ?A}) \<Longrightarrow> sfg (sgr ?A)" false;
  val _ = expect_goals out thy "a premise as a goal, in the old form" "sfg (sgr a)" 3;
  val _ = expect_goals out thy "a premise as a goal, in the new form" "sfg (sgt a)" 2;
end
\<close>

text \<open>r3: no value for S, so G3 is not proved, whichever of the two comes first\<close>

ML \<open>
local
  open Selector_Rule;
  val out = \<^theory>;
in
  val _ =
    [("r3 before", intro "r3" #> add "Pow_iff"), ("r3 after", add "Pow_iff" #> intro "r3")]
    |> List.app (fn (label, steps) =>
      let val thy = steps \<^theory> in
        S1.note out ("-- " ^ label);
        note_entries out thy;
        expect_entry out thy label "sfm (sfp {x. x \<in> ?S})" true;
        expect_entry out thy label "sfm (sfp {x. x \<subseteq> ?B})" false;
        expect out thy label "sfm (sfp {x. x \<in> Pow a})" true;
        expect out thy label "sfm (sfp {x. x \<subseteq> a})" false
      end);
  (*the remedy: the instance at Pow A, which r1 states, declared*)
  val _ =
    expect out ((intro "r3" #> add "Pow_iff" #> intro "r1") \<^theory>)
      "r3, its instance r1 declared" "sfm (sfp {x. x \<subseteq> a})" true;
end
\<close>

text \<open>The premise of r2 is an instance of r3 as it is written.  Registered before the addition r2
  keeps that premise and meets r3; registered after it r2 has the premise in the new form, which
  no value of S gives as it is read.  So the order decides what is proved: a cost that 32.9
  accepts, with the remedy above\<close>

ML \<open>
local
  open Selector_Rule;
  val out = \<^theory>;
  val pow = add "Pow_iff";
in
  val _ = S1.note out "-- r2 and r3";
  val _ =
    [("r3, r2, Pow_iff", intro "r3" #> intro "r2" #> pow, true),
     ("r2, r3, Pow_iff", intro "r2" #> intro "r3" #> pow, true),
     ("r2, Pow_iff, r3", intro "r2" #> pow #> intro "r3", true),
     ("r3, Pow_iff, r2", intro "r3" #> pow #> intro "r2", false),
     ("Pow_iff, r3, r2", pow #> intro "r3" #> intro "r2", false),
     ("Pow_iff, r2, r3", pow #> intro "r2" #> intro "r3", false)]
    |> List.app (fn (label, steps, proved) =>
      expect out (steps \<^theory>) label "sfg (sgp a)" proved);
end
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
