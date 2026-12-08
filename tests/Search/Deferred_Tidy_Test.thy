(*the walk of tidy after the change of 2026-12-07: a disjunction read at another opening of a
  wrapper of its shape is kept for the goals below and taken apart around a goal with
  alternatives none of which is proved; taking a disjunction apart stops at a branch whose
  theorem does not rest on it; a premise under a wrapper, once proved, is not walked again where
  the hypotheses of its theorem hold (concept_deferred_or_design_2026-12-07/judge.md, section 5)*)
theory Deferred_Tidy_Test
  imports Search_Tidy_Test
begin

text \<open>Theorems checked by tidied: the conditions ==> what the derivation leaves, no hypothesis
  left.  Each case on its own, so that one that raises does not hide the others.\<close>

ML \<open>
  val bool = \<^typ>\<open>bool\<close>;
  val _ = S.expect
   [(*the split must happen at a goal that can choose between its alternatives: each of them
      is proved under one branch only, through a sub-goal*)
    ("taken apart at the goal that chooses", "\<And>i. A i \<or> B i",
      attempt (fn () =>
        tidied (goal [by [under [("i", nat)] [] [by [c "A (i::nat)"], by [c "B (i::nat)"]],
          under [("ia", nat)] []
            [by [sub [by [c "A (ia::nat)"]]], by [sub [by [c "B (ia::nat)"]]]]]]))),
    (*the kept disjunction is carried below a further wrapper of another shape*)
    ("kept below a wrapper of another shape", "\<And>i. A i \<or> B i",
      attempt (fn () =>
        tidied (goal [by [under [("i", nat)] [] [by [c "A (i::nat)"], by [c "B (i::nat)"]],
          under [("ia", nat)] []
            [by [under [("b", bool)] [] [by [c "A (ia::nat)"], by [c "B (ia::nat)"]]]]]]))),
    (*kept disjunctions at two openings: the one at i read from ia, and C \<or> E needed at ia
      through a sub-goal of the first alternative, beside the disjunction of ia itself*)
    ("kept disjunctions at two openings, one needed through a sub-goal",
      "\<And>k. C k \<or> E k, \<And>ia. A ia \<or> B ia",
      attempt (fn () =>
        tidied (goal [by [under [("i", nat)] [] [by [c "A (i::nat)"], by [c "B (i::nat)"]],
          under [("k", nat)] [] [by [c "C (k::nat)"], by [c "E (k::nat)"]],
          under [("ia", nat)] []
            [by [c "A (ia::nat)", sub [by [c "C (ia::nat)"], by [c "E (ia::nat)"]]],
             by [c "B (ia::nat)"]]]]))),
    (*the branches of the kept disjunction are literals under wrappers: they are read at the
      wrappers below the goal where it is taken apart*)
    ("branches under wrappers, read after the split",
      "\<And>i. (\<forall>j. A i j) \<or> (\<forall>k. B i k)",
      attempt (fn () =>
        tidied (goal [by [under [("i", nat)] []
            [by [under [("j", bool)] [] [by [c "A (i::nat) (j::bool)"]]],
             by [under [("k", bool)] [] [by [c "B (i::nat) (k::bool)"]]]],
          under [("ia", nat)] []
            [by [under [("ja", bool)] [] [by [c "A (ia::nat) (ja::bool)"]]],
             by [under [("ka", bool)] [] [by [c "B (ia::nat) (ka::bool)"]]]]]]))),
    (*the premise under the wrapper is proved by X under the first branch of X \<or> Y; under the
      second that theorem does not hold, so the premise is walked again*)
    ("a proved premise taken again only where its hypotheses hold", "X \<or> Y",
      attempt (fn () =>
        tidied (goal [by [sub [by [c "X"], by [c "Y"]],
          under [("i", nat)] [] [by [c "X"], by [c "Y"]]]])))];
\<close>

text \<open>The walk within ten seconds each; the number of conditions is given.  Today's walk makes
  about 5 * 10^11, 8 * 10^6, 6 * 10^7 and 2^20 walks of a goal on these inputs, the new one about
  100 each.\<close>

ML \<open>
  (*a disjunction needed at each of d nested openings, the premise that needs it after the
    deeper ones, or before them*)
  fun level later k d =
    let
      val i = "i" ^ num k;
      val deeper = if k < d then [level later (k + 1) d] else [];
      val needs = [sub [by [c ("A (" ^ i ^ "::nat)")], by [c ("B (" ^ i ^ "::nat)")]]];
    in under [(i, nat)] [] [by (if later then deeper @ needs else needs @ deeper)] end;
  (*an alternative that is not proved under a branch, below d wrappers of the shape of one side
    by side*)
  fun failing q d = goal [by (map side (1 upto q) @ [sub [by [deep d 1], by [c "D"]]])];
  val side_ab = under [("s", nat)] [] [by [c "A (s::nat)"], by [c "B (s::nat)"]];
  (*the deeper level in an earlier alternative*)
  fun earlier k d =
    let
      val i = "k" ^ num k;
      val deeper = if k < d then [earlier (k + 1) d] else [];
    in
      under [(i, nat)] []
        [by (deeper @ [c "Z"]), by [c ("A (" ^ i ^ "::nat)")], by [c ("B (" ^ i ^ "::nat)")]]
    end;
  (*the deeper level inside a sub-goal inside a goal with alternatives that fails, beside an
    alternative E*)
  fun inside k d =
    let
      val i = "k" ^ num k;
      val deeper = if k < d then [inside (k + 1) d] else [];
    in
      under [(i, nat)] []
        [by [sub [by [sub [by (deeper @ [c ("A (" ^ i ^ "::nat)"), c "Z"])]],
                  by [c ("B (" ^ i ^ "::nat)"), c "Z"]]],
         by [c "E"]]
    end;
  val _ = S.expect
   [("needed at each of 24 nested, after the deeper ones", "1",
      walk (goal [by [level true 1 24]])),
    ("needed at each of 24 nested, before the deeper ones", "1",
      walk (goal [by [level false 1 24]])),
    ("an alternative that fails below 22 nested", "2", walk (failing 1 22)),
    ("the deeper level in an earlier alternative, 16 nested", "1",
      walk (goal [by [side_ab, earlier 1 16]])),
    ("the deeper level inside a sub-goal of a goal that fails, 20 nested", "2",
      walk (goal [by [side_ab, c "E", inside 1 20]]))];
\<close>

end
