(*Step 4 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 4; 33.1): the values of
  the fields of an instance, svm.one svi = 3, are fed into the completion with its source
  equations, as one declaration.  A rule that has a field on the structure completes to the
  field's value at the instance: the goals that the comparison check at instances found lost
  (concept E, 2026-12-13).  The rule before the instance and after it; two fields in one rule; a
  parameterized instance with a condition, whose values are fed under concept (svc ?n), as its
  rewrites would be; a field of an ancestor, read under the view of the major parent, and a field
  without a name, held by a view; a field whose value begins with a pattern gives no equation.
  What a value completes is not stored where a concept premise has a variable that neither the
  conclusion nor a condition has (33.1): a nested instance whose carrier is its parameter, as in
  T3 of concept_E_import/intro_depth_2026-12-18/ruling.md; a type variable alone.  Nor is the
  simplified shape of what it completes, where that shape leaves a parameter without value*)
theory S4_Selector_Values
  imports S4_World
begin

ML \<open>S1.start \<^theory>\<close>

concept 'a svm = carrier :: "'a set" + one :: 'a + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a svt = carrier :: "'a set"

consts svs :: "'a \<Rightarrow> 'a svt"
consts wrz :: "'a set \<Rightarrow> 'a svt"

lemma (in svm) sv_one [concept_intro]: "svt (svs (svm.one \<S>))" sorry
lemma (in svm) sv_ins [concept_intro]: "svt (wrz (insert (svm.one \<S>) (svm.carrier \<S>)))" sorry

concept_instance svi: svm where carrier = "{0::nat..5}" (transparent)  one = "3" (transparent)  op = "(+)" (transparent) sorry

concept_instance svc: svm where carrier = "{0..n}" (transparent)  one = "0" (transparent)  op = "(+)" (transparent)
  if c: "n < 100"
  for n :: nat
  sorry

lemma (in svm) sv_late [concept_intro]: "svt (wrz (svm.carrier \<S>))" sorry

concept 'a svg = "'a svm" + inv :: "'a \<Rightarrow> 'a"
concept_instance svgi: svg where carrier = "{0::int..7}" (transparent)  one = "2" (transparent)  op = "(+)" (transparent)  inv = "uminus" (transparent) sorry

concept 'a svh = carrier :: "'a set" + w: "'a svm" where carrier = carrier
concept_instance svhi: svh where carrier = "{1::nat}" (transparent)  w.one = "4" (transparent)  w.op = "(+)" (transparent) sorry

concept_instance svp: svm
  where carrier = "UNIV :: (nat \<times> nat) set" (transparent)  one = "(0, 0)" (transparent)
    op = "\<lambda>(a, b) (c, d). (a + c, b + d)" (transparent)
  sorry

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  (*the entries that the declaration of the instance has made with this conclusion*)
  fun made name s = S4.with_conclusion thy ctxt s (S4.made_by_instance thy name);
  fun made_check label name s =
    S1.pass thy (not (null (made name s))) [label ^ ", made by the instance: " ^ s];
\<close>

ML \<open>S4.check \<^context> "Selector_Values, rule first" \<^const_name>\<open>svi\<close>
  "svt (svs (svm.one svi))" "svt (svs (3 :: nat))"\<close>
ML \<open>made_check "Selector_Values, rule first" \<^const_name>\<open>svi\<close> "svt (svs (3 :: nat))"\<close>

ML \<open>S4.check \<^context> "Selector_Values, two fields" \<^const_name>\<open>svi\<close>
  "svt (wrz (insert (svm.one svi) (svm.carrier svi)))" "svt (wrz (insert 3 {0::nat..5}))"\<close>
ML \<open>made_check "Selector_Values, two fields" \<^const_name>\<open>svi\<close>
  "svt (wrz (insert 3 {0::nat..5}))"\<close>

ML \<open>S4.check \<^context> "Selector_Values, rule last" \<^const_name>\<open>svi\<close>
  "svt (wrz (svm.carrier svi))" "svt (wrz {0::nat..5})"\<close>
ML \<open>made_check "Selector_Values, rule last" \<^const_name>\<open>svi\<close> "svt (wrz {0::nat..5})"\<close>

ML \<open>
  (*the values of svi have no premise; those of svc have concept (svc ?n), which leaves the
    condition*)
  val _ = S1.pass thy
    (map Thm.nprems_of (Concept_Type.instance_field_equations thy \<^const_name>\<open>svi\<close>) =
      [0, 0, 0] andalso
     map Thm.nprems_of (Concept_Type.instance_field_equations thy \<^const_name>\<open>svc\<close>) =
      [1, 1, 1])
    ["Selector_Values, the values of svi without premises, those of svc under concept (svc ?n)"];
  val _ = made_check "Selector_Values, a condition" \<^const_name>\<open>svc\<close>
    "svt (wrz (insert 0 {0..?n::nat}))";
  (*the completion puts concept (svc ?n) first, as a condition*)
  val ck = S1.prop ctxt "concept (svc ?n)";
  val made_c = made \<^const_name>\<open>svc\<close> "svt (wrz (insert 0 {0..?n::nat}))";
  fun condition_first p =
    (case Logic.strip_imp_prems p of q :: _ => Pattern.matches thy (ck, q) | [] => false);
  val _ = S1.pass thy (not (null made_c) andalso forall condition_first made_c)
    ["Selector_Values, a condition: concept (svc ?n) first in what the values of svc complete",
     "entries " ^ string_of_int (length made_c)];
  val observed = S1.proves ctxt "svt (wrz (insert 0 {0..n::nat}))";
  val _ = S1.pass thy (observed = "left: n < 100")
    ["Selector_Values, a condition: svt (wrz (insert 0 {0..n}))", "observed=" ^ observed];
\<close>

ML \<open>
  (*the values of the fields of svgi, read under the view of its major parent, and of svhi,
    held by its view w: what the declaration makes, and concept_fact on it*)
  val _ = made_check "Selector_Values, a field of an ancestor" \<^const_name>\<open>svgi\<close>
    "svt (svs (2 :: int))";
  val _ = S1.expect ctxt "Selector_Values, a field of an ancestor" "svt (svs (2 :: int))" true;
  val _ = made_check "Selector_Values, a field of an ancestor, two fields" \<^const_name>\<open>svgi\<close>
    "svt (wrz (insert 2 {0::int..7}))";
  val _ =
    S1.expect ctxt "Selector_Values, a field of an ancestor, two fields"
      "svt (wrz (insert 2 {0::int..7}))" true;
  val _ = made_check "Selector_Values, a field held by a view" \<^const_name>\<open>svhi\<close>
    "svt (svs (4 :: nat))";
  val _ = S1.expect ctxt "Selector_Values, a field held by a view" "svt (svs (4 :: nat))" true;
\<close>

ML \<open>
  (*of svp, the fields carrier and one give their values; op, whose value begins with a
    pattern, none*)
  val heads =
    Concept_Type.instance_field_equations thy \<^const_name>\<open>svp\<close>
    |> map (Term.head_of o #1 o HOLogic.dest_eq o HOLogic.dest_Trueprop o Thm.concl_of);
  val _ = S1.pass thy
    (member (op =) (map dest_Const_name heads) \<^const_name>\<open>svm.one\<close> andalso
      not (member (op =) (map dest_Const_name heads) \<^const_name>\<open>svm.op\<close>))
    ["Selector_Values, a value that begins with a pattern gives no equation",
     "heads " ^ commas (map dest_Const_name heads)];
\<close>

consts wrn :: "'a set \<Rightarrow> 'a svt"  wrq :: "'a set \<Rightarrow> 'a svt"
  wrh :: "'a set \<Rightarrow> 'a svt \<Rightarrow> 'a svt"

lemma (in svt) sn_w [concept_intro]: "svt (wrn (svt.carrier \<S>))" sorry
lemma (in svt) sn_h [concept_intro]: "svt (wrh (svt.carrier \<S>) \<S>)" sorry

ML \<open>
  (*the result of concept_fact on a goal, and the goals that the call counts*)
  fun counted ctxt s =
    let
      val goals = Unsynchronized.ref 0;
      val observed = S1.proves (Concept_Search.count_goals_for_tests goals ctxt) s;
    in (observed, ! goals) end;
  val wrn_goal = "svt (wrn (X :: nat set))";
  val before_svn = counted \<^context> wrn_goal;
\<close>

concept_instance (in svm) svn: svt
  where carrier = H (transparent)
  if s: "H \<subseteq> svm.carrier \<S>"
  for H :: "'a set"
  sorry

ML \<open>
  (*the value of the carrier of svn completes sn_w to concept (svm.svn ?S ?H) ==>
    svt (svm.svn ?S ?H) ==> svt (wrn ?H), whose concept premises alone have the host ?S: not
    stored, so the goal on wrn counts the goals that it counted before svn.  A fact about svn in
    hand proves it neither way (8.1).  sn_h, whose conclusion keeps svn, is completed (control)*)
  val thy = \<^theory>;
  val ctxt = \<^context>;
  fun made_by_svn s =
    S4.with_conclusion thy ctxt s (S4.made_by_instance thy \<^const_name>\<open>svm.svn\<close>);
  val made_wrn = made_by_svn "svt (wrn ?H)";
  val _ =
    S1.pass thy (null made_wrn andalso not (null (made_by_svn "svt (wrh ?H (svm.svn ?S ?H))")))
    ["Selector_Values, a nested instance whose carrier is its parameter: what that value " ^
      "completes is not stored, unless the conclusion keeps the host (control)",
     "entries " ^ string_of_int (length made_wrn)];
  val after_svn = counted ctxt wrn_goal;
  fun shown (observed, goals) = observed ^ ", goals " ^ string_of_int goals;
  val _ = S1.pass thy (after_svn = before_svn andalso #1 after_svn <> "proved")
    ["Selector_Values, a nested instance: " ^ wrn_goal ^ " as before svn",
     "before " ^ shown before_svn, "after " ^ shown after_svn];
  val _ = S1.expect ctxt "Selector_Values, a nested instance, its fact in hand"
    "concept (svm.svn (Ga :: nat svm) X) \<Longrightarrow> svt (wrn X)" false;
\<close>

concept ('a, 'b) svq = carrier :: "'a set" + other :: "'b set"

lemma (in svq) sq_w [concept_intro]: "svt (wrq (svq.carrier \<S>))" sorry
lemma (in svq) sq_o [concept_intro]: "svt (wrq (svq.other \<S>))" sorry

concept_instance svqb: "(nat, 'b) svq" where carrier = "{0::nat..2}" (transparent)  other = "UNIV" (transparent) sorry

ML \<open>
  (*the value of the carrier of svqb completes sq_w to svq svqb ==> svt (wrq {0..2}), whose
    premise alone has the type variable of svqb: not stored.  sq_o, whose conclusion keeps it,
    is completed (control)*)
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val _ = S1.pass thy
    (not (S4.has_conclusion thy ctxt "svt (wrq {0::nat..2})") andalso
      S4.has_conclusion thy ctxt "svt (wrq (UNIV :: 'b set))")
    ["Selector_Values, a type variable alone: what the value of svqb completes is not stored, " ^
      "unless the conclusion keeps the type variable (control)"];
\<close>

consts svk :: "'a \<Rightarrow> 'a set \<Rightarrow> 'a set"
lemma svk_drop [simp]: "svk x A = A" sorry
lemma (in svm) sv_k [concept_intro]: "svt (wrz (svk (svm.one \<S>) (svm.carrier \<S>)))" sorry

concept_instance svz: svm where carrier = "{0::int..5}" (transparent)  one = "n" (transparent)  op = "(+)" (transparent)
  for n :: int sorry

ML \<open>
  (*the value of one of svz completes sv_k to svm (svz ?n) ==> svt (wrz (svk ?n {0..5})),
    stored; its simplified shape svm (svz ?n) ==> svt (wrz {0..5}) leaves ?n without value:
    not stored (33.1)*)
  val thy = \<^theory>;
  val ctxt = \<^context>;
  fun made_by_svz s =
    S4.with_conclusion thy ctxt s (S4.made_by_instance thy \<^const_name>\<open>svz\<close>);
  val _ = S1.pass thy
    (not (null (made_by_svz "svt (wrz (svk ?n {0::int..5}))")) andalso
      null (made_by_svz "svt (wrz {0::int..5})"))
    ["Selector_Values, a simplified shape: what svz completes is stored, its shape that leaves " ^
      "the parameter without value is not"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
