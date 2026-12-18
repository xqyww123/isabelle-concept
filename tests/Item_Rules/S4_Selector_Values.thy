(*Step 4 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md, item 4; 33.1): the values of
  the leaves of an instance, svm.one svi = 3, are fed into the completion with its source
  equations, as one declaration.  A rule that has a field on the structure completes to the
  field's value at the instance: the goals that the comparison check at instances found lost
  (concept E, 2026-12-13).  The rule before the instance and after it; two fields in one rule; a
  parameterized instance with a condition, whose values are fed under concept (svc ?n), as its
  rewrites would be; a leaf of an ancestor, read under the view of the major parent, and a leaf
  without a name, held by a view; a field whose value begins with a pattern gives no equation*)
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
    (map Thm.nprems_of (Concept_Type.instance_leaf_equations thy \<^const_name>\<open>svi\<close>) =
      [0, 0, 0] andalso
     map Thm.nprems_of (Concept_Type.instance_leaf_equations thy \<^const_name>\<open>svc\<close>) =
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
  (*the values of the leaves of svgi, read under the view of its major parent, and of svhi,
    held by its view w: what the declaration makes, and concept_fact on it*)
  val _ = made_check "Selector_Values, a leaf of an ancestor" \<^const_name>\<open>svgi\<close>
    "svt (svs (2 :: int))";
  val _ = S1.expect ctxt "Selector_Values, a leaf of an ancestor" "svt (svs (2 :: int))" true;
  val _ = made_check "Selector_Values, a leaf of an ancestor, two fields" \<^const_name>\<open>svgi\<close>
    "svt (wrz (insert 2 {0::int..7}))";
  val _ =
    S1.expect ctxt "Selector_Values, a leaf of an ancestor, two fields"
      "svt (wrz (insert 2 {0::int..7}))" true;
  val _ = made_check "Selector_Values, a leaf held by a view" \<^const_name>\<open>svhi\<close>
    "svt (svs (4 :: nat))";
  val _ = S1.expect ctxt "Selector_Values, a leaf held by a view" "svt (svs (4 :: nat))" true;
\<close>

ML \<open>
  (*of svp, the leaves carrier and one give their values; op, whose value begins with a
    pattern, none*)
  val heads =
    Concept_Type.instance_leaf_equations thy \<^const_name>\<open>svp\<close>
    |> map (Term.head_of o #1 o HOLogic.dest_eq o HOLogic.dest_Trueprop o Thm.concl_of);
  val _ = S1.pass thy
    (member (op =) (map dest_Const_name heads) \<^const_name>\<open>svm.one\<close> andalso
      not (member (op =) (map dest_Const_name heads) \<^const_name>\<open>svm.op\<close>))
    ["Selector_Values, a value that begins with a pattern gives no equation",
     "heads " ^ commas (map dest_Const_name heads)];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
