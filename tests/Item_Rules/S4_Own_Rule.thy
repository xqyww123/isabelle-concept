(*The completion at the declaration of an instance finds the rule of the instance and its theorem
  in the table (32.4 of CONCEPT_DESIGN_B_REASONING.md).  The instance of r at qr R I states
  ring (qr R I) ==> comm_group (group.sub (ring.add (qr R I)) (car (ring.add (qr R I)))): its
  equation for ring.add has the condition of the instance, cg (group.sub (ring.add R) I), which
  the theorem of qr gives of ring (qr R I).  So no completion is stored with ring.add (qr R I).
  And the goals told for a rule on qr R I handed over: its second premise and its conclusion ask
  for the condition of the same equation, which the first premise gives.  Where the second one
  is brought into its form without the first, it asks in vain, and the rule takes 198 goals*)
theory S4_Own_Rule
  imports S4_World
begin

ML \<open>S1.start \<^theory>\<close>

consts q_carrier :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set"  q_mult :: "('a \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a"

concept_instance (in group) qg: group
  where carrier = "q_carrier (carrier_struct.carrier \<S>) N"  mult = "q_mult (semigroup.mult \<S>)"
    one = "monoid.one \<S>"  inv = "group.inv \<S>"
  if normal: "cg (group.sub \<S> N)"
  for N :: "'a set"
  sorry

lemma r [concept_intro]:
  "ring R \<Longrightarrow> comm_group (group.sub (ring.add R) (carrier_struct.carrier R))" sorry

concept_instance (in ring) qr: ring
  where add = "group.qg (ring.add \<S>) I"  mult = "q_mult (semigroup.mult \<S>)"  one = "monoid.one \<S>"
  if ideal: "cg (group.sub (ring.add \<S>) I)"
  for I :: "'a set"
  sorry

ML \<open>
  val thy = \<^theory>;
  val made = S4.made_by_instance thy \<^const_name>\<open>ring.qr\<close>;
  val left_side = Proof_Context.read_term_pattern \<^context> "ring.add (ring.qr ?R ?I)";
  val (open_ones, others) =
    List.partition (exists_subterm (fn t => Pattern.matches thy (left_side, t))) made;
  val _ = List.app (fn p => S1.note thy ("  " ^ S1.show \<^context> p)) made;
  val _ = S1.pass thy (null open_ones andalso not (null others))
    ["Own_Rule, the completions of qr are in the simplified writing",
     "completions " ^ string_of_int (length made),
     "with the left side " ^ string_of_int (length open_ones)];
\<close>

ML \<open>
  val ctxt =
    \<^context> |> Proof_Context.add_fixes [(\<^binding>\<open>R\<close>, SOME \<^typ>\<open>int ring\<close>, NoSyn)] |> #2;
  val rule =
    S1.prop ctxt ("concept (ring.qr R I) \<Longrightarrow> comm_group (ring.add (ring.qr R I)) \<Longrightarrow> " ^
      "comm_group (group.sub (ring.add (ring.qr R I)) X)");
  val told = Unsynchronized.ref 0;
  val (ths, ctxt1) =
    Concept_Search.count_goals_for_tests told ctxt
    |> Assumption.add_assumes [Thm.cterm_of ctxt rule];
  val _ = Concept_Reasoner.extract_concepts ths ctxt1;
  val _ = S1.pass \<^theory> (! told = 4)
    ["Own_Rule, a rule on qr handed over", "goals told " ^ string_of_int (! told), "expected 4"];
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
