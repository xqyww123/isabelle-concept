(*The mark of a completion (32.4 of CONCEPT_DESIGN_B_REASONING.md): a completion of an unsafe rule
  of the user stays unsafe, although the condition in front of it would make it safe*)
theory S0_Unsafe
  imports S0_World
begin

ML \<open>S0.start \<^theory>\<close>

definition wrap0 :: "'a monoid \<Rightarrow> nat \<Rightarrow> 'a monoid" where "wrap0 M n = M"
definition wrap2 :: "'a monoid \<Rightarrow> 'a monoid" where "wrap2 M = M"

text \<open>a rule of the user without "!": unsafe.  Its completion has the condition
  concept (cw ?n) in front and concludes on cw ?n, so the judgment at a declaration gives that
  premise, and would make it safe\<close>
lemma w0 [concept_intro]: "cmon (wrap0 M n)" sorry

concept_instance cw: monoid
  where carrier = "{0..n}" (transparent)  mult = "max" (transparent)  one = "0" (transparent)
  rewrites e: "wrap0 (cw n) 1 = cw n"
  if nonneg: "0 \<le> n"
  for n :: int
  sorry

ML \<open>
  local
    val ctxt = \<^context>;
    val thy = \<^theory>;
    val found =
      Concept_Reasoner.entries_for ctxt \<^prop>\<open>cmon (cw n)\<close>
      |> filter (fn {rule, ...}: Concept_Reasoner.entry =>
          Thm.nprems_of rule = 1 andalso
          (case Term.head_of (HOLogic.dest_Trueprop (Thm.concl_of rule)) of
            Const (c, _) => c = \<^const_name>\<open>cmon\<close>
          | _ => false));
    fun show_safety Concept_Reasoner.Unsafe = "unsafe"
      | show_safety Concept_Reasoner.Safe_By_User = "safe by the user"
      | show_safety Concept_Reasoner.Safe_By_System = "safe by the system";
    val observed = map (show_safety o #safety) found;
    val ok = observed = ["unsafe"];
  in
    val _ =
      S0.note thy ((if ok then "PASS" else "FAIL") ^
        " | the completion of an unsafe rule with the condition in front stays unsafe | " ^
        commas observed)
  end
\<close>

ML \<open>S0.finish \<^theory>\<close>

end
