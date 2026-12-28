(*A part that a step of a traversal gives and that its own concept premise gives is nothing
  (step_leaf), also where the match of the premise's reading binds a variable to its eta
  expansion: the premise comm_group (prr Bd (\<lambda>i. Suc (?x i)) ?x) has ?x first under a
  binder.  rz, an extraction rule on the relation relz, gives on relz (prr Bd ...) the part
  comm_group (prr Bd ...) \<Longrightarrow> comm_group (prr Bd ...): handed over, nothing is put.  rw,
  the same with ?x bare first, is the control.  Read as the tests of the own steps read a
  hand-over (Own_Steps_Base); what the hand-overs leave goes to given_by_premise_eta.out*)
theory Given_By_Premise_Eta
  imports Own_Steps_Base
begin

axiomatization prr :: "'a bag \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> 'a group"
  and prq :: "'a bag \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> 'a group"
  and relz :: "'a group \<Rightarrow> bool" and relw :: "'a group \<Rightarrow> bool"
  and Bd :: "int bag" and Be :: "int bag"

axiomatization
  where rz: "relz (prr B (\<lambda>i. Suc (F i)) F) \<Longrightarrow>
      comm_group (prr B (\<lambda>i. Suc (F i)) F) \<Longrightarrow> comm_group (prr B (\<lambda>i. Suc (F i)) F)"
    and rw: "relw (prq B F (\<lambda>i. Suc (F i))) \<Longrightarrow>
      comm_group (prq B F (\<lambda>i. Suc (F i))) \<Longrightarrow> comm_group (prq B F (\<lambda>i. Suc (F i)))"

declare rz [concept_extraction] and rw [concept_extraction]

lemma True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "given_by_premise_eta.out";
    val _ =
      [("the variable first under a binder", "\<forall>F. relz (prr Bd (\<lambda>i. Suc (F i)) F)"),
       ("the variable first bare", "\<forall>F. relw (prq Be F (\<lambda>i. Suc (F i)))")]
      |> List.app (fn (what, s) =>
        let val seen = OS.hand note what 100 s \<^context> in
          check (what ^ ": the part is given by its premise, nothing is put") (null (#new seen))
        end);
    val _ = finish ();
  \<close>
  show True ..
qed

end
