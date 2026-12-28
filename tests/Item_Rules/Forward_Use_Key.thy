(*The use of a forward-use rule at an item with a premise of its own that the activation passes
  over is recorded under the proposition of the item's theorem (31.4 of
  CONCEPT_DESIGN_B_REASONING.md), so that another route to the same theorem does not use the rule
  again.  fam's item fm has the premise i \<in> members; cg_tp acts on comm_group, and fam_sub
  gives the item's proposition as a product.  Handed over with a long equation beside it, so
  that the count, not the size of the theorems, decides where the limit stops: at the limits 3
  and 4 the work fits, as a use counted twice would not.  Read as the tests of the own steps read
  a hand-over (Own_Steps_Base); what the hand-overs leave goes to forward_use_key.out*)
theory Forward_Use_Key
  imports Own_Steps_Base
begin

concept 'a fam = members :: "nat set" + sub :: "nat \<Rightarrow> 'a group"
  + assumes fm: "i \<in> members \<Longrightarrow> comm_group (sub i)"

axiomatization
  where cg_tp: "Items_Base.comm_group G \<Longrightarrow> tp G"
    and fam_sub: "fam S \<Longrightarrow> i \<in> fam.members S \<Longrightarrow> Items_Base.comm_group (fam.sub S i)"

declare cg_tp [concept_extraction] and fam_sub [concept_extraction]

lemma
  fixes F :: "nat \<Rightarrow> 'a fam"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_key.out";
    val fact =
      "(\<forall>a. fam (F a)) \<and> n0 + n0 + n0 + n0 + n0 + n0 + n0 + n0 + n0 + n0 + n0 + n0 + n0 + n0 = " ^
        "n2 + n2 + n2 + n2 + n2 + n2 + n2 + n2 + n2 + n2 + n2 + n2 + n2 + n2";
    val _ = [3, 4] |> List.app (fn n =>
      let val seen = OS.hand note "the fact" n fact \<^context> in
        check ("at " ^ string_of_int n ^ ": no limit's line, no piece left, no fact capped")
          (not (OS.limit_line seen) andalso OS.no_pieces seen andalso null (#capped seen))
      end);
    val _ = finish ();
  \<close>
  show True ..
qed

end
