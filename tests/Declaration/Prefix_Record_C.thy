theory Prefix_Record_C
  imports Prefix_Record_B
begin

text \<open>A block of prm in a later theory still finds the dynamic fact of Prefix_Record_B by its
  short name: the prefix of a block is recorded where the block is opened, whatever it stores.\<close>

context prm begin
ML_val \<open>\<^assert> (can (Proof_Context.get_thms \<^context>) "prm_rules")\<close>
end

end
