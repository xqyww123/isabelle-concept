theory Prefix_Record_B
  imports Prefix_Record_A
begin

text \<open>A block of prm in a later theory than its declaration that stores no theorem: only a
  named_theorems, whose fact is dynamic.\<close>

context prm begin
named_theorems prm_rules
end

end
