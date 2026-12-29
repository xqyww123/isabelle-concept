(*the other side, without part*)
theory Merge3_B
  imports Merge3_Base
begin

text \<open>a site that this side alone has, which reads the table of w3\<close>

concept_instance wb: w3
  where carrier = "{5::nat}" (transparent)
  by -

end
