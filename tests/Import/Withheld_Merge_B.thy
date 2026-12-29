(*a declaration joins the list of closed on the other side*)
theory Withheld_Merge_B
  imports Withheld_Template_Test
begin

declare (in ws) closed [iff]
declare (in ws) both [simp del]

end
