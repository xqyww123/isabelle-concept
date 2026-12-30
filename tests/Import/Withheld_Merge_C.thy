(*the two merged: the template rules of both, until the list next changes; then one with the
  declarations of both*)
theory Withheld_Merge_C
  imports Withheld_Merge_A Withheld_Merge_B
begin

ML \<open>closed_lists "merged: the rule of each side" \<^context> [["intro"], ["simp", "intro", "iff"]]\<close>

declare (in ws) closed [elim]
declare (in ws) both [intro]

ML \<open>closed_lists "the next change: one rule" \<^context> [["intro", "simp", "iff", "elim"]]\<close>

ML \<open>
val _ = WT.registers "a deletion of one side stays behind its addition" \<^context>
  "wR ?H (ws.mult (wm.ws (wg.wm ?S)) (ws.mult"
  [("ws.both", 1, ["iff", "simp del", "intro"])];
\<close>

end
