theory Short_Names_Side
  imports Short_Names_A "HOL-Eisbach.Eisbach"
begin

text \<open>In an open block of group, a method stored in monoid by (in monoid).  After that command the
  block of group is made again from the theory, and reads the method by its short name.\<close>

(*written inside the open block: a command with (in ...) is accepted there, since a block opened
  without includes can be made again (Named_Target.exit_global_reinitialize)*)
context group begin
method (in monoid) m = simp
lemma True by m
end

end
