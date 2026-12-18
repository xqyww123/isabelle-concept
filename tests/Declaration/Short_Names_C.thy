theory Short_Names_C
  imports Short_Names_B Short_Names_Side
begin

text \<open>In a later theory, a block of monoid opened again, a block of group and the context of an
  instance of monoid read by their short names what the blocks of monoid in Short_Names_B and
  Short_Names_Side store.\<close>

context monoid begin
lemma includes b shows "z0 = 0" by simp
lemma "0 = z0" by (rule z0_def [turned])
lemma [nt]: True by triv
ML_val \<open>\<^assert> (can (Proof_Context.get_thms \<^context>) "nt")\<close>
lemma True by m
end

context group begin
lemma "z0 = 0" including b by simp
lemma "0 = z0" by (rule z0_def [turned])
lemma [nt]: True apply triv done
ML_val \<open>\<^assert> (can (Proof_Context.get_thms \<^context>) "nt")\<close>
lemma True apply m done
end

(*the context of an instance: its lookup chain ends with that of its concept*)
concept_instance zm: monoid where carrier = "UNIV :: int set" (transparent)  one = "0" (transparent) by -

context zm begin
lemma "z0 = 0" including b by simp
lemma True by triv
lemma True by m
end

end
