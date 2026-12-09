theory Composite_Name_Base
  imports Concept.Concept
begin

text \<open>the lower part of a major chain on which another theory tries to declare a concept "dup"
  again (Composite_Name_Dup_Test)\<close>

concept 'a dup = da :: 'a
concept 'a mid = "'a dup" + dm :: 'a

end
