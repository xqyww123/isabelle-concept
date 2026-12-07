(*a theory that has not seen the later declaration*)
theory Type_Notation_Other_Test
  imports Type_Notation_Test
begin

context monoid begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "sq" = \<^typ>\<open>'a list\<close>)\<close>
type_synonym oq = "'a option"
type_synonym sq = "'a option"
end

end
