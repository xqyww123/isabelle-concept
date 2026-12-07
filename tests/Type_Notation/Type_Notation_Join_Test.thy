(*the merge of two theories that have each declared a name again: both declarations count, the
  earlier one of both stays superseded, and a later declaration supersedes the two.  A short
  name of one theory and a type of the other with its name: the short name is read in the block,
  the type at the theory*)
theory Type_Notation_Join_Test
  imports Type_Notation_Later_Test Type_Notation_Other_Test
begin

context monoid begin
ML \<open>
  val _ = check (read_error \<^context> "sq")
    (cat_lines
     ["Ambiguous type name \"sq\"",
      "Candidates:",
      "  'a set       (from \"monoid \<S>\")",
      "  'a option    (from \"monoid \<S>\")",
      "Please write one of the above candidate types",
      "Failed to parse type"]);
  val _ = \<^assert> (Syntax.read_typ \<^context> "oq" = \<^typ>\<open>'a option\<close>);
  val _ = \<^assert> (Syntax.read_typ \<^context> "q" = \<^typ>\<open>'a list\<close>);
\<close>
type_synonym sq = "'a \<times> 'a"
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "sq" = \<^typ>\<open>'a \<times> 'a\<close>)\<close>
end

ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "oq" =
    Type (\<^type_name>\<open>Type_Notation_Later_Test.oq\<close>, []));
\<close>

end
