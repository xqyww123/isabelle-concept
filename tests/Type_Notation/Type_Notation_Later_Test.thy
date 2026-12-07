(*a short name declared again in a later theory supersedes the earlier one*)
theory Type_Notation_Later_Test
  imports Type_Notation_Test
begin

context monoid begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "sq" = \<^typ>\<open>'a list\<close>)\<close>
type_synonym sq = "'a set"
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "sq" = \<^typ>\<open>'a set\<close>)\<close>
end

context group begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "sq" = \<^typ>\<open>'a set\<close>)\<close>
end

text \<open>a type of this theory with the name of a short name that Type_Notation_Other_Test declares:
  neither theory imports the other\<close>

typedecl oq

ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "oq" = Type (\<^type_name>\<open>oq\<close>, []))\<close>

text \<open>not where a descendant without a type of its own has the name with the earlier meaning\<close>

ML \<open>
  val _ = check (run_in \<^theory> "context monoid begin type_synonym sr = \"'a set\" end")
    (cat_lines
     ["The type name \"sr\" (line 1) is already bound to the type \"'a list\" in concept \"comm_group\", which inherits the names of concept \"monoid\"",
      "Please use a different name"]);
\<close>

end
