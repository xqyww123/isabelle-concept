(*the merge of two theories that have each declared a name again: both declarations count, the
  earlier one of both stays superseded, and a later declaration supersedes the two.  A short
  name of one theory and a type of the other with its name: the short name is read in the block,
  the type at the theory*)
theory Type_Notation_Join_Test
  imports Type_Notation_Later_Test Type_Notation_Other_Test
begin

text \<open>a descendant reads the name of its ancestor: the first line names the ancestor\<close>

context group begin
ML \<open>
  val _ = check (read_error \<^context> "sq")
    (cat_lines
     ["Ambiguous type name \"sq\": concept \"monoid\" binds it in both \"Type_Notation_Later_Test\" and \"Type_Notation_Other_Test\"",
      "Candidates:",
      "  'a set",
      "  'a option",
      "Please write one of the above candidate types",
      "Failed to parse type"]);
\<close>
end

context monoid begin
ML \<open>
  val _ = check (read_error \<^context> "sq")
    (cat_lines
     ["Ambiguous type name \"sq\": concept \"monoid\" binds it in both \"Type_Notation_Later_Test\" and \"Type_Notation_Other_Test\"",
      "Candidates:",
      "  'a set",
      "  'a option",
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

text \<open>one concept binds a short name in three theories that do not import each other: the first
  line names them all, in the order of the candidate lines; two of them, "both" (12.8, as 12.2).
  The theories are made here, each beside the others on this one\<close>

ML \<open>
  (*a theory with parents, made here and ended (Item_Rules/Items_Base.thy)*)
  fun child name parents f = Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));
  val a = TFree ("'a", \<^sort>\<open>type\<close>);
  fun short_name T thy =
    #2 (Concept_Type_Notation_Table.register_type_key
      {concept = monoid, key = \<^binding>\<open>tq\<close>, params = [], rhs = T, abbreviation = true} thy);
  val [mine, other, third] =
    [("Mine", \<^type_name>\<open>set\<close>), ("Other", \<^type_name>\<open>option\<close>), ("Third", \<^type_name>\<open>list\<close>)]
    |> map (fn (name, c) => child name [\<^theory>] (short_name (Type (c, [a]))));
  (*tq read by G, a structure of the type nat monoid*)
  fun tq_in thy = #2 (Concept_Type_Notation.read (Proof_Context.init_global thy) [G] ([], stand_in "tq" []));
  val _ = check (error_text tq_in (child "Three" [mine, other, third] I))
    (cat_lines
     ["Ambiguous type name \"tq\": concept \"monoid\" binds it in \"Mine\", \"Other\" and \"Third\"",
      "Candidates:",
      "  nat set",
      "  nat option",
      "  nat list",
      "Please write one of the above candidate types"]);
  val _ = check (error_text tq_in (child "Two" [mine, other] I))
    (cat_lines
     ["Ambiguous type name \"tq\": concept \"monoid\" binds it in both \"Mine\" and \"Other\"",
      "Candidates:",
      "  nat set",
      "  nat option",
      "Please write one of the above candidate types"]);
\<close>

end
