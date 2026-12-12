theory Indexed_Two_Reg
  imports Indexed_Two_Lib Concept.Concept
begin

text \<open>A template for \<open>\<oplus>\<close> registered where \<open>Indexed_Two_Lib\<close> is imported, at the library's
  priority 70; \<open>Indexed_Two_Merge_After\<close> merges it with the library again.\<close>

concept 'a rn = rnp :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"

setup \<open>fn thy =>
  let
    val term = #term (the (find_first (fn e: Concept_Notation.own => #key e = "rnp")
      (Concept_Notation.own_entries thy \<^const_name>\<open>rn\<close>)));
  in
    Concept_Notation.declare_notation {concept = \<^const_name>\<open>rn\<close>, name = "rnp", term = term,
      mixfix = Infixl (Input.string "\<oplus>", 70, Position.no_range)} thy
  end\<close>

end
