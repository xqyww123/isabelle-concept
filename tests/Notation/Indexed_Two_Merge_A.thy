theory Indexed_Two_Merge_A
  imports Concept.Concept
begin

text \<open>A concept library that gives \<open>\<oplus>\<close> a template, at 65, without seeing \<open>Indexed_Two_Lib\<close>.\<close>

concept 'a cn = cnp :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"

setup \<open>fn thy =>
  let
    val term = #term (the (find_first (fn e: Concept_Notation.own => #key e = "cnp")
      (Concept_Notation.own_entries thy \<^const_name>\<open>cn\<close>)));
  in
    Concept_Notation.declare_notation {concept = \<^const_name>\<open>cn\<close>, name = "cnp", term = term,
      mixfix = Infixl (Input.string "\<oplus>", 65, Position.no_range)} thy
  end\<close>

end
