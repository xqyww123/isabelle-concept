theory Indexed_Merge_A
  imports Concept.Concept
begin

text \<open>A concept library that gives \<open>\<odot>\<close> a template without seeing the indexed library: in a
  theory that imports both, the indexed production comes back by the merge.\<close>

concept 'a cmag = cop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"

setup \<open>fn thy =>
  let
    val term = #term (the (find_first (fn e: Concept_Notation.own => #key e = "cop")
      (Concept_Notation.own_entries thy \<^const_name>\<open>cmag\<close>)));
  in
    Concept_Notation.declare_notation {concept = \<^const_name>\<open>cmag\<close>, name = "cop", term = term,
      mixfix = Infixl (Input.string "\<odot>", 65, Position.no_range)} thy
  end\<close>

end
