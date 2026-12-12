theory Merge_Lib1
  imports Concept.Concept
begin

text \<open>A library whose monoid has the symbol \<open>\<otimes>\<close> as \<open>infixl 70\<close>, and the addition \<open>+\<close>,
  which displaces \<open>plus\<close>.\<close>

concept 'a mono = mul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + add :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"

setup \<open>fn thy =>
  let
    fun term_of name = #term (the (find_first (fn e: Concept_Notation.own => #key e = name)
      (Concept_Notation.own_entries thy \<^const_name>\<open>mono\<close>)));
    fun sym name mx = Concept_Notation.declare_notation
      {concept = \<^const_name>\<open>mono\<close>, name = name, term = term_of name, mixfix = mx};
  in
    thy
    |> sym "mul" (Infixl (Input.string "\<otimes>", 70, Position.no_range))
    |> sym "add" (Infixl (Input.string "+", 65, Position.no_range))
  end\<close>

end
