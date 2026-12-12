theory Merge_Lib2
  imports Concept.Concept
begin

text \<open>Another library: its lattice has the symbol \<open>\<otimes>\<close> as \<open>infixr 65\<close>.\<close>

concept 'a latt = meet :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"

setup \<open>fn thy =>
  let
    val term = #term (the (find_first (fn e: Concept_Notation.own => #key e = "meet")
      (Concept_Notation.own_entries thy \<^const_name>\<open>latt\<close>)));
  in
    Concept_Notation.declare_notation {concept = \<^const_name>\<open>latt\<close>, name = "meet", term = term,
      mixfix = Infixr (Input.string "\<otimes>", 65, Position.no_range)} thy
  end\<close>

context latt
begin
ML \<open>
val _ =
  if Syntax.read_term \<^context> "a \<otimes> b \<otimes> c" aconv Syntax.read_term \<^context> "latt.meet \<S> a (latt.meet \<S> b c)"
  then () else error "Merge_Lib2: failed: infixr here"
\<close>
end

end
