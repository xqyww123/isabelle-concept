(*Concept_Package.concept_space and Concept_Type.where_clauses, from which the session "semantic
  concept" builds search keys of concepts (2026-12-13)*)
theory Where_Clauses_Test
  imports Concept.Concept
begin

concept 'a wc_mon = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a wc_grp = "'a wc_mon" + inv :: "'a \<Rightarrow> 'a"

text \<open>two views with a qualifier: the clause of M gives a leaf, that of G gives a node as a whole
  by M.  The leaves that no clause gives, mult and one of M and inv of G, give no clause\<close>

concept 'a wc_two = carrier :: "'a set"
  + M: "'a wc_mon" where carrier = carrier
  + G: "'a wc_grp" where wc_mon = M

ML \<open>
  val space = Concept_Package.concept_space \<^theory>;
  val _ = \<^assert> (Name_Space.intern space "wc_two" = "Where_Clauses_Test.wc_two");
  val _ =
    \<^assert> (#theory_long_name (Name_Space.the_entry space "Where_Clauses_Test.wc_two") =
      "Concept_Declaration_Test.Where_Clauses_Test");

  val clauses = Concept_Type.where_clauses \<^theory> "Where_Clauses_Test.wc_two";
  val S = Free ("\<S>", \<^typ>\<open>'a wc_two\<close>);
  val _ = \<^assert> (map (apsnd (map #1)) clauses = [("M", [["carrier"]]), ("G", [["wc_mon"]])]);
  val _ =
    \<^assert> (map (map #2 o #2) clauses =
      [[Const (\<^const_name>\<open>wc_two.carrier\<close>, \<^typ>\<open>'a wc_two \<Rightarrow> 'a set\<close>) $ S],
       [Const (\<^const_name>\<open>wc_two.M\<close>, \<^typ>\<open>'a wc_two \<Rightarrow> 'a wc_mon\<close>) $ S]]);
\<close>

text \<open>in the block of the concept, the values print as they are written\<close>

context wc_two
begin

ML \<open>
  fun print t =
    Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term \<^context>) t);
  val _ =
    \<^assert> (map (apsnd (map (apsnd print))) clauses =
      [("M", [(["carrier"], "carrier")]), ("G", [(["wc_mon"], "M")])]);
\<close>

end

end
