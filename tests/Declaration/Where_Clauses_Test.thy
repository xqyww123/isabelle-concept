(*Concept_Package.concept_space and Concept_Type.where_clauses, from which the session "semantic
  concept" builds search keys of concepts (2026-12-13); Concept_Type.views_with_anonymous_leaves,
  by which TAT names a view in an error (2026-12-17)*)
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

text \<open>the views that hold a leaf of their parent that no where clause gives: in wc_two both M
  (mult, one) and G (inv); in wc_held G gives inv, and the leaves of its node that M gives are held
  by M, so only M; in wc_given every leaf of M is given; in wc_ext, with a major parent and no
  field, H gives every leaf, its node through the inherited M, which holds those leaves: only K\<close>

concept 'a wc_held = carrier :: "'a set"
  + M: "'a wc_mon" where carrier = carrier
  + G: "'a wc_grp" where wc_mon = M  inv = "\<lambda>x. x"

concept 'a wc_given = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + M: "'a wc_mon" where carrier = carrier  mult = mult  one = one

concept 'a wc_ext = "'a wc_two"
  + H: "'a wc_grp" where wc_mon = M  inv = "\<lambda>x. x"
  + K: "'a wc_grp" where wc_mon = M

ML \<open>
  val anonymous = Concept_Type.views_with_anonymous_leaves \<^theory>;
  val _ = \<^assert> (anonymous "Where_Clauses_Test.wc_two" = ["M", "G"]);
  val _ = \<^assert> (anonymous "Where_Clauses_Test.wc_held" = ["M"]);
  val _ = \<^assert> (anonymous "Where_Clauses_Test.wc_given" = []);
  val _ = \<^assert> (anonymous "Where_Clauses_Test.wc_ext" = ["K"]);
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

text \<open>a node equation that a written one makes gives no clause, also at a node without leaves:
  in wc_C the clause c = g of e makes one at z of e, by the clause f = z of wc_E\<close>

concept 'a wc_sg = carrier :: "'a set"
concept wc_fixed = s: "nat wc_sg" where carrier = "UNIV"
concept wc_F = f: wc_fixed + x :: nat
concept wc_E = z: wc_fixed + c: wc_F where f = z
concept wc_C = g: wc_F + e: wc_E where c = g

ML \<open>
  val _ =
    \<^assert>
      (map (apsnd (map #1)) (Concept_Type.where_clauses \<^theory> "Where_Clauses_Test.wc_C") =
        [("g", []), ("e", [["c"]])]);
\<close>

end
