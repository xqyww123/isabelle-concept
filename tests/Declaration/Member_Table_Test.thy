(*the table of the members of the families by their names a.D (CONCEPT_C_INSTANCE_PLAN.md 5.6,
  "不占任何节点的成员也要查"; the texts of 10.1): what it keeps, and the merge of theories that
  disagree on the member of a name, alone or together with the provider of a node*)
theory Member_Table_Test
  imports Family_Test
begin

ML \<open>
structure MT =
struct
  (*the cases whose actual text is not the expected one, each with that text*)
  fun expect cases =
    (case filter (fn (_, expected, actual) => actual <> expected) cases of
      [] => ()
    | bad => error (cat_lines (maps (fn (name, _, actual) => [name ^ ":", actual]) bad)));
  (*a theory with parents, made here and ended*)
  fun child name parents f =
    Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));
  (*what merging the theories says*)
  fun merged thys =
    (ignore (Theory.begin_theory ("M", Position.none) thys); "no error")
      handle ERROR msg => Protocol_Message.clean_output msg;
  val monoid = \<^type_name>\<open>monoid\<close>;
  val group = \<^type_name>\<open>group\<close>;
  val comm_group = "Type_Layer_Test.comm_group";
  (*a member of a family, of a concept, with its head, declared at a line*)
  fun add family concept head line =
    Concept_Type.add_member
      {family = family, concept = concept, head = head, pos = Position.line line,
       major_clauses = []};
  fun own concept c line = add "s" concept (Concept_Type.Own c) line;
  fun continued concept c line = add "s" concept (Concept_Type.Continued c) line;
  (*the member f.D of the family f, defined with the clauses, providing the nodes that nothing
    provides yet, and in the table*)
  fun node family concept clauses line thy =
    let
      val ({instance = {name, ...}, ...}, thy') =
        I.def true (family, Long_Name.base_name concept) ([I.intT], concept) clauses thy;
    in add family concept (Concept_Type.Own name) line thy' end;
  val monoid_clauses = [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0")];
  val group_clauses = monoid_clauses @ [("inv", "uminus")];
end
\<close>


section \<open>What the table keeps\<close>

ML \<open>
  val thy = \<^theory> |> MT.own MT.comm_group "c0" 3;
  val _ = \<^assert> (Concept_Type.member_name "s" MT.comm_group = "s.comm_group");
  val _ = \<^assert> (Option.map #head (Concept_Type.get_member thy "s.comm_group") =
    SOME (Concept_Type.Own "c0"));
  val _ = \<^assert> (is_none (Concept_Type.get_member thy "s.monoid"));
  val _ = \<^assert> (map #1 (Concept_Type.members thy) = ["s.comm_group"]);
\<close>


section \<open>Merging theories that disagree on a name\<close>

text \<open>Members of different names are merged: each name keeps its member (mutant: the table of
  one theory kept alone).  One member reached along two imports is no disagreement: its own
  constant, or no constant and declared in one theory.  Two members of one name are: two
  constants, two declarations without a constant in two theories, or one of each.  The members
  here provide no node.\<close>

ML \<open>
  val base = \<^theory>;
  val with_own = MT.child "Own_Base" [base] (MT.own MT.comm_group "c0" 1);
  val with_continued = MT.child "Continued_Base" [base] (MT.continued MT.comm_group "c0" 1);
  val both =
    Theory.begin_theory ("M", Position.none)
      [MT.child "A" [base] (MT.own MT.comm_group "c1" 1),
       MT.child "B" [base] (MT.own MT.monoid "d1" 2)];
  val cg = "\"s.comm_group\"";
  val _ = MT.expect
   [("the names of two theories", "s.comm_group: c1, s.monoid: d1",
      commas (sort_by #1 (Concept_Type.members both) |> map (fn (name, {head, ...}) =>
        name ^ ": " ^ (case head of Concept_Type.Own c => c | Concept_Type.Continued c => c)))),
    ("one constant along two imports", "no error",
      MT.merged [MT.child "A" [with_own] I, MT.child "B" [with_own] I]),
    ("one declaration without a constant along two imports", "no error",
      MT.merged [MT.child "A" [with_continued] I, MT.child "B" [with_continued] I]),
    ("two constants",
      "Cannot merge theories \"A\" and \"B\": they disagree on " ^ cg ^ "\n" ^
      "  \"A\" uses " ^ cg ^ " (line 1) defined in \"A\"\n" ^
      "  \"B\" uses " ^ cg ^ " (line 2) defined in \"B\"\n" ^
      "You must define " ^ cg ^ " only once, in a theory that both \"A\" and \"B\" import",
      MT.merged [MT.child "A" [base] (MT.own MT.comm_group "c1" 1),
        MT.child "B" [base] (MT.own MT.comm_group "c2" 2)]),
    ("no constant, declared in two theories",
      "Cannot merge theories \"A\" and \"B\": they disagree on " ^ cg ^ "\n" ^
      "  \"A\" uses " ^ cg ^ " (line 1) defined in \"A\"\n" ^
      "  \"B\" uses " ^ cg ^ " (line 2) defined in \"B\"\n" ^
      "You must define " ^ cg ^ " only once, in a theory that both \"A\" and \"B\" import",
      MT.merged [MT.child "A" [base] (MT.continued MT.comm_group "c0" 1),
        MT.child "B" [base] (MT.continued MT.comm_group "c0" 2)]),
    (*the line of a theory names where its member is defined, an ancestor here*)
    ("a constant and a declaration without one",
      "Cannot merge theories \"A\" and \"B\": they disagree on " ^ cg ^ "\n" ^
      "  \"A\" uses " ^ cg ^ " (line 1) defined in \"Own_Base\"\n" ^
      "  \"B\" uses " ^ cg ^ " (line 2) defined in \"B\"\n" ^
      "You must define " ^ cg ^ " only once, in a theory that both \"A\" and \"B\" import",
      MT.merged [MT.child "A" [with_own] I,
        MT.child "B" [base] (MT.continued MT.comm_group "c0" 2)]),
    ("two names",
      "Cannot merge theories \"A\" and \"B\": they disagree on 2 names\n" ^
      "  " ^ cg ^ "\n" ^
      "    \"A\" uses " ^ cg ^ " (line 1) defined in \"A\"\n" ^
      "    \"B\" uses " ^ cg ^ " (line 3) defined in \"B\"\n" ^
      "  \"s.monoid\"\n" ^
      "    \"A\" uses \"s.monoid\" (line 2) defined in \"A\"\n" ^
      "    \"B\" uses \"s.monoid\" (line 4) defined in \"B\"\n" ^
      "You must define each name only once, in a theory that both \"A\" and \"B\" import",
      MT.merged
       [MT.child "A" [base] (MT.own MT.comm_group "c1" 1 #> MT.own MT.monoid "d1" 2),
        MT.child "B" [base] (MT.own MT.comm_group "c2" 3 #> MT.own MT.monoid "d2" 4)]),
    ("three theories",
      "Cannot merge theories \"A\", \"B\" and \"C\": they disagree on " ^ cg ^ "\n" ^
      "  \"A\" uses " ^ cg ^ " (line 1) defined in \"A\"\n" ^
      "  \"B\" uses " ^ cg ^ " (line 2) defined in \"B\"\n" ^
      "  \"C\" uses " ^ cg ^ " (line 3) defined in \"C\"\n" ^
      "You must define " ^ cg ^ " only once, in a theory that \"A\", \"B\" and \"C\" all import",
      MT.merged [MT.child "A" [base] (MT.own MT.comm_group "c1" 1),
        MT.child "B" [base] (MT.own MT.comm_group "c2" 2),
        MT.child "C" [base] (MT.own MT.comm_group "c3" 3)])]
\<close>


section \<open>Names together with nodes\<close>

text \<open>A name is not listed where a disagreement on a node lists its members in full, as the
  providers in the line of each theory, at the type of those members: two theories that each
  define n.monoid disagree on the monoid part of the family n alone.  Neither condition alone
  does: n.comm_group, a refinement of group, has the type of the group node, whose lines name
  n.group; other.group, a refinement of monoid with the base name of group, makes B's n.group
  the provider of the monoid node, whose type is not that of A's n.group.  Other names join
  the disagreements on nodes in one report.\<close>

setup \<open>
  Concept_Type.declare {no_type_reuse = false,
    name = Binding.qualify true "other" \<^binding>\<open>group\<close>, args = [("'a", \<^sort>\<open>type\<close>)],
    parent = SOME ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>monoid\<close>), items = []} #> snd
\<close>

ML \<open>
  val base = \<^theory>;
  val other_group = Sign.full_name base (Binding.qualify true "other" \<^binding>\<open>group\<close>);
  val n_monoid = MT.node "n" MT.monoid MT.monoid_clauses;
  val n_group = MT.node "n" MT.group MT.group_clauses;
  (*n.group continuing n.monoid*)
  val n_group' = MT.node "n" MT.group [("inv", "uminus")];
  val monoid_part = "the monoid part of the family \"n\"";
  val group_part = "the group part of the family \"n\"";
  val both_parts =
    "  " ^ group_part ^ " (common base: \"n.group\")\n" ^
    "    \"A\" uses \"n.group\" defined in \"A\"\n" ^
    "    \"B\" uses \"n.group\" defined in \"B\"\n" ^
    "  " ^ monoid_part ^ " (common base: \"n.monoid\")\n" ^
    "    \"A\" uses \"n.group\" defined in \"A\"\n" ^
    "    \"B\" uses \"n.monoid\" defined in \"B\"\n";
  val both_last =
    "You must define each common base, and each name only once, in a theory that " ^
    "both \"A\" and \"B\" import";
  val _ = MT.expect
   [("a name that a node lists in full",
      "Cannot merge theories \"A\" and \"B\": they disagree on " ^ monoid_part ^ "\n" ^
      "  \"A\" uses \"n.monoid\" defined in \"A\"\n" ^
      "  \"B\" uses \"n.monoid\" defined in \"B\"\n" ^
      "You must define \"n.monoid\" in a theory that both \"A\" and \"B\" import, " ^
      "to serve as the common base",
      MT.merged [MT.child "A" [base] (n_monoid 1), MT.child "B" [base] (n_monoid 2)]),
    (*mutant: the condition on the providers' names left out: n.comm_group not listed*)
    ("a name at the type of the node, whose lines name another member",
      "Cannot merge theories \"A\" and \"B\": they disagree on 1 part of a family and 1 name\n" ^
      "  " ^ group_part ^ " (common base: \"n.group\")\n" ^
      "    \"A\" uses \"n.group\" defined in \"A\"\n" ^
      "    \"B\" uses \"n.group\" defined in \"B\"\n" ^
      "  \"n.comm_group\"\n" ^
      "    \"A\" uses \"n.comm_group\" (line 3) defined in \"A\"\n" ^
      "    \"B\" uses \"n.comm_group\" (line 4) defined in \"B\"\n" ^ both_last,
      MT.merged
       [MT.child "A" [base] (n_group 1 #> MT.add "n" MT.comm_group (Concept_Type.Own "e1") 3),
        MT.child "B" [base] (n_group 2 #> MT.add "n" MT.comm_group (Concept_Type.Own "e2") 4)]),
    (*mutant: the condition on the type left out: n.group not listed*)
    ("a name that the lines name, at another type than the node's",
      "Cannot merge theories \"A\" and \"B\": they disagree on 1 part of a family and 1 name\n" ^
      "  " ^ monoid_part ^ " (common base: \"n.monoid\")\n" ^
      "    \"A\" uses \"n.group\" defined in \"A\"\n" ^
      "    \"B\" uses \"n.group\" defined in \"B\"\n" ^
      "  \"n.group\"\n" ^
      "    \"A\" uses \"n.group\" (line 1) defined in \"A\"\n" ^
      "    \"B\" uses \"n.group\" (line 2) defined in \"B\"\n" ^ both_last,
      MT.merged
       [MT.child "A" [base] (n_group 1),
        MT.child "B" [base] (MT.node "n" other_group MT.monoid_clauses 2)]),
    ("a node and another name",
      "Cannot merge theories \"A\" and \"B\": they disagree on 1 part of a family and 1 name\n" ^
      "  " ^ monoid_part ^ " (common base: \"n.monoid\")\n" ^
      "    \"A\" uses \"n.monoid\" defined in \"A\"\n" ^
      "    \"B\" uses \"n.monoid\" defined in \"B\"\n" ^
      "  \"s.comm_group\"\n" ^
      "    \"A\" uses \"s.comm_group\" (line 3) defined in \"A\"\n" ^
      "    \"B\" uses \"s.comm_group\" (line 4) defined in \"B\"\n" ^ both_last,
      MT.merged [MT.child "A" [base] (n_monoid 1 #> MT.own MT.comm_group "c1" 3),
        MT.child "B" [base] (n_monoid 2 #> MT.own MT.comm_group "c2" 4)]),
    (*A's n.group provides both nodes; B's n.group continues B's n.monoid*)
    ("two nodes of one family",
      "Cannot merge theories \"A\" and \"B\": they disagree on 2 parts of the family \"n\"\n" ^
      both_parts ^
      "You must define each common base in a theory that both \"A\" and \"B\" import",
      MT.merged [MT.child "A" [base] (n_group 1), MT.child "B" [base] (n_monoid 2 #> n_group' 3)]),
    ("two nodes of one family and a name",
      "Cannot merge theories \"A\" and \"B\": they disagree on 2 parts of the family \"n\" " ^
      "and 1 name\n" ^ both_parts ^
      "  \"s.comm_group\"\n" ^
      "    \"A\" uses \"s.comm_group\" (line 5) defined in \"A\"\n" ^
      "    \"B\" uses \"s.comm_group\" (line 6) defined in \"B\"\n" ^ both_last,
      MT.merged
       [MT.child "A" [base] (n_group 1 #> MT.own MT.comm_group "c1" 5),
        MT.child "B" [base] (n_monoid 2 #> n_group' 3 #> MT.own MT.comm_group "c2" 6)]),
    ("parts of two families and two names",
      "Cannot merge theories \"A\" and \"B\": they disagree on 2 parts of families and 2 names\n" ^
      "  " ^ monoid_part ^ " (common base: \"n.monoid\")\n" ^
      "    \"A\" uses \"n.monoid\" defined in \"A\"\n" ^
      "    \"B\" uses \"n.monoid\" defined in \"B\"\n" ^
      "  the monoid part of the family \"p\" (common base: \"p.monoid\")\n" ^
      "    \"A\" uses \"p.monoid\" defined in \"A\"\n" ^
      "    \"B\" uses \"p.monoid\" defined in \"B\"\n" ^
      "  \"s.comm_group\"\n" ^
      "    \"A\" uses \"s.comm_group\" (line 5) defined in \"A\"\n" ^
      "    \"B\" uses \"s.comm_group\" (line 7) defined in \"B\"\n" ^
      "  \"s.monoid\"\n" ^
      "    \"A\" uses \"s.monoid\" (line 6) defined in \"A\"\n" ^
      "    \"B\" uses \"s.monoid\" (line 8) defined in \"B\"\n" ^ both_last,
      MT.merged
       [MT.child "A" [base]
          (n_monoid 1 #> MT.node "p" MT.monoid MT.monoid_clauses 3 #>
            MT.own MT.comm_group "c1" 5 #> MT.own MT.monoid "d1" 6),
        MT.child "B" [base]
          (n_monoid 2 #> MT.node "p" MT.monoid MT.monoid_clauses 4 #>
            MT.own MT.comm_group "c2" 7 #> MT.own MT.monoid "d2" 8)])]
\<close>

end
