(*The world of the tests of step 4 of the completion (38.2 of CONCEPT_DESIGN_B_REASONING.md): the
  source equations of an instance, the equations of its views with their sources (33.1), are fed
  into the completion when the instance is declared, with its rewrites, as one declaration.  The
  tests declare the instances and the rules they need themselves; they use the checks of S1_World.
  Each test writes NAME.out beside its theory; a FAIL fails the build*)
theory S4_World
  imports S1_World
begin

consts fx :: "'a monoid \<Rightarrow> 'a monoid"

text \<open>a concept with a field of its own, so that its major parent is a view\<close>
concept 'a pmon = "'a monoid" + pt :: 'a

text \<open>an instance with fields only, the source of the instances of the tests\<close>
concept_instance zm: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  sorry

ML \<open>
structure S4 =
struct

(*the entries of the theory that the declaration of the instance of this name has made: those
  whose depth has walked it*)
fun made_by_instance thy name =
  S1.made_by (fn walked => member (op =) walked ("instance " ^ name)) thy;

(*those of them that taking apart a completion gave*)
fun given_by_instance thy name =
  made_by_instance thy name |> filter (fn p =>
    (case Concept_Reasoner.entry_sources thy p of SOME {given, ...} => given | NONE => false));

fun note_made_by_instance thy name =
  S1.note thy ("  entries made by the instance " ^ Long_Name.base_name name ^ ": " ^
    string_of_int (length (made_by_instance thy name)));

(*S1.check, noting what the declaration of the instance of this name has made*)
fun check ctxt label name = S1.check_with (fn thy => note_made_by_instance thy name) ctxt label;

(*those of props whose conclusion is this, its type variables schematic, up to the names of
  its schematic variables*)
fun with_conclusion thy ctxt s props =
  let
    val c = Logic.varify_types_global (S1.prop ctxt s);
    fun same c' = Pattern.matches thy (c, c') andalso Pattern.matches thy (c', c);
  in filter (same o Logic.strip_imp_concl) props end;

(*whether the table has an entry with this conclusion*)
fun has_conclusion thy ctxt s =
  not (null (with_conclusion thy ctxt s (Concept_Reasoner.theory_propositions thy)));

(*an entry of the theory of ctxt, a global context, printed with its sources and its depth note;
  a declaration walked by its kind and the base name of its constant, so that the tables of two
  theories that declare zq each compare*)
fun entry_line ctxt p =
  let
    val thy = Proof_Context.theory_of ctxt;
    val declaration = space_implode " " o map Long_Name.base_name o space_explode " ";
    val sources =
      (case Concept_Reasoner.entry_sources thy p of
        SOME {rules, given, completions_of} =>
          "rules " ^ commas (sort_strings (map (S1.show ctxt) rules)) ^
          (if given then "; given" else "") ^
          "; completions of " ^ commas (sort_strings (map (S1.show ctxt) completions_of))
      | NONE => "no sources");
    val note =
      (case Concept_Reasoner.entry_note thy p of
        SOME (SOME {walked, ...}, through_body) =>
          "walked " ^ commas (map declaration walked) ^
          (if through_body then "; through a body" else "")
      | SOME (NONE, through_body) =>
          "own right" ^ (if through_body then "; through a body" else "")
      | NONE => "no note");
  in S1.show ctxt p ^ " | " ^ sources ^ " | " ^ note end;

(*the table of the theory: each entry printed, sorted*)
fun table thy =
  let val ctxt = Proof_Context.init_global thy
  in sort_strings (map (entry_line ctxt) (Concept_Reasoner.theory_propositions thy)) end;

(*a check, in the output of out, that these theories, each with its name, have one table*)
fun check_tables _ _ [] = ()
  | check_tables out label ((name0, thy0) :: others) =
      let val table0 = table thy0 in
        others |> List.app (fn (name, thy) =>
          let val t = table thy in
            S1.pass out (t = table0)
              [label, name ^ ": the table of " ^ name0, string_of_int (length table0) ^ " entries",
               "only here: " ^ commas (subtract (op =) table0 t),
               "only there: " ^ commas (subtract (op =) t table0)]
          end)
      end;

end
\<close>

end
