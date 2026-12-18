(*what the type layer says of where clauses and instances that are wrong, compared with a recorded
  report*)
theory Type_Layer_Errors_Test
  imports Node_Test
begin

text \<open>the report that the last command of this theory compares its own with\<close>
external_file \<open>type_layer_errors.expected\<close>

text \<open>a concept with a view none of whose fields its header gives, and one whose header gives a
  leaf of its view by a term\<close>
setup \<open>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>po\<close>, args = [a], parent = NONE,
    items = [view "w" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>order\<close>) [], field "x" \<^typ>\<open>'a\<close>]} #> snd #>
  Concept_Type.declare {no_type_reuse = false, name = \<^binding>\<open>fixed\<close>, args = [a], parent = NONE,
    items =
     [view "w" ([\<^typ>\<open>'a\<close>], \<^type_name>\<open>order\<close>) [("carrier", "UNIV")],
      field "x" \<^typ>\<open>'a\<close>]} #> snd\<close>

ML \<open>
  val thy = \<^theory>;
  val A = \<^typ>\<open>'a\<close>;
  val group = SOME ([A], \<^type_name>\<open>group\<close>);
  val order = ([A], \<^type_name>\<open>order\<close>);
  val ordered_group = ([A], \<^type_name>\<open>ordered_group\<close>);
  (*what the declaration of a concept over the group with these items says*)
  fun declared name items =
    I.error_of
      (Concept_Type.declare {no_type_reuse = false, name = Binding.name name, args = [a], parent = group, items = items})
      thy;
  (*what the definition of the instance int.name of the concept with these clauses says*)
  fun defined name concept where_ = I.error_of (I.def_global ("int", name) concept where_) thy;
  (*what the definition of the instance int.name of a group by the named clause h: t says*)
  fun named name t =
    I.error_of
      (Concept_Type.define_instance (Proof_Context.init_global thy)
        {family = NONE, name = I.qb "int" name, define = true,
         concept = ([I.intT], \<^type_name>\<open>group\<close>), params = [],
         where_ = Concept_Type.Named [(true, (("h", Position.none), t))], premises = []}) thy;
  (*a command as a user writes it, in this theory*)
  fun command text =
    let
      fun run [] _ = "no error"
        | run (tr :: trs) st =
            (case Toplevel.command_errors tr st of
              ([], SOME st') => run trs st'
            | (errs, _) => cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs));
    in
      run (Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text)
        (Toplevel.make_state (SOME (Context.Theory thy)))
    end;
  (*the type layer alone reads no inherited name: written as the term that zone D's table gives,
    on the view of the major parent, or on \<S> itself where the concept is a refinement (e9)*)
  val tests =
   [(*the path of a where clause*)
    ("no field, below a view",
      declared "e1"
        [view "v" ordered_group [("ord.foo", "monoid.carrier (group.monoid (e1.group \<S>))")]]),
    ("no field, below the name of the major parent",
      declared "e2"
        [view "v" ([A], \<^type_name>\<open>group\<close>)
          [("monoid.foo", "monoid.carrier (group.monoid (e2.group \<S>))")]]),
    ("no field, below a leaf",
      declared "e3"
        [view "ord" order [("carrier.foo", "monoid.carrier (group.monoid (e3.group \<S>))")]]),
    ("super on a node with a major parent",
      declared "e4" [view "v" ([A], \<^type_name>\<open>group\<close>) [("super", "\<S>")]]),
    ("no field, the node has a major parent",
      declared "e16"
        [view "v" ([A], \<^type_name>\<open>group\<close>)
          [("foo", "monoid.carrier (group.monoid (e16.group \<S>))")]]),
    ("a field twice, as a whole and in part",
      declared "e5"
       [view "o1" order [],
        view "v" ([A], \<^type_name>\<open>po\<close>) [("w", "o1"), ("w.le", "\<lambda>x y. True")]]),
    (*a leaf that the parent's own header gives*)
    ("given by the parent, a leaf",
      declared "e6"
        [view "v" ([A], \<^type_name>\<open>fixed\<close>)
          [("w.carrier", "monoid.carrier (group.monoid (e6.group \<S>))")]]),
    ("given by the parent, through a node",
      declared "e7" [view "o1" order [], view "v" ([A], \<^type_name>\<open>fixed\<close>) [("w", "o1")]]),
    (*the type of the right-hand side*)
    ("type of a leaf", declared "e8" [view "ord" order [("le", "\<lambda>x y. x")]]),
    ("type of the major parent's part",
      declared "e9"
        [view "cm" ([A], "Type_Layer_Test.comm_group")
          [("group", "monoid.carrier (group.monoid \<S>)")]]),
    ("undetermined type", declared "e10" [view "ord" order [("le", "\<lambda>x y. finite {}")]]),
    (*what the right-hand side uses*)
    ("a view declared later",
      declared "e11" [view "ord" order [("carrier", "order.carrier o2")], view "o2" order []]),
    ("the view itself", declared "e12" [view "ord" order [("carrier", "order.carrier ord")]]),
    ("an undefined name", declared "e13" [view "ord" order [("carrier", "foo")]]),
    (*instances*)
    ("others, the type of a leaf",
      defined "e14" ([\<^typ>\<open>nat\<close>], \<^type_name>\<open>group\<close>) [("others", "int.group")]),
    (*the term of a named clause: the clause is named as it is written*)
    ("named clause, an undefined name", named "e17" (Free ("foo", \<^typ>\<open>int group\<close>))),
    ("named clause, an undetermined type",
      named "e18" (Syntax.read_term \<^context> "if finite {} then int.group else int.group")),
    ("named clause, two undetermined types",
      named "e19"
        (Syntax.read_term \<^context> "if finite {} \<and> [] = [] then int.group else int.group")),
    ("concept_selector on a theorem that is no concept fact",
      command "lemmas e15 = refl[concept_selector \"group.inv\"]")];
  (*a leaf that the parent's header gives has no type to read a clause against: the definition
    of an instance says that it cannot be given again*)
  val _ =
    \<^assert> (Concept_Type.clause_type thy ([A], \<^type_name>\<open>fixed\<close>) (I.path "w.carrier") = dummyT);
  val _ =
    \<^assert> (Concept_Type.clause_type thy ([A], \<^type_name>\<open>fixed\<close>) (I.path "w.le") =
      \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> bool\<close>);
  val report = cat_lines (map (fn (label, text) => label ^ ":\n" ^ text) tests) ^ "\n";
  fun file name = Path.append (Resources.master_directory thy) (Path.basic name);
  val _ = File.write (file "type_layer_errors.out") report;
  (*the report is the expected one, line by line*)
  val expected = File.read (file "type_layer_errors.expected");
  val _ =
    if report = expected then ()
    else
      error ("type_layer_errors.out differs from type_layer_errors.expected; the first lines " ^
        "that differ:\n" ^
        (case find_first (op <>) (ListPair.zip (split_lines expected, split_lines report)) of
          SOME (e, r) => "  expected: " ^ e ^ "\n  got:      " ^ r
        | NONE => "  the number of lines"))
\<close>

end

