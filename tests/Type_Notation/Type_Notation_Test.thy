(*tests of the notation table of the type world: short names of types that the block of a concept
  declares, read by the structure of the block*)
theory Type_Notation_Test
  imports Concept.Concept
begin

ML \<open>
  fun check actual expected =
    if actual = expected then ()
    else error ("Unexpected text:\n" ^ actual ^ "\nExpected:\n" ^ expected);
  (*commands as a user writes them, in a theory, starting at pos: the first error, or "no error"*)
  fun run_at pos thy text =
    let
      fun run [] _ = "no error"
        | run (tr :: trs) st =
            (case Toplevel.command_errors tr st of
              ([], SOME st') => run trs st'
            | (errs, _) => cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs));
    in
      run (Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) pos text)
        (Toplevel.make_state (SOME (Context.Theory thy)))
    end;
  val run_in = run_at Position.start;
  (*the text of the error that f raises on x, or "no error"; reading raises the errors of
    parsing in parallel, as Par_Exn*)
  fun error_text f x =
    (case Exn.result f x of
      Exn.Res _ => "no error"
    | Exn.Exn exn => Protocol_Message.clean_output (Runtime.exn_message exn));
  fun read_error ctxt = error_text (Syntax.read_typ ctxt);
  (*T prints as the expected text, which reads back as T (8.1)*)
  fun prints ctxt T expected =
    let val s = Protocol_Message.clean_output (Syntax.string_of_typ ctxt T)
    in check s expected; \<^assert> (Syntax.read_typ ctxt s = T) end;
  fun declared ctxt name =
    can (Proof_Context.read_type_name {proper = true, strict = false} ctxt) name;
  (*the warnings that f gives on x in this thread; they still go where they went
    (Instance/Core_Test.thy, capturing)*)
  fun warnings_of f x =
    let
      val seen = Synchronized.var "seen" ([]: string list);
      val me = Isabelle_Thread.self ();
      val old = ! Private_Output.warning_fn;
      fun also ss =
        (if Isabelle_Thread.is_self me then
          Synchronized.change seen (fn msgs => msgs @ [Protocol_Message.clean_output (implode ss)])
         else ();
         old ss);
      val _ = Unsynchronized.setmp Private_Output.warning_fn also f x;
    in Synchronized.value seen end;
\<close>


section \<open>Declarations in the block of a concept\<close>

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes unit: "one \<in> carrier"
begin

type_synonym q = "'a list"
type_synonym ('b, 'c) r = "'a \<times> 'b \<Rightarrow> 'c"
typedecl u
type_synonym 'b pair = "'b \<times> 'b"
type_synonym ov = "'a list"
type_synonym sq = "'a list"
type_synonym sr = "'a list"

ML \<open>
  val ctxt = \<^context>;
  val _ = \<^assert> (Syntax.read_typ ctxt "q" = \<^typ>\<open>'a list\<close>);
  val _ = \<^assert> (Syntax.read_typ ctxt "q set" = \<^typ>\<open>'a list set\<close>);
  val _ = \<^assert> (Syntax.read_typ ctxt "(nat, bool) r" = \<^typ>\<open>'a \<times> nat \<Rightarrow> bool\<close>);
  val _ = \<^assert> (Syntax.read_typ ctxt "(q, 'a) r" = \<^typ>\<open>'a \<times> 'a list \<Rightarrow> 'a\<close>);
  val _ = \<^assert> (Syntax.read_typ ctxt "u" = Type (\<^type_name>\<open>monoid.u\<close>, []));
  val _ = \<^assert> (Syntax.read_typ ctxt "nat pair" = \<^typ>\<open>nat \<times> nat\<close>);
  (*a type read alone has no stand-in once it is parsed*)
  val _ = \<^assert> (not (Term_Position.has_stand_in (Syntax.parse_typ ctxt "q")));
  (*the theory has a type for the declarations that mention no type parameter of the concept,
    none for the others, and no alias in the block*)
  val _ = \<^assert> (declared ctxt "monoid.u" andalso declared ctxt "monoid.pair");
  val _ = \<^assert> (not (declared ctxt "monoid.q") andalso not (declared ctxt "monoid.r"));
  val _ = \<^assert> (not (declared ctxt "u") andalso not (declared ctxt "q"));
  (*the type that the block declares the stock way prints by its short name; the meanings of
    type abbreviations print expanded (10.7)*)
  val _ = prints ctxt (Type (\<^type_name>\<open>monoid.u\<close>, [])) "u";
  val _ = prints ctxt \<^typ>\<open>'a list\<close> "'a list";
  val _ = prints ctxt \<^typ>\<open>nat \<times> nat\<close> "nat \<times> nat";
\<close>

text \<open>types in terms\<close>

definition f :: "q \<Rightarrow> nat" where "f xs = length xs"

lemma "length (xs :: q) = length xs" by simp
lemma "\<forall>M :: q. length M = length M" by simp
lemma "(x :: u) = x" by simp

ML \<open>
  val _ = \<^assert> (fastype_of (Syntax.read_term \<^context> "x :: (nat, q) r") =
    \<^typ>\<open>'a \<times> nat \<Rightarrow> 'a list\<close>);
  val _ = \<^assert> (Syntax.read_term \<^context> "TYPE(q)" = Logic.mk_type \<^typ>\<open>'a list\<close>);
\<close>

text \<open>a context nested in the block\<close>

context fixes z :: 'a begin
type_synonym n1 = "'a set"
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "n1 \<Rightarrow> q" = \<^typ>\<open>'a set \<Rightarrow> 'a list\<close>)\<close>
end

end

ML \<open>
  val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>monoid.f\<close> = \<^typ>\<open>'a list \<Rightarrow> nat\<close>
    orelse Sign.the_const_type \<^theory> \<^const_name>\<open>monoid.f\<close> =
      Logic.varifyT_global \<^typ>\<open>'a list \<Rightarrow> nat\<close>);
\<close>


section \<open>The block opened again, and outside\<close>

context monoid begin
ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "q" = \<^typ>\<open>'a list\<close>);
  val _ = \<^assert> (Syntax.read_typ \<^context> "n1" = \<^typ>\<open>'a set\<close>);
  val _ = \<^assert> (Syntax.read_typ \<^context> "u" = Type (\<^type_name>\<open>monoid.u\<close>, []));
\<close>
lemma "length (xs :: q) = length xs" by simp
end

lemma (in monoid) "length (xs :: q) = length xs" by simp

text \<open>without a structure that provides it, a short name is a type name of the context: an
  undefined one is refused with the text and at the time of any other, followed by what the
  name is\<close>

ML \<open>
  (*the stock text for a name that is no short name, then the lines of a short name*)
  val _ = check (read_error \<^context> "qq") "Undefined type name: \"qq\"\nFailed to parse type";
  fun undefined (_: Proof.context) name concept =
    ["Undefined type name: " ^ quote name,
     "It is a type name of concept " ^ quote concept ^ ", but no structure here provides it",
     "Please write the intended type directly instead of the name"];
  val _ = check (read_error \<^context> "q")
    (cat_lines (undefined \<^context> "q" "monoid" @ ["Failed to parse type"]));
  val _ = \<^assert> (String.isSuffix "Failed to parse type" (read_error \<^context> "q list"));
  (*in a term: the same text, at the check of the term*)
  val _ = check (error_text (Syntax.read_term \<^context>) "x :: q")
    (cat_lines (undefined \<^context> "q" "monoid"));
\<close>

text \<open>a type of the theory with the name of a short name: outside it is that type, also for
  those that only parse; in the block the short name wins\<close>

typedecl u

ML \<open>
  val _ = \<^assert> (Syntax.parse_typ \<^context> "u" = Type (\<^type_name>\<open>u\<close>, []));
  val _ = \<^assert> (Syntax.read_typ \<^context> "u" = Type (\<^type_name>\<open>u\<close>, []));
  val _ = \<^assert> (\<^type_name>\<open>u\<close> <> \<^type_name>\<open>monoid.u\<close>);
\<close>
context monoid begin
ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "u" = Type (\<^type_name>\<open>monoid.u\<close>, []));
  (*the type of the theory prints by a name that reads back as it*)
  val _ = check (Protocol_Message.clean_output
    (Syntax.string_of_typ \<^context> (Type (\<^type_name>\<open>u\<close>, [])))) "Type_Notation_Test.u";
\<close>
end
ML \<open>
  val _ = check (Protocol_Message.clean_output
    (Syntax.string_of_typ \<^context> (Type (\<^type_name>\<open>u\<close>, [])))) "u";
\<close>
lemma "(x :: u) = x" by simp


section \<open>The tables of other concepts\<close>

text \<open>a concept with a type of its own, through its major parent\<close>

concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
begin
ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "q" = \<^typ>\<open>'a list\<close>);
  val _ = \<^assert> (Syntax.read_typ \<^context> "(nat, bool) r" = \<^typ>\<open>'a \<times> nat \<Rightarrow> bool\<close>);
  val _ = \<^assert> (Syntax.read_typ \<^context> "u" = Type (\<^type_name>\<open>monoid.u\<close>, []));
\<close>
text \<open>it may give a name that it obtains another meaning, for its own type\<close>
type_synonym ov = "'a set"
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "ov" = \<^typ>\<open>'a set\<close>)\<close>
end

context monoid begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "ov" = \<^typ>\<open>'a list\<close>)\<close>
end

text \<open>a concept without a type of its own: at the type arguments of its major parent; the user's
  parameters are not those of the concept\<close>

concept ('a, 'b) pm = "('b \<times> 'a) monoid" + assumes t: "one = one"
begin
ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "q" = \<^typ>\<open>('b \<times> 'a) list\<close>);
  val _ = \<^assert> (Syntax.read_typ \<^context> "(nat, 'b) r" = \<^typ>\<open>('b \<times> 'a) \<times> nat \<Rightarrow> 'b\<close>);
\<close>
end

concept natm = "nat monoid" + assumes t: "one = one"
begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "q" = \<^typ>\<open>nat list\<close>)\<close>
text \<open>a concept without type parameters: every declaration has a type of the theory\<close>
type_synonym h = "nat list"
ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "h" = \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (declared \<^context> "natm.h");
\<close>
end

concept 'a comm_group = "'a group" + assumes comm: "mult x y = mult y x"
begin
ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "q" = \<^typ>\<open>'a list\<close>);
  val _ = \<^assert> (Syntax.read_typ \<^context> "ov" = \<^typ>\<open>'a set\<close>);
\<close>
text \<open>it may add names, and declare a name that it obtains with the same meaning\<close>
type_synonym cq = "'a \<times> 'a"
type_synonym q = "'a list"
type_synonym sr = "'a list"
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "q \<times> cq" = \<^typ>\<open>'a list \<times> 'a \<times> 'a\<close>)\<close>
end

text \<open>the name of a concept that does not obtain it is not a short name there\<close>

context group begin
ML \<open>
  val _ = check (read_error \<^context> "cq")
    (cat_lines (undefined \<^context> "cq" "comm_group" @ ["Failed to parse type"]));
\<close>
end


section \<open>Declarations that are refused\<close>

ML \<open>
  val thy = \<^theory>;
  fun refused text expected = check (run_in thy text) (cat_lines expected);

  (*a concept without a type of its own does not change the meaning of what it obtains*)
  val _ = refused "context comm_group begin type_synonym ov = \"nat\" end"
   ["The type name \"ov\" (line 1) is already bound to the type \"'a set\" in concept \"group\"",
    "Concept \"comm_group\" inherits this name and cannot define it again",
    "Please use a different name"];
  val _ = refused "context comm_group begin typedecl u end"
   ["The type name \"u\" (line 1) is already bound to the type \"monoid.u\" in concept \"monoid\"",
    "Concept \"comm_group\" inherits this name and cannot define it again",
    "Please use a different name"];

  (*a name with parameters, printed as its concept has declared it*)
  val _ = refused "context pm begin type_synonym r = \"nat\" end"
   ["The type name \"r\" (line 1) is already bound to the type \"'a \<times> 'b \<Rightarrow> 'c\" in concept \"monoid\"",
    "Concept \"pm\" inherits this name and cannot define it again",
    "Please use a different name"];

  (*twice in one theory*)
  val _ = refused "context monoid begin type_synonym q = \"'a set\" end"
   ["The type name \"q\" (line 1) is already bound to the type \"'a list\" in concept \"monoid\"",
    "Please use a different name"];

  (*a concept whose descendant without a type of its own has the name with another meaning*)
  val _ = refused "context group begin type_synonym cq = \"'a set\" end"
   ["The type name \"cq\" (line 1) is already bound to the type \"'a \<times> 'a\" in concept \"comm_group\", which inherits the names of concept \"group\"",
    "Please use a different name"];

  (*the name of the type of a concept*)
  val _ = refused "context monoid begin type_synonym group = \"'a list\" end"
   ["The type name \"group\" (line 1) is already the name of a concept and of its type",
    "Please use a different name"];
  val _ = refused "context monoid begin typedecl comm_group end"
   ["The type name \"comm_group\" (line 1) is already the name of a concept and of its type",
    "Please use a different name"];

  (*a mixfix annotation*)
  val _ = refused "context monoid begin type_synonym ('b, 'c) r2 = \"'a \<times> 'b \<Rightarrow> 'c\" (infixr \"\<leadsto>\" 0) end"
   ["It is not supported yet to bind a mixfix annotation to the type \"r2\" (line 1), which depends on the type parameter \"'a\" of concept \"monoid\"",
    "Please remove the mixfix annotation"];

  (*a type variable that is fixed in the block but is no type parameter of the concept, a
    parameter that is fixed, and a block that is not that of a concept: as without the table*)
  val _ = refused "context monoid begin context fixes z :: 'z begin type_synonym t = \"'z list\" end end"
   ["Extra variables on rhs: \"'z\"", "The error(s) above occurred in type abbreviation \"t\""];
\<close>

text \<open>the context of an instance that fixes a type variable: a type that depends on it is not
  accepted yet; one that does not gets a type of the theory, with the stock short name\<close>

concept_instance lm: monoid
  where carrier = "UNIV :: 'a list set" (transparent)  mult = "(@)" (transparent)  one = "[]" (transparent)
  by -

context lm begin
type_synonym t2 = "nat list"
ML \<open>
  val _ = \<^assert> (Concept_Package.place_of \<^context> =
    Concept_Package.In_Instance \<^const_name>\<open>lm\<close>);
  val _ = \<^assert> (Syntax.read_typ \<^context> "t2" = \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (not (Concept_Type_Notation_Table.is_key \<^theory> "t2"));
\<close>
end

ML \<open>
  val _ = check (run_in \<^theory> "context lm begin type_synonym 'b t = \"'a set \<times> 'b\" end")
    "It is not supported yet to declare the type \"t\" (line 1), which depends on the type variable \"'a\", in the context of a concept instance";
\<close>

text \<open>the number of arguments\<close>

context monoid begin
ML \<open>
  val _ = check (read_error \<^context> "nat q")
    "Bad number of arguments for the type \"q\": 1 given, 0 expected\nFailed to parse type";
  val _ = check (read_error \<^context> "nat r")
    "Bad number of arguments for the type \"r\": 1 given, 2 expected\nFailed to parse type";
\<close>
end


section \<open>Two sources that disagree\<close>

concept 'a cm = "'a monoid" + assumes c: "mult x y = mult y x"
begin
type_synonym k = "nat"
type_synonym k2 = "'a list"
end

concept 'a r2 = "'a group" + assumes d: "inv (x::'a) = x"
begin
type_synonym k = "bool"
type_synonym k2 = "'a list"
end

text \<open>the header brings both in; nothing is checked where the concept is declared\<close>

concept 'a both = "'a group" + assumes a: "cm (group.monoid \<S>)" and b: "r2 \<S>"
begin
ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "k2" = \<^typ>\<open>'a list\<close>);
  val _ = check (read_error \<^context> "k")
    (cat_lines
     ["Ambiguous type name \"k\"",
      "Candidates:",
      "  nat     (from \"cm \<S>\")",
      "  bool    (from \"r2 \<S>\")",
      "Please write one of the above candidate types",
      "Failed to parse type"]);
\<close>
end

text \<open>two concepts on one type, where the types of their structures overlap\<close>

concept 'a r3 = "'a group" + assumes e: "inv (x::'a) = x"

ML \<open>
  val thy = \<^theory>;
  val _ = check (run_in thy "context r3 begin type_synonym k = \"int\" end")
    (cat_lines
     ["The type name \"k\" (line 1) is already bound to the type \"bool\" in concept \"r2\"",
      "Concepts \"r2\" and \"r3\" both apply to structures of the type \"'a group\", and on that type a name must have only one binding",
      "Please use a different name"]);
  val _ = check (run_in thy "context r3 begin type_synonym k = \"bool\" end") "no error";
\<close>

text \<open>a concept on another type and one on this type, which the header of a third brings
  together: both declarations are accepted, in either order, and the third reads the name as
  two types\<close>

ML \<open>
  val thy = \<^theory>;
  val _ = check (run_in thy
    ("context cm begin type_synonym k5 = \"nat\" end " ^
     "context r2 begin type_synonym k5 = \"bool\" end " ^
     "context both begin typ k5 end"))
    (cat_lines
     ["Ambiguous type name \"k5\" (line 1)",
      "Candidates:",
      "  nat     (from \"cm \<S>\")",
      "  bool    (from \"r2 \<S>\")",
      "Please write one of the above candidate types",
      "Failed to parse type"]);
  val _ = check (run_in thy
    ("context r2 begin type_synonym k6 = \"bool\" end " ^
     "context cm begin type_synonym k6 = \"nat\" end")) "no error";
\<close>

text \<open>a short name of several concepts, outside their blocks: the first three by name, then
  how many more\<close>

ML \<open>
  val _ = check (read_error \<^context> "k")
    (cat_lines
     ["Undefined type name: \"k\"",
      "It is a type name of concepts \"cm\" and \"r2\", but no structure here provides it",
      "Please write the intended type directly instead of the name",
      "Failed to parse type"]);
\<close>

context r3 begin type_synonym k = "bool" end
concept 'a r4 = "'a group" + assumes f: "inv (x::'a) = x"
begin type_synonym k = "bool" end

ML \<open>
  val _ = check (read_error \<^context> "k")
    (cat_lines
     ["Undefined type name: \"k\"",
      "It is a type name of concepts \"cm\", \"r2\", \"r3\" and 1 more, but no structure here provides it",
      "Please write the intended type directly instead of the name",
      "Failed to parse type"]);
\<close>

concept intm = "int monoid" + assumes t: "one = one"
begin
type_synonym h = "int list"
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "h" = \<^typ>\<open>int list\<close>)\<close>
end


section \<open>Sorts, and the interface in ML\<close>

text \<open>a type parameter with a sort keeps it in the meaning\<close>

concept ('a :: order) om = c0 :: "'a set" + assumes t: "c0 = c0"
begin
type_synonym so = "'a list"
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "so" = \<^typ>\<open>'a list\<close>)\<close>
end

context monoid begin

text \<open>where the table keeps the short name, the result of an abbreviation is the name that the
  type would have had\<close>

local_setup \<open>fn lthy =>
  let
    val (name, lthy') = Typedecl.abbrev (\<^binding>\<open>ab\<close>, ["'b"], NoSyn) \<^typ>\<open>'a \<times> 'b\<close> lthy;
    val _ = \<^assert> (name = Local_Theory.full_name lthy \<^binding>\<open>ab\<close>);
  in lthy' end\<close>

ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "nat ab" = \<^typ>\<open>'a \<times> nat\<close>);
  val _ = \<^assert> (not (declared \<^context> "monoid.ab"));
\<close>

text \<open>the switch of the short name: the type of the theory is declared, without a short name\<close>

local_setup \<open>fn lthy =>
  lthy
  |> Config.put Typedecl.local_alias false
  |> Typedecl.typedecl {final = true} (\<^binding>\<open>na\<close>, [], NoSyn) |> #2
  |> Config.put Typedecl.local_alias true\<close>

ML \<open>
  val _ = \<^assert> (declared \<^context> "monoid.na");
  val _ = \<^assert> (not (Concept_Type_Notation_Table.is_key \<^theory> "na"));
\<close>

text \<open>types with hidden parameters, as a package downstream declares them (10.2, 10.3): the theory
  gets each type, with the type parameter of the concept as its last argument, and the block
  gets its short name through Typedecl.Local_Type_Names, asked with that parameter, as those
  packages ask it (localized_record, local_datatype; neither is in this build)\<close>

local_setup \<open>fn lthy =>
  let
    val a = TFree ("'a", \<^sort>\<open>type\<close>);
    fun hiding (b, params) lthy =
      let
        val (name, lthy') =
          lthy
          |> Config.put Typedecl.local_alias false
          |> Typedecl.basic_typedecl {final = true} (b, length params + 1, NoSyn)
          ||> Config.put Typedecl.local_alias true;
        val register =
          the (Typedecl.Local_Type_Names.invoke (Context.Proof lthy') (lthy', ["'a"]) NONE);
      in
        register (b, params, NoSyn, Type (name, map (fn p => TFree (p, \<^sort>\<open>type\<close>)) params @ [a]))
          lthy'
      end;
  in lthy |> hiding (\<^binding>\<open>ht\<close>, []) |> hiding (\<^binding>\<open>ht2\<close>, ["'b"]) end\<close>

ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "ht" = Type (\<^type_name>\<open>monoid.ht\<close>, [\<^typ>\<open>'a\<close>]));
  val _ = \<^assert> (Syntax.read_typ \<^context> "nat ht2" =
    Type (\<^type_name>\<open>monoid.ht2\<close>, [\<^typ>\<open>nat\<close>, \<^typ>\<open>'a\<close>]));
  (*where each short name comes from, recorded as it is registered: a type abbreviation (q, and
    sq, whose right-hand side is a type constructor applied to the type parameter), a type of
    the theory declared the stock way (u), one with hidden parameters (ht, ht2)*)
  val _ = \<^assert>
    (map (map #abbreviation o Concept_Type_Notation_Table.lookup \<^theory> \<^type_name>\<open>monoid\<close>)
      ["q", "sq", "u", "ht", "ht2"] = [[true], [true], [false], [false], [false]]);
\<close>

text \<open>a type of the theory with a mixfix annotation: the notation is that of the theory\<close>

typedecl ('b, 'c) v (infixr "\<odot>" 20)

end

ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "nat \<odot> bool" =
    Type (\<^type_name>\<open>monoid.v\<close>, [\<^typ>\<open>nat\<close>, \<^typ>\<open>bool\<close>]));
\<close>

text \<open>a type that is checked without having been read on its own: the type syntax of records\<close>

record rc = fld :: "nat list"

context natm begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "\<lparr>fld :: q\<rparr>" = \<^typ>\<open>rc\<close>)\<close>
end


section \<open>Structures given as records: those of the marks of implicit structures\<close>

text \<open>a short name whose right-hand side mentions the type parameter, but whose meaning does not\<close>

type_synonym 'x ign = nat
context monoid begin type_synonym iq = "'a ign" end

text \<open>the reading of short names by structures that another reading gives, as that of the marks
  of implicit structures does; here they are written by hand\<close>

ML \<open>
  (*a structure s of the concept c, of the type T where it is known, that took effect where
    type names were read by read, with its mark at pos*)
  fun provider_at pos c T read s : Concept_Type_Notation.provider =
    {concept = c, structure_type = Lazy.value T, type_then = read, written = K s,
     mark = fn c' => Long_Name.base_name c' ^ " " ^ s, pos = pos};
  val provider = provider_at Position.none;
  val now = Name_Space.intern (Proof_Context.type_space \<^context>);
  (*a type with a short name, as parsing leaves it*)
  fun stand_in_at pos key Ts = Type (Term_Position.stand_in (key, pos), Ts);
  val stand_in = stand_in_at Position.none;
  fun read_by ps T = #2 (Concept_Type_Notation.read \<^context> ps ([], T));
  val monoid = \<^type_name>\<open>monoid\<close>;
  val G = provider monoid (SOME \<^typ>\<open>nat monoid\<close>) now "G";
  val H = provider monoid (SOME \<^typ>\<open>int monoid\<close>) now "H";

  (*the type parameters of the concept at the type of the structure; a concept that obtains the
    name through its major parent*)
  val _ = \<^assert> (read_by [G] (stand_in "q" []) = \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (read_by [G] (stand_in "r" [\<^typ>\<open>bool\<close>, \<^typ>\<open>int\<close>]) =
    \<^typ>\<open>nat \<times> bool \<Rightarrow> int\<close>);
  val _ = \<^assert>
    (read_by [provider \<^type_name>\<open>group\<close> (SOME \<^typ>\<open>int group\<close>) now "K"] (stand_in "q" []) =
      \<^typ>\<open>int list\<close>);
  (*two structures that read it as different types; a type parameter not inferred yet prints
    as "_"*)
  val _ = check (error_text (read_by [G, provider_at (Position.line 2) monoid (SOME \<^typ>\<open>int monoid\<close>) now "H"]) (stand_in_at (Position.line 1) "q" []))
    (cat_lines
     ["Ambiguous type name \"q\" (line 1)",
      "Candidates:",
      "  nat list    (from \"monoid G\")",
      "  int list    (from \"monoid H\" (line 2))",
      "Please write one of the above candidate types"]);
  val inferred = Type (monoid, [Type_Infer.param 0 ("'a", \<^sort>\<open>type\<close>)]);
  val _ = check (error_text (read_by [G, provider monoid (SOME inferred) now "M"]) (stand_in "q" []))
    (cat_lines
     ["Ambiguous type name \"q\"",
      "Candidates:",
      "  nat list    (from \"monoid G\")",
      "  _ list      (from \"monoid M\")",
      "Please write one of the above candidate types"]);
  (*a structure whose type is not known yet: an error where the meaning of the name depends on
    that type, also beside a structure whose type is known; nothing where it provides no such
    meaning*)
  val M = provider monoid NONE now "M";
  val _ = check (error_text (read_by [G, provider_at (Position.line 2) monoid NONE now "M"]) (stand_in_at (Position.line 1) "q" []))
    (cat_lines
     ["The type abbreviation \"q\" (line 1) depends on the type of the structure \"M\" (line 2), which is not known yet",
      "Please declare the type of \"M\" before this place, or write the unfolded type instead of the abbreviation"]);
  (*a type with hidden parameters: the sentence for a type, which names it as it
    prints here, the argument counted over all its parameters (12.8)*)
  val _ = check (error_text (read_by [G, provider_at (Position.line 2) monoid NONE now "M"]) (stand_in_at (Position.line 1) "ht" []))
    (cat_lines
     ["The type \"ht\" (line 1) depends on the type of the structure \"M\" (line 2), which is not known yet",
      "Please declare the type of \"M\" before this place, or write \"monoid.ht\" with its type argument instead"]);
  val _ = check (error_text (read_by [M]) (stand_in "ht2" [\<^typ>\<open>nat\<close>]))
    (cat_lines
     ["The type \"ht2\" depends on the type of the structure \"M\", which is not known yet",
      "Please declare the type of \"M\" before this place, or write \"monoid.ht2\" with its type arguments instead"]);
  (*a type abbreviation whose right-hand side is a type constructor applied to the
    type parameter: the sentence for an abbreviation, by where the short name comes from (12.8)*)
  val _ = check (error_text (read_by [M]) (stand_in "sq" []))
    (cat_lines
     ["The type abbreviation \"sq\" depends on the type of the structure \"M\", which is not known yet",
      "Please declare the type of \"M\" before this place, or write the unfolded type instead of the abbreviation"]);
  (*whether the meaning depends on the structure is asked of it expanded*)
  val _ = \<^assert> (Sign.certify_typ \<^theory> (read_by [M] (stand_in "iq" [])) = \<^typ>\<open>nat\<close>);
  val _ = \<^assert>
    (read_by [G, provider \<^type_name>\<open>om\<close> NONE now "M"] (stand_in "q" []) = \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (read_by [M] (stand_in "u" []) = Type (\<^type_name>\<open>monoid.u\<close>, []));
  (*u is a type of the theory: a structure that took effect when the name had no type does not
    provide it*)
  val _ = \<^assert> (read_by [G] (stand_in "u" []) = Type (\<^type_name>\<open>monoid.u\<close>, []));
  val G_before_u = provider monoid (SOME \<^typ>\<open>nat monoid\<close>) (K (Long_Name.hidden "u")) "G";
  val _ = \<^assert> (read_by [G_before_u] (stand_in "u" []) = Type (\<^type_name>\<open>u\<close>, []));
  (*printing asks the same: a type may print by a name that no structure provides*)
  val _ = \<^assert> (Concept_Type_Notation.printable \<^context> (K [G_before_u]) "u");
  val _ = \<^assert> (not (Concept_Type_Notation.printable \<^context> (K [G]) "u"));
  (*and so does the short name by which a type prints (10.7): monoid.u by "u" where a
    structure provides it, also one whose type is not known yet, since the meaning does not need
    that type; never the type of the theory; nothing without a structure*)
  fun short_name_by ps c = Concept_Type_Notation.short_name \<^context> (K ps) c;
  val monoid_u = \<^type_name>\<open>monoid.u\<close>;
  val _ = \<^assert> (short_name_by [G] monoid_u = SOME "u");
  val _ = \<^assert> (short_name_by [G_before_u] monoid_u = NONE);
  val _ = \<^assert> (short_name_by [M] monoid_u = SOME "u");
  val _ = \<^assert> (short_name_by [G] \<^type_name>\<open>u\<close> = NONE);
  val _ = \<^assert> (short_name_by [G_before_u] \<^type_name>\<open>u\<close> = NONE);
  val _ = \<^assert> (short_name_by [] monoid_u = NONE);
  (*an abbreviation of the theory gets its own short name; a type with hidden parameters does
    not, whether the type of the structure is known or not*)
  val _ = \<^assert> (short_name_by [G] \<^type_abbrev>\<open>monoid.pair\<close> = SOME "pair");
  val _ = \<^assert> (short_name_by [G] \<^type_name>\<open>monoid.ht\<close> = NONE);
  val _ = \<^assert> (short_name_by [M] \<^type_name>\<open>monoid.ht\<close> = NONE);
\<close>


section \<open>The structures of marks (10.6, 10.8)\<close>

text \<open>a mark in effect provides the short names of its concept: in the head of a statement, for
  the elements after it and for the propositions; in a context with a structure, for every type
  read there\<close>

lemma structure "G" :: "nat monoid" shows "(x :: q) = (x :: nat list)" by (rule refl)

lemma fixes G :: "int monoid" (structure) and x :: q shows "x = (x :: int list)" by (rule refl)

text \<open>a mark by a concept above the type of its structure: the type at that concept\<close>

lemma fixes G :: "nat group" assumes "monoid G" (structure) shows "(x :: q) = (x :: nat list)"
  by (rule refl)

context fixes G :: "bool monoid" (structure)
begin

ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "q" = \<^typ>\<open>bool list\<close>);
  val _ = \<^assert> (fastype_of (Syntax.read_term \<^context> "x :: q") = \<^typ>\<open>bool list\<close>);
\<close>

end

ML \<open>
  (*two marks that read q as different types*)
  (*the text with an id, as in a file: the positions of the marks are reported*)
  val ambiguous =
    run_at (Position.put_id "0" Position.start) \<^theory>
      "lemma structure \"G\" :: \"nat monoid\" and \"H\" :: \"int monoid\" shows \"(x :: q) = x\" sorry";
  val _ = check ambiguous (cat_lines
    ["Ambiguous type name \"q\" (line 1)",
     "Candidates:",
     "  nat list    (from \"Type_Notation_Test.monoid G\" (line 1))",
     "  int list    (from \"Type_Notation_Test.monoid H\" (line 1))",
     "Please write one of the above candidate types"]);
  (*a short name in the type of the mark itself: that type is not known yet, which is no error
    where nothing depends on it*)
  val _ = check (run_in \<^theory> "lemma structure \"G :: u monoid\" shows True by simp") "no error";
  (*without a mark nothing provides it*)
  val _ = \<^assert> (String.isSubstring "no structure here provides it" (read_error \<^context> "q"));
\<close>


text \<open>a (structure) variable whose type is a short name that an earlier one provides: it is
  declared with that type, also where the theory has a type of that name, and it provides the
  short names of its own concept\<close>

concept 'a holder = val :: 'a
begin
type_synonym hm = "'a monoid"
end

lemma fixes G :: "nat holder" (structure) and H :: hm (structure)
  shows "(H :: nat monoid) = H" and "(x :: q) = (x :: nat list)"
  by (rule refl)+

ML \<open>
  val _ = check (run_in \<^theory>
    "typedecl hm lemma fixes G :: \"nat holder\" (structure) and H :: hm (structure) shows \"(H :: nat monoid) = H\" and \"(x :: q) = (x :: nat list)\" by (rule refl)+")
    "no error";
\<close>

text \<open>the variables of the "for" of an instance are read in one context: a (structure) variable
  there provides no short names to the types of the others\<close>

ML \<open>
  val msg = run_in \<^theory>
    "concept_instance mi: monoid where carrier = \"UNIV :: nat set\" mult = \"(+)\" one = \"0 :: nat\" for G :: \"nat monoid\" (structure) and H :: q";
  val _ = \<^assert> (String.isPrefix "Undefined type name: \"q\" (line 1)\n" msg andalso
    String.isSubstring "no structure here provides it" msg);
\<close>

text \<open>a value of an instance sees the structures on the parameters and in the conditions (4.6),
  also where the declaration leaves a type open\<close>

concept_instance lq: monoid
  where carrier = "UNIV :: nat set" (transparent)  mult = "\<lambda>x y. hd ([x] :: q)" (transparent)  one = "0 :: nat" (transparent)
  for G :: "nat monoid" (structure)
  by -

concept_instance lq2: monoid
  where carrier = "UNIV :: nat set" (transparent)  mult = "\<lambda>x y. hd ([x] :: q)" (transparent)  one = "0 :: nat" (transparent)
  if k: "monoid K \<lbrakk>structure\<rbrakk>"
  for K
  by -

ML \<open>
  val _ = \<^assert> (domain_type (Sign.the_const_type \<^theory> \<^const_name>\<open>lq2\<close>) = \<^typ>\<open>nat monoid\<close>);
  (*a structure in a value provides nothing to a condition, also not later (R2)*)
  val msg = run_in \<^theory>
    ("concept_instance lq3: monoid where carrier = \"{x. monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<and> x = x}\" " ^
     "mult = \"\<lambda>x y. x\" one = \"0 :: nat\" if k: \"monoid (K :: q monoid) \<lbrakk>structure\<rbrakk>\" for H K");
  val _ = \<^assert> (String.isPrefix "Undefined type name: \"q\"" msg andalso
    String.isSubstring "no structure here provides it" msg);
\<close>

text \<open>the marks written in a batch provide the short names of their concepts at their places
  (10.5): a type sees the marks whose scopes hold its place, also those written after it, but the
  type written on a binder not those that its run of binders limits; where reading a mark in its
  body needs it, it is read there by the marks before it, as the structure of a mark is (4.7),
  and a name that only a later mark provides is an error (R2)\<close>

context monoid begin type_synonym mq = "'a list monoid" type_synonym ms = "'a monoid" end

ML \<open>
  val read = Syntax.read_prop \<^context>;
  fun free_type x t = the (AList.lookup (op =) (Term.add_frees t []) x);
  (*the type of the first abstraction over x*)
  fun bound_type x (Abs (y, T, b)) = if x = y then SOME T else bound_type x b
    | bound_type x (t $ u) = (case bound_type x t of NONE => bound_type x u | found => found)
    | bound_type _ _ = NONE;
  fun not_provided s = String.isSubstring "no structure here provides it" (error_text read s);
  val list = \<^type_name>\<open>list\<close> and monoid = \<^type_name>\<open>monoid\<close>;

  (*a mark for the whole statement, one whose scope a binder limits, an annotation*)
  val _ = \<^assert> (free_type "x" (read "monoid (G :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x") = \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (free_type "x" (read "\<forall>G :: nat monoid. monoid G \<lbrakk>structure\<rbrakk> \<longrightarrow> (x :: q) = x") = \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (free_type "x" (read "((x :: q) = x) \<lbrakk>structure: monoid (M :: nat monoid)\<rbrakk>") = \<^typ>\<open>nat list\<close>);
  (*a type that is not on a binder sees a mark written after it*)
  val _ = \<^assert> (free_type "x" (read "(x :: q) = x \<Longrightarrow> monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True") = \<^typ>\<open>nat list\<close>);
  (*the type written on a binder sees the marks of outer binders and those for the whole
    statement, also written after it or in its body; not those that its run limits (4.3)*)
  val _ = \<^assert> (bound_type "y" (read "\<forall>G :: nat monoid. monoid G \<lbrakk>structure\<rbrakk> \<longrightarrow> (\<forall>y :: q. y = y)") = SOME \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (not_provided "\<forall>G :: nat monoid. \<forall>y :: q. monoid G \<lbrakk>structure\<rbrakk> \<longrightarrow> y = y");
  val _ = \<^assert> (bound_type "y" (read "(\<forall>y :: q. y = y) \<Longrightarrow> monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True") = SOME \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (bound_type "y" (read "\<forall>y :: q. monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<longrightarrow> y = y") = SOME \<^typ>\<open>nat list\<close>);
  (*the structure of a mark sees the marks before it*)
  val _ = \<^assert> (free_type "G" (read "monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (G :: q monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> G = G") = \<^typ>\<open>nat list monoid\<close>);
  (*a binder typed by a short name of a concept type: the mark on its variable has its type*)
  val _ = \<^assert> (bound_type "G" (read "monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> \<forall>G :: mq. monoid G \<lbrakk>structure\<rbrakk> \<longrightarrow> G = G") = SOME \<^typ>\<open>nat list monoid\<close>);
  val _ = \<^assert> (String.isSubstring "nat list list" (error_text read "monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> \<forall>G :: mq. monoid G \<lbrakk>structure\<rbrakk> \<longrightarrow> (x :: q) = x"));
  (*read before its body, it is read again at the end by all the marks: they must agree*)
  val _ = \<^assert> (String.isSubstring "Ambiguous type name \"mq\"" (error_text read
    ("monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (\<forall>G :: mq. monoid G \<lbrakk>structure\<rbrakk> \<longrightarrow> G = G) \<Longrightarrow> " ^
      "monoid (K :: int monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True")));
  (*R2: a name that must be read before a mark, which only marks written after it provide*)
  fun late text = String.isSubstring "cannot be read yet" text;
  fun check_late text first write =
    check text (first ^ "\nPlease write " ^ write ^
      ", or write the intended type directly instead of the name");
  val late_binder = error_text read
    "(\<forall>G :: mq. monoid G \<lbrakk>structure\<rbrakk> \<longrightarrow> G = G) \<Longrightarrow> monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True";
  val _ = check_late late_binder
    "The type name \"mq\" in the type of the structure \"G\" cannot be read yet: only the structure \"H\", written after \"G\", provides it"
    "\"H\" before \"G\"";
  (*the structure is another term with the bound variable*)
  val _ = check_late (error_text read
      "(\<forall>y :: q. monoid (F y) \<lbrakk>structure\<rbrakk> \<longrightarrow> y = y) \<Longrightarrow> monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True")
    "The type name \"q\" in the type of \"y\" cannot be read yet: the structure \"F y\" uses \"y\", and only the structure \"H\", written after \"y\", provides it"
    "\"H\" before \"y\"";
  val late_own = error_text read
    ("monoid (G :: q monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> " ^
      "monoid (K :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True");
  val _ = check_late late_own
    "The type name \"q\" in the type of the structure \"G\" cannot be read yet: only the structures \"H\" and \"K\", written after \"G\", provide it"
    "one of them before \"G\"";
  (*a structure with two later marks is named once*)
  val _ = check_late (error_text read
      ("monoid (G :: q monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (H :: nat group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> " ^
        "group H \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"))
    "The type name \"q\" in the type of the structure \"G\" cannot be read yet: only the structure \"H\", written after \"G\", provides it"
    "\"H\" before \"G\"";
  (*a mark written later on the same structure is no provider for that structure's own type*)
  val same_later = error_text read
    "monoid (G :: q monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> True";
  val _ = \<^assert> (not (late same_later) andalso String.isSubstring "no structure here provides it" same_later);
  (*bound structures compared where the name is read: the same one under one more binder, either
    way round; another one with the same index; a bound one and a free one of one name*)
  val _ = \<^assert> (not_provided
    "\<forall>G. monoid (G :: q monoid) \<lbrakk>structure\<rbrakk> \<longrightarrow> (\<forall>x. group G \<lbrakk>structure\<rbrakk> \<longrightarrow> P x)");
  val _ = \<^assert> (not_provided
    "\<forall>G. (\<forall>x. monoid (G :: q monoid) \<lbrakk>structure\<rbrakk> \<longrightarrow> P x) \<and> group G \<lbrakk>structure\<rbrakk>");
  val _ = \<^assert> (late (error_text read
    "\<forall>G. (\<forall>x. monoid (x :: q monoid) \<lbrakk>structure\<rbrakk> \<longrightarrow> P x) \<and> group G \<lbrakk>structure\<rbrakk>"));
  val _ = \<^assert> (late (error_text read
    "(\<forall>G. monoid (G :: q monoid) \<lbrakk>structure\<rbrakk> \<longrightarrow> P G) \<Longrightarrow> group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"));
  (*a bound variable in a mark is quoted by its name*)
  val bound_dependent = error_text read
    "(\<forall>G. monoid (G :: q monoid) \<lbrakk>structure\<rbrakk> \<longrightarrow> P G) \<Longrightarrow> monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True";
  val _ = check_late bound_dependent
    "The type name \"q\" in the type of the structure \"G\" cannot be read yet: only the structure \"H\", written after \"G\", provides it"
    "\"H\" before \"G\"";
  val bound_later = error_text read
    "\<forall>G :: nat monoid. monoid (K :: q monoid) \<lbrakk>structure\<rbrakk> \<longrightarrow> monoid G \<lbrakk>structure\<rbrakk> \<longrightarrow> P";
  val _ = check_late bound_later
    "The type name \"q\" in the type of the structure \"K\" cannot be read yet: only the structure \"G\", written after \"K\", provides it"
    "\"G\" before \"K\"";
  (*a closed bracket of a command with two clauses is named once*)
  val two_clauses = run_in \<^theory>
    "inductive two :: \"nat list monoid \<Rightarrow> nat monoid \<Rightarrow> bool\" for G H where (structure \"G :: q monoid\" and \"H :: nat monoid\") \"two G H\" | \"two G H\"";
  val _ = \<^assert> (String.isSubstring
    "only the structure \"H\", written after \"G\", provides it\nPlease write \"H\" before \"G\"" two_clauses);
  (*whatever is fixed (5.5): the same error; and a mark before it provides the name*)
  val _ = \<^assert> (String.isSubstring
    "only the structure \"H\", written after \"G\", provides it\nPlease write \"H\" before \"G\""
    (run_in \<^theory>
      "inductive two :: \"nat monoid \<Rightarrow> nat list monoid \<Rightarrow> bool\" for H where (structure \"G :: q monoid\" and \"H :: nat monoid\") \"two H G\""));
  val _ = check (run_in \<^theory>
      "inductive two :: \"nat list monoid \<Rightarrow> nat monoid \<Rightarrow> bool\" for G where (structure \"H :: nat monoid\" and \"G :: q monoid\") \"two G H\" | \"two G H\"")
    "no error";
  (*the same with the types written apart from the structures: the type of a mark sees the marks
    before it in the bracket; a later one, as in the head of a statement, it does not see (10.6)*)
  val _ =
    ["", "for G H"] |> List.app (fn fixing =>
      check (run_in \<^theory>
          ("inductive ro :: \"nat list monoid \<Rightarrow> nat monoid \<Rightarrow> bool\" " ^ fixing ^
            " where (structure \"H\" :: \"nat monoid\" and \"G\" :: \"q monoid\") \"ro G H\""))
        "no error");
  val _ = check (run_in \<^theory>
      "term (structure \"H\" :: \"nat monoid\" and \"G\" :: \"q monoid\") \"mult\<^bsub>G\<^esub>\"")
    "no error";
  val _ = \<^assert> (String.isSubstring "but no structure here provides it"
    (run_in \<^theory> "term (structure \"G\" :: \"q monoid\" and \"H\" :: \"nat monoid\") \"mult\<^bsub>G\<^esub>\""));
  (*a mark written in a clause counts as a later one, whatever is fixed and whichever clause it is
    in; one on the bracket's structure is that structure in its clause*)
  fun clauses fixing (c1, c2) = run_in \<^theory>
    ("inductive tc :: \"nat list monoid \<Rightarrow> bool\" " ^ fixing ^
      " where (structure \"H :: q monoid\") \"" ^ c1 ^ "\" | \"" ^ c2 ^ "\"");
  val with_K = "monoid (K :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> tc H";
  val with_K_H = "monoid (K :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid H \<lbrakk>structure\<rbrakk> \<Longrightarrow> tc H";
  val _ =
    [with_K, with_K_H] |> List.app (fn c => ["", "for H", "for H and K"] |> List.app (fn fixing =>
      [("tc H", c), (c, "tc H")] |> List.app (fn cs =>
        check_late (clauses fixing cs)
          "The type name \"q\" (line 1) in the type of the structure \"H\" cannot be read yet: only the structure \"K\", written after \"H\", provides it"
          "\"K\" before \"H\"")));
  val _ = [("tc H", "monoid H \<lbrakk>structure\<rbrakk> \<Longrightarrow> tc H"), ("monoid H \<lbrakk>structure\<rbrakk> \<Longrightarrow> tc H", "tc H")]
    |> List.app (fn cs => \<^assert> (String.isSubstring "no structure here provides it" (clauses "" cs)));
  (*a mark in a clause provides its type names in that clause only, its variable fixed too (4.8)*)
  val with_q = "\"\<And>y :: q. y = y \<Longrightarrow> td G\"" and marked = " if \"monoid G\" (structure)";
  fun clauses' cs = run_in \<^theory>
    ("inductive td :: \"nat monoid \<Rightarrow> bool\" for G where " ^ space_implode " | " cs);
  val _ = check (clauses' [with_q ^ marked]) "no error";
  val _ = [[with_q ^ marked, with_q], [with_q, with_q ^ marked]] |> List.app (fn cs =>
    \<^assert> (String.isSubstring "no structure here provides it" (clauses' cs)));
  (*no later provider of a structure is a mark on that structure: one on a parameter of an
    instance; one of the bracket or of a clause on the structure of an annotation in a mark of the
    bracket, in either clause order*)
  val stock_q =
    cat_lines
     ["Undefined type name: \"q\" (line 1)",
      "It is a type name of concepts \"comm_group\" and \"monoid\", but no structure here provides it",
      "Please write the intended type directly instead of the name"];
  val in_bracket =
    "inductive tb :: \"nat monoid \<Rightarrow> bool\" where (structure \"F (x \<lbrakk>structure: monoid (K :: q monoid)\<rbrakk>) :: nat monoid\"";
  val K_mark = "monoid (K :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> tb (F x)";
  val _ =
    ["concept_instance mi2: monoid where (structure \"G :: q monoid\") carrier = \"UNIV :: nat set\" mult = \"(+)\" one = \"0 :: nat\" for G :: \"nat monoid\" (structure)",
     "inductive tb :: \"nat monoid \<Rightarrow> bool\" for K where (structure \"F (x \<lbrakk>structure: monoid (K :: q monoid)\<rbrakk>) :: nat monoid\" and \"K :: nat monoid\") \"tb (F x)\"",
     in_bracket ^ ") \"" ^ K_mark ^ "\"",
     in_bracket ^ ") \"tb (F x)\" | \"" ^ K_mark ^ "\"",
     in_bracket ^ ") \"" ^ K_mark ^ "\" | \"tb (F x)\""]
    |> List.app (fn text => check (run_in \<^theory> text) stock_q);
  (*a variable that a branch of obtains closes is not a free variable of that name in another*)
  val _ = check_late (run_in \<^theory>
      "lemma obtains G where \"monoid (G :: q monoid) \<lbrakk>structure\<rbrakk>\" | \"monoid (G :: nat monoid) \<lbrakk>structure\<rbrakk>\"")
    "The type name \"q\" (line 1) in the type of the structure \"G\" cannot be read yet: only the structure \"G\", written after \"G\", provides it"
    "\"G\" before \"G\"";
  (*a type that the command declares after its bracket took effect is that type, not the short
    name that the bracket provides (10.4)*)
  val _ = check (run_in \<^theory>
      "datatype (structure \"G\" :: \"nat monoid\") q = Leaf | Node q term \"Node Leaf\"")
    "no error";
  (*so does a later mark on the long name of an instance (5.10)*)
  val long_later = error_text read "monoid (H :: q monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> lm \<lbrakk>structure\<rbrakk> \<Longrightarrow> True";
  val _ =
    if String.isSubstring "only the structure \"lm\", written after \"H\", provides it" long_later then ()
    else error ("Unexpected text: " ^ long_later);
  (*where Isabelle has a type of that name, the error says how to mean it*)
  val _ = \<^assert> (String.isSubstring
    "or write the intended type directly instead of the name; or please write \"Type_Notation_Test.q\" if that type is meant"
    (run_in \<^theory>
      "typedecl q lemma \"monoid (G :: q monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\" sorry"));
  (*R2 also inside a structure term: the type of an annotation there, also where Isabelle has a
    type of that name; a name in its term, for the mark whose structure term it is in; and a
    name in a compound structure, but not in the type written on it*)
  val _ = check_late (error_text read
      "monoid (F (x \<lbrakk>structure: monoid (M :: q monoid)\<rbrakk>)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True")
    "The type name \"q\" in the type of the structure \"M\" cannot be read yet: only the structure \"H\", written after \"M\", provides it"
    "\"H\" before \"M\"";
  val _ = \<^assert> (late (run_in \<^theory>
    "typedecl q lemma \"monoid (F (x \<lbrakk>structure: monoid (M :: q monoid)\<rbrakk>)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\" sorry"));
  val _ = \<^assert> (String.isPrefix "The type name \"q\" in the structure \"F (x" (error_text read
    "monoid (F ((x :: q) \<lbrakk>structure: holder (M :: nat holder)\<rbrakk>)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"));
  val _ = \<^assert> (late (error_text read
    "((x :: q) = x) \<lbrakk>structure: monoid (M :: q monoid)\<rbrakk> \<Longrightarrow> monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"));
  val _ = check_late (error_text read
      "monoid (f (G :: q monoid)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True")
    "The type name \"q\" in the structure \"f G\" cannot be read yet: only the structure \"H\", written after \"f G\", provides it"
    "\"H\" before \"f G\"";
  (*no later provider: a later mark that a binder limits, a later annotation*)
  val _ = \<^assert> (not_provided
    "monoid (G :: q monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (\<forall>K :: nat monoid. monoid K \<lbrakk>structure\<rbrakk> \<longrightarrow> True)");
  val _ = \<^assert> (not_provided
    "monoid (G :: q monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True \<lbrakk>structure: monoid (H :: nat monoid)\<rbrakk>");
  (*a structure whose concept comes from the name*)
  val _ = \<^assert> (String.isSubstring
    "\"hm\" (line 1) in the type of the structure \"K\" cannot be read yet: only the structure \"H\", written after \"K\", provides it"
    (run_in \<^theory> "term (structure \"K :: hm\") \"holder (H :: nat holder) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\""));
  (*the closure of a clause is a run of its own: a binder written at the head of the clause is
    not in it, so the mark on a variable that the closure binds holds its type (4.3, 4.8)*)
  val _ = check (run_in \<^theory>
    "inductive rq :: \"'a monoid \<Rightarrow> 'a list \<Rightarrow> bool\" where \"\<And>y :: q. monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> rq G y\"") "no error";
  val _ = check (run_in \<^theory>
    "inductive rb :: \"'a monoid \<Rightarrow> 'a list \<Rightarrow> bool\" where (structure \"G\" :: \"'a monoid\") \"\<And>y :: q. rb G y\"") "no error";
  (*a binder written at the head of the text is no closure, also without a type: the mark under it
    is limited by the run of it and of the binder after it*)
  val _ = \<^assert> (String.isSubstring "no structure here provides it" (run_in \<^theory>
    "lemma \"\<And>G. \<And>y :: q. monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> P G y\" sorry"));
  val _ = \<^assert> (not_provided "\<And>G. \<And>y :: q. monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> P G y");
  (*a bracket's inference parameters stay as they are for the marks after it (10.6)*)
  val _ = check (run_in \<^theory>
    "term (structure \"G\" :: \"_ monoid\") \"monoid (H :: ms) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x\"") "no error";
  val _ = check (run_in \<^theory>
    "term (structure \"G\" :: \"_ monoid\") \"\<forall>H :: ms. monoid H \<lbrakk>structure\<rbrakk> \<longrightarrow> (x :: q) = x\"") "no error";
  (*a short name in an annotation inside the structure term is read by the annotation*)
  val _ = \<^assert> (free_type "x" (read
    ("monoid (F ((x :: q) \<lbrakk>structure: monoid (M :: nat monoid)\<rbrakk>)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> " ^
      "monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True")) = \<^typ>\<open>nat list\<close>);
  (*the marks that the run of binders limits neither see nor count as later*)
  val _ = \<^assert> (not_provided
    "\<forall>G :: nat monoid. \<forall>H :: mq. monoid G \<lbrakk>structure\<rbrakk> \<longrightarrow> monoid H \<lbrakk>structure\<rbrakk> \<longrightarrow> H = H");

  (*a structure whose type is not known yet: inference parameters, which the types read by it
    share with it; through a view; two marks on one structure share them*)
  fun shares_parameter concept_type (G_type, x_type) =
    (case (G_type, x_type) of
      (Type (c, [A]), Type (l, [B])) => c = concept_type andalso l = list andalso A = B andalso is_TFree A
    | _ => false);
  fun free_G_x t = (free_type "G" t, free_type "x" t);
  val P14 = read "monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = (y :: q)";
  val _ = \<^assert> (shares_parameter monoid (free_G_x P14) andalso free_type "x" P14 = free_type "y" P14);
  val _ = \<^assert> (shares_parameter \<^type_name>\<open>group\<close> (free_G_x (read "monoid (G :: _ group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x")));
  val _ = \<^assert> (shares_parameter monoid (free_G_x (read "monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x")));
  val P15 = read "\<forall>G. monoid G \<lbrakk>structure\<rbrakk> \<longrightarrow> (x :: q) = x";
  val _ = \<^assert> (shares_parameter monoid (the (bound_type "G" P15), free_type "x" P15));
  (*a structure whose type an earlier mark reads keeps that mark's parameters: one type, no
    ambiguity; a message prints a parameter as _*)
  val P20 = read "monoid H \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (G :: ms) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x";
  val _ = \<^assert> (free_type "G" P20 = free_type "H" P20 andalso shares_parameter monoid (free_G_x P20));
  val P21 = read "monoid H \<lbrakk>structure\<rbrakk> \<Longrightarrow> (\<forall>G :: ms. monoid G \<lbrakk>structure\<rbrakk> \<longrightarrow> (x :: q) = x)";
  val _ = \<^assert> (bound_type "G" P21 = SOME (free_type "H" P21) andalso
    shares_parameter monoid (free_type "H" P21, free_type "x" P21));
  val _ = \<^assert> (String.isSubstring "monoid (G::_ list monoid)\")" (error_text read
    "monoid H \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (G :: mq) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x"));
\<close>

text \<open>a type left open in a mark of the bracket is the one that a later mark gives it, in every clause\<close>

consts poly :: "'b monoid \<Rightarrow> bool"
inductive tw :: "nat list monoid \<Rightarrow> nat \<Rightarrow> bool" for G
  where (structure "H :: _ monoid" and "G :: q monoid")
    t1: "poly H \<Longrightarrow> tw G 0" | t2: "poly H \<Longrightarrow> tw G 1"

ML \<open>
  val _ = [@{thm tw.t1}, @{thm tw.t2}] |> List.app (fn th =>
    if null (Term.add_tvars (Thm.prop_of th) []) andalso
      exists_Const (fn c => c = (\<^const_name>\<open>poly\<close>, \<^typ>\<open>nat monoid \<Rightarrow> bool\<close>)) (Thm.prop_of th)
    then () else error ("Unexpected type: " ^ ML_Syntax.print_term (Thm.prop_of th)));
\<close>

text \<open>in the head of a statement, a mark's own type sees the marks before it; the types after a
  mark in quotes see it\<close>

lemma assumes "monoid (G :: int monoid) \<lbrakk>structure\<rbrakk>" fixes x :: q shows "x = (x :: int list)"
  by (rule refl)

ML \<open>
  val _ = \<^assert> (String.isSubstring "no structure here provides it"
    (run_in \<^theory> "lemma structure \"G :: q monoid\" shows True by simp"));
  val ambiguous = run_in \<^theory>
    "context fixes H :: \"nat monoid\" (structure) begin lemma structure \"G :: q monoid\" shows \"(x :: q) = x\" sorry end";
  val _ = \<^assert> (String.isSubstring "Ambiguous type name \"q\"" ambiguous andalso
    String.isSubstring "nat list list" ambiguous);
\<close>

text \<open>a concept without a type of its own: its structure at the type of the concept; marks of
  any concepts on one structure read it at one type, in either order\<close>

ML \<open>
  fun pm_shares t =
    (case (free_type "G" t, free_type "x" t) of
      (Type (m, [Type (p, [B, A])]), Type (l, [Type (p', [B', A'])])) =>
        m = monoid andalso l = list andalso p = \<^type_name>\<open>prod\<close> andalso p' = p andalso
        A = A' andalso B = B'
    | _ => false);
  val _ = \<^assert> (pm_shares (read "pm (G :: _ monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x"));
  val P = read "\<forall>G :: _ monoid. pm G \<lbrakk>structure\<rbrakk> \<longrightarrow> (x :: q) = x";
  val _ = \<^assert> (case (bound_type "G" P, free_type "x" P) of
      (SOME (Type (_, [T])), Type (_, [U])) => T = U andalso is_Type T | _ => false);
  val _ = \<^assert> (case free_type "x" (read "pm (G :: _ group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x") of
      Type (l, [Type (p, [_, _])]) => l = list andalso p = \<^type_name>\<open>prod\<close> | _ => false);
  val _ = \<^assert> (pm_shares (read "monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> pm G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x"));
  val _ = \<^assert> (pm_shares (read "pm G \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x"));
  val _ = \<^assert> (free_type "x" (read "monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> natm G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x") = \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (free_type "x" (read "natm G \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x") = \<^typ>\<open>nat list\<close>);
  (*marks of concepts with different owners*)
  val group = \<^type_name>\<open>group\<close>;
  val _ = \<^assert> (shares_parameter group (free_G_x (read "group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x")));
  val _ = \<^assert> (shares_parameter group (free_G_x (read "monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x")));
  val _ = \<^assert> (free_type "x" (read "group (G :: nat group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x") = \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (free_type "x" (read "monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> group (G :: nat group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x") = \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (free_type "x" (read "group (G :: nat group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> ((x :: q) = x) \<lbrakk>structure: monoid G\<rbrakk>") = \<^typ>\<open>nat list\<close>);
  val _ = check (run_in \<^theory> "lemma structure \"G :: _ group\" shows \"monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x\" by simp") "no error";
\<close>

text \<open>an annotation in the structure of a mark: its fact read by the marks before it, its term
  with it\<close>

ML \<open>
  val _ = \<^assert> (free_type "M" (read "monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (F (x \<lbrakk>structure: monoid (M :: q monoid)\<rbrakk>)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> M = M") = \<^typ>\<open>nat list monoid\<close>);
  val _ = \<^assert> (free_type "x" (read "monoid (F ((x :: q) \<lbrakk>structure: monoid (M :: nat monoid)\<rbrakk>)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True") = \<^typ>\<open>nat list\<close>);
  val _ = check (run_in \<^theory>
    "context fixes K :: \"nat monoid\" (structure) begin lemma assumes \"monoid (F (x \<lbrakk>structure: monoid (H :: q monoid)\<rbrakk>)) \<lbrakk>structure\<rbrakk>\" shows True by simp end") "no error";
\<close>

text \<open>the messages of a check print types by the marks of the batch: the type of the theory
  by a name that reads back as it, the type of the block by its short name (10.7: the
  clash of types quotes it)\<close>

ML \<open>
  val clash =
    error_text read "monoid (G :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: u) = (y :: Type_Notation_Test.u)";
  val _ = \<^assert> (String.isSubstring "Type_Notation_Test.u" clash);
  val _ = \<^assert> (String.isSubstring "\"u\"" clash);
\<close>

text \<open>so do the typing reports of its atoms, which hovers show\<close>

ML \<open>
  (*the texts of the typing reports that the commands of text give in this thread, run at a
    position with an id, with PIDE's reports on; they still go where they went*)
  fun typing_reports text =
    let
      val seen = Synchronized.var "seen" ([]: string list);
      val me = Isabelle_Thread.self ();
      val old = ! Private_Output.report_fn;
      fun also ss =
        (if Isabelle_Thread.is_self me then Synchronized.change seen (fn rs => rs @ ss) else ();
         old ss);
      val result =
        Unsynchronized.setmp Private_Output.report_fn also
          (Print_Mode.with_modes [Print_Mode.PIDE]
            (run_at (Position.put_id "0" Position.start) \<^theory>)) text;
      fun typings (XML.Elem ((name, _), body)) =
            if name = Markup.typingN then cons (XML.content_of body) else fold typings body
        | typings (XML.Text _) = I;
    in
      check result "no error";
      fold (fn s => fold typings (the_default [] (try YXML.parse_body s))) (Synchronized.value seen) []
    end;
  val hovers =
    typing_reports
      ("lemma \"monoid (G :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> " ^
        "(x :: u) = x \<and> (y :: Type_Notation_Test.u) = y\" by simp");
  val _ = \<^assert> (member (op =) hovers "u" andalso member (op =) hovers "Type_Notation_Test.u");
  (*a value of an instance, which is also read on trial: its types are reported*)
  val in_value =
    typing_reports
      ("concept_instance hv: monoid where carrier = \"UNIV :: nat set\" " ^
        "mult = \"\<lambda>v w. hd [v]\" one = \"0 :: nat\" if k: \"monoid K\" (structure) for K by -");
  val _ = \<^assert> (member (op =) in_value "nat" andalso member (op =) in_value "nat list \<Rightarrow> nat");
\<close>

text \<open>a mark of the statement on a declared structure: the short names after it read by the
  declared type; a written "_" leaves the type of the structure unknown (12.8)\<close>

lemma fixes G :: "nat monoid" assumes "monoid G \<lbrakk>structure\<rbrakk>" fixes x :: q shows "x = (x :: nat list)"
  by (rule refl)

(*the type of the structure on the own for of a clause (4.8)*)
inductive te where "te y" if "monoid G" (structure) and "\<And>z :: q. z = y" for G :: "nat monoid"
ML \<open>val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>te\<close> = \<^typ>\<open>nat list \<Rightarrow> bool\<close>)\<close>

(*the type of the structure declared after its mark, before the type (10.6)*)
lemma assumes "monoid G" (structure) constrains G :: "nat monoid" fixes x :: q shows "x = (x :: nat list)"
  by (rule refl)

context fixes G :: "nat monoid"
begin
lemma assumes "monoid G \<lbrakk>structure\<rbrakk>" fixes x :: q shows "x = (x :: nat list)" by (rule refl)
end

lemma fixes G :: "nat group" assumes "monoid G" (structure) fixes x :: q shows "x = (x :: nat list)"
  by (rule refl)
lemma fixes G :: "nat group" assumes "group.monoid G" (structure) fixes x :: q shows "x = (x :: nat list)"
  by (rule refl)

lemma assumes "monoid (G :: 'a monoid) \<lbrakk>structure\<rbrakk>" fixes x :: q shows "x = (x :: 'a list)"
  by (rule refl)

ML \<open>
  fun not_known_yet text = String.isSubstring "which is not known yet" text;
  val _ = \<^assert> (not_known_yet (run_in \<^theory>
    "lemma assumes \"monoid (G :: _ monoid) \<lbrakk>structure\<rbrakk>\" fixes x :: q shows \"x = x\" by simp"));
  val _ = \<^assert> (not_known_yet (run_in \<^theory>
    "lemma structure \"G :: _ group\" fixes x :: q shows True by simp"));
  (*an annotation has inference parameters for its term, also inside the structure term of
    another mark: through a view; on a structure that an earlier mark has; one inside another*)
  fun free_M_x t = (free_type "M" t, free_type "x" t);
  val group = \<^type_name>\<open>group\<close>;
  val _ = \<^assert> (shares_parameter group (free_M_x (read
    "((x :: q) = x \<and> M = M) \<lbrakk>structure: monoid (M :: _ group)\<rbrakk>")));
  val _ = \<^assert> (shares_parameter group (free_M_x (read
    "monoid (F (((x :: q) = x \<and> M = M) \<lbrakk>structure: monoid (M :: _ group)\<rbrakk>)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True")));
  val _ = \<^assert> (shares_parameter monoid (free_G_x (read
    "monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (F ((x :: q) \<lbrakk>structure: monoid G\<rbrakk>)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True")));
  val P22 = read
    ("monoid (F (((((y :: q) = y \<and> N = N) \<lbrakk>structure: monoid (N :: ms)\<rbrakk>) \<and> M = M) " ^
      "\<lbrakk>structure: monoid (M :: _ monoid)\<rbrakk>)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True");
  val _ = \<^assert> (free_type "N" P22 = free_type "M" P22 andalso
    shares_parameter monoid (free_type "N" P22, free_type "y" P22));
  (*a structure whose type is no instance of the type of its concept provides no name whose
    meaning needs its type*)
  val _ = \<^assert> (not_provided "pm (G :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x");
  val _ = \<^assert> (not_provided "group (G :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x");
\<close>

text \<open>in the head of a statement, a type sees a mark written before it as the check reads that
  mark: one after a proposition with a trigger at its head (5.10), its structure term with keys,
  read with the marks before it; not one that cannot be read there, nor one written after it; an
  inference parameter in a mark's type is not known there\<close>

concept_instance (in group) one_sub: monoid
  where carrier = "{monoid.one (group.monoid \<S>)}" (transparent)
    mult = "\<lambda>_ _. monoid.one (group.monoid \<S>)" (transparent)  one = "monoid.one (group.monoid \<S>)" (transparent)
  by simp

lemma fixes G :: "nat group" assumes "one_sub\<^bsub>G\<^esub>" (structure) fixes x :: q
  shows "x = (x :: nat list)"
  by (rule refl)

ML \<open>
  (*the head of a statement after assumptions on G :: nat group, without a proof*)
  fun head_reads asms head =
    check (run_in \<^theory> ("lemma fixes G :: \"nat group\" assumes " ^ asms ^ " " ^ head)) "no error";
  val as_fact = "\"one_sub\<^bsub>G\<^esub>\" (structure)";
  (*monoid's ov is 'a list, group's is 'a set*)
  val x_ov = "fixes x :: ov shows \"x = (x :: nat list)\"";
  val _ = head_reads as_fact x_ov;
  val _ = head_reads "\"one_sub\<^bsub>G\<^esub> \<lbrakk>structure\<rbrakk> \<Longrightarrow> True\"" x_ov;
  val _ = head_reads as_fact "obtains x :: q where \"x = (x :: nat list)\"";
  val _ = head_reads as_fact "fixes x constrains x :: q shows \"x = (x :: nat list)\"";
  val _ = head_reads as_fact "structure \"M\" :: \"q monoid\" shows \"(M :: nat list monoid) = M\"";
  val _ = head_reads "\"monoid (one_sub\<^bsub>G\<^esub>)\" (structure)" x_ov;
  (*not the type of the theory*)
  val _ = check (run_in \<^theory>
      ("typedecl ov lemma fixes G :: \"nat group\" assumes " ^ as_fact ^ " " ^ x_ov))
    "no error";
  (*one mark read with an earlier one, which gives its trigger a structure; each with its
    position*)
  val _ = check (run_at (Position.put_id "0" Position.start) \<^theory>
      "lemma fixes G :: \"nat group\" (structure) assumes \"one_sub\" (structure) fixes x :: ov shows True")
    (cat_lines
     ["Ambiguous type name \"ov\" (line 1)",
      "Candidates:",
      "  nat set     (from \"Type_Notation_Test.group G\" (line 1))",
      "  nat list    (from \"Type_Notation_Test.monoid (group.one_sub G)\" (line 1))",
      "Please write one of the above candidate types",
      "Failed to parse type"]);
  (*the type of the structure not known there; also where only an inference parameter is open*)
  val _ = check (run_at (Position.put_id "0" Position.start) \<^theory>
      "lemma assumes \"one_sub\<^bsub>G :: _ group\<^esub>\" (structure) fixes x :: q shows True")
    (cat_lines
     ["The type abbreviation \"q\" (line 1) depends on the type of the structure \"one_sub\<^bsub>G::_ group\<^esub>\" (line 1), which is not known yet",
      "Please declare the type of \"one_sub\<^bsub>G::_ group\<^esub>\" before this place, or write the unfolded type instead of the abbreviation",
      "Failed to parse type"]);
  val _ = check (run_at (Position.put_id "0" Position.start) \<^theory>
      "lemma fixes H :: \"nat monoid\" (structure) assumes \"monoid (G :: (q \<times> _) monoid)\" (structure) fixes x :: q shows True")
    (cat_lines
     ["The type abbreviation \"q\" (line 1) depends on the type of the structure \"G::(nat list \<times> _) monoid\" (line 1), which is not known yet",
      "Please declare the type of \"G::(nat list \<times> _) monoid\" before this place, or write the unfolded type instead of the abbreviation",
      "Failed to parse type"]);
  (*a mark that cannot be read there does not count; the check refuses it*)
  val _ = \<^assert> (String.isSubstring "must be a concept fact" (run_in \<^theory>
    ("lemma fixes G :: \"nat monoid\" (structure) assumes \"(y :: nat) = y\" (structure) " ^ x_ov)));
  (*a mark written after the type: not seen*)
  val _ = \<^assert> (String.isSubstring "no structure here provides it" (run_in \<^theory>
    ("lemma fixes G :: \"nat group\" and x :: q assumes " ^ as_fact ^ " shows True")));
\<close>

text \<open>a mark after a proposition with a type written on it is read as the check reads it: the
  concept of a long name from its head, not from the written type\<close>

context cm begin
type_synonym cq = "'a set"
end

concept_instance icm: cm
  where carrier = "UNIV :: nat set" (transparent)  mult = "(+)" (transparent)  one = "0 :: nat" (transparent)
  by (simp_all add: add.commute)

lemma assumes "(icm :: nat monoid)" (structure) fixes x :: cq shows "x = (x :: nat set)"
  by (rule refl)

text \<open>refinements that add sorts to the type parameter: two marks on one structure share inference
  parameters, which carry the sorts' meet, also where a part of the type is not known under a type
  constructor (5.5, 10.6)\<close>

concept 'a mo = "('a::order) monoid" + assumes mo_triv: "True"
concept 'a mz = "('a::zero) monoid" + assumes mz_triv: "True"

ML \<open>
  val read_mo = Syntax.read_prop \<^context>;
  (*x :: (nat \<Rightarrow> 'a::order) list*)
  val _ = \<^assert>
    (case free_type "x" (read_mo
        "mo G \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (G :: (nat \<Rightarrow> _) monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x") of
      Type (l, [Type ("fun", [N, TFree (_, S)])]) => l = list andalso N = \<^typ>\<open>nat\<close> andalso S = \<^sort>\<open>order\<close>
    | _ => false);
  val _ = \<^assert> (shares_parameter monoid (free_G_x (read_mo
    "mo G \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x")));
  (*x :: 'a::{zero,order} list*)
  val _ = \<^assert>
    (case free_type "x" (read_mo
        "mo G \<lbrakk>structure\<rbrakk> \<Longrightarrow> mz G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x :: q) = x") of
      Type (l, [TFree (_, S)]) =>
        l = list andalso Sign.subsort \<^theory> (S, \<^sort>\<open>{zero, order}\<close>) andalso
          Sign.subsort \<^theory> (\<^sort>\<open>{zero, order}\<close>, S)
    | _ => false);
  (*cost 33: a short name read before the marks share their parameters, in a later mark's
    structure term or on a binder that a mark in its body needs*)
  val _ = \<^assert> (not_known_yet (error_text read_mo
    "mo G \<lbrakk>structure\<rbrakk> \<Longrightarrow> mz G \<lbrakk>structure\<rbrakk> \<Longrightarrow> monoid (H :: q monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> H = H"));
  val _ = \<^assert> (not_known_yet (error_text read_mo
    "mo G \<lbrakk>structure\<rbrakk> \<Longrightarrow> mz G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (\<And>K :: q monoid. monoid K \<lbrakk>structure\<rbrakk> \<Longrightarrow> True)"));
\<close>

text \<open>a key of two owners in the structure of a mark under a binder typed by a short name: read
  by the type of the binder, as where that type is written out\<close>

concept 'a pt = one :: 'a

ML \<open>
  fun same_reading ctxt (s, t) = Syntax.read_prop ctxt s aconv Syntax.read_prop ctxt t;
  val _ = \<^assert> (same_reading \<^context>
   ("monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> \<forall>G :: mq. monoid (F (one\<^bsub>G\<^esub>)) \<lbrakk>structure\<rbrakk> \<longrightarrow> True",
    "monoid (H :: nat monoid) \<lbrakk>structure\<rbrakk> \<Longrightarrow> \<forall>G :: nat list monoid. monoid (F (one\<^bsub>G\<^esub>)) \<lbrakk>structure\<rbrakk> \<longrightarrow> True"));
\<close>

context fixes H :: "nat monoid" (structure)
begin
ML \<open>
  val _ = \<^assert> (same_reading \<^context>
   ("\<forall>G :: mq. monoid (F (one\<^bsub>G\<^esub>)) \<lbrakk>structure\<rbrakk> \<longrightarrow> True",
    "\<forall>G :: nat list monoid. monoid (F (one\<^bsub>G\<^esub>)) \<lbrakk>structure\<rbrakk> \<longrightarrow> True"));
\<close>
end

end
