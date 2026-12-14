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
  where carrier = "UNIV :: 'a list set"  mult = "(@)"  one = "[]"
  by auto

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
    {concept = c, structure_type = T, type_then = read, written = K s, pos = pos};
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
     "  nat list    (from \"monoid G\" (line 1))",
     "  int list    (from \"monoid H\" (line 1))",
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

end
