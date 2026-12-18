(*declarations of types outside the blocks of concepts, which are as without the table*)
theory Type_Notation_Stock_Test
  imports Type_Notation_Test
begin

type_synonym 'b ts = "'b list"
typedecl td
datatype dt = D1 | D2 dt
typedef tf = "{True}" by blast

ML \<open>
  val ctxt = \<^context>;
  val _ = \<^assert> (Syntax.read_typ ctxt "nat ts" = \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (Syntax.read_typ ctxt "td \<times> dt \<times> tf" =
    HOLogic.mk_prodT (Type (\<^type_name>\<open>td\<close>, []),
      HOLogic.mk_prodT (Type (\<^type_name>\<open>dt\<close>, []), Type (\<^type_name>\<open>tf\<close>, []))));
\<close>

text \<open>a name that a concept has declared, declared as a type of the theory\<close>

datatype q = Q1 | Q2 q
type_synonym 'b r = "'b \<Rightarrow> 'b"

ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "q" = Type (\<^type_name>\<open>q\<close>, []));
  val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>Q2\<close> =
    Type (\<^type_name>\<open>q\<close>, []) --> Type (\<^type_name>\<open>q\<close>, []));
  val _ = \<^assert> (Syntax.read_typ \<^context> "nat r" = \<^typ>\<open>nat \<Rightarrow> nat\<close>);
\<close>

context monoid begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "q" = \<^typ>\<open>'a list\<close>)\<close>
end

text \<open>outside every block and mark no type has a short name: the types print as without the
  table, also those whose names are short names (10.7)\<close>

ML \<open>
  val ctxt = \<^context>;
  val _ =
    [\<^type_name>\<open>td\<close>, \<^type_name>\<open>dt\<close>, \<^type_name>\<open>tf\<close>, \<^type_name>\<open>q\<close>,
     \<^type_name>\<open>monoid.u\<close>, \<^type_name>\<open>Type_Notation_Test.u\<close>, \<^type_name>\<open>nat\<close>]
    |> List.app (fn c =>
      \<^assert> (is_none (Proof_Context.Short_Type_Name.invoke (Context.Proof ctxt) (ctxt, c) NONE)));
  val _ = prints ctxt (Type (\<^type_name>\<open>td\<close>, [])) "td";
  val _ = prints ctxt (Type (\<^type_name>\<open>dt\<close>, [])) "dt";
  val _ = prints ctxt (Type (\<^type_name>\<open>q\<close>, [])) "q";
  val _ = prints ctxt (Type (\<^type_name>\<open>Type_Notation_Test.u\<close>, [])) "u";
\<close>

text \<open>a locale\<close>

locale l = fixes x :: 'a
begin

type_synonym lt = "nat list"
typedecl lu
datatype ld = LD ld | LE

ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "lt" = \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (Syntax.read_typ \<^context> "lu" = Type (\<^type_name>\<open>l.lu\<close>, []));
  val _ = \<^assert> (Syntax.read_typ \<^context> "ld" = Type (\<^type_name>\<open>l.ld\<close>, []));
  (*a name that a concept has declared*)
  val _ = \<^assert> (Syntax.read_typ \<^context> "q" = Type (\<^type_name>\<open>q\<close>, []));
  (*the types of the locale print by their stock aliases*)
  val _ = prints \<^context> (Type (\<^type_name>\<open>l.lu\<close>, [])) "lu";
  val _ = prints \<^context> (Type (\<^type_name>\<open>l.ld\<close>, [])) "ld";
\<close>

end

ML \<open>
  val thy = \<^theory>;
  val _ = check (run_in thy "context l begin type_synonym t = \"'a list\" end")
    (cat_lines
     ["Extra variables on rhs: \"'a\"", "The error(s) above occurred in type abbreviation \"t\""]);
  val _ = check (run_in thy "context fixes x :: 'a begin type_synonym t = \"'a list\" end")
    (cat_lines
     ["Extra variables on rhs: \"'a\"", "The error(s) above occurred in type abbreviation \"t\""]);
  val _ = check (run_in thy "class cc = fixes c0 :: 'a begin type_synonym t = \"'a list\" end")
    (cat_lines
     ["Extra variables on rhs: \"'a\"", "The error(s) above occurred in type abbreviation \"t\""]);
  (*a type variable that is neither a parameter nor fixed, and a schematic one: refused in the
    block of a concept as in a locale*)
  fun as_in_locale rhs =
    let
      val in_concept = run_in thy ("context monoid begin type_synonym t = " ^ quote rhs ^ " end");
      val _ = \<^assert> (in_concept <> "no error");
    in check in_concept (run_in thy ("context l begin type_synonym t = " ^ quote rhs ^ " end")) end;
  val _ = as_in_locale "'a \<times> 'z";
  val _ = as_in_locale "'a \<times> ?'z";
  val _ = check (run_in thy "context l begin type_synonym 'a t = \"'a list\" end")
    "Locally fixed type arguments \"'a\" in type declaration \"t\"";
  val _ = check (run_in thy "context monoid begin type_synonym 'a t = \"'a list\" end")
    "Locally fixed type arguments \"'a\" in type declaration \"t\"";
\<close>

end
