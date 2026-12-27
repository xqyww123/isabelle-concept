theory Composite_Name_Test
  imports Concept.Concept
begin

text \<open>The composite names (CONCEPT_D_VIEW_CHAIN_ABBREV_PLAN.md 3.1): a concept that owns its
  type has, for each chain of two or more views up its major chain, an abbreviation named as the
  outermost view of the chain.  ct3 owns no type, so the view ct4.ct3 leads to both ct3 and ct2,
  and there is no name ct4.ct2\<close>

concept 'a ct1 = c1 :: "'a set"
concept 'a ct2 = "'a ct1" + c2 :: 'a
concept 'a ct3 = "'a ct2"
concept 'a ct4 = "'a ct3" + c4 :: 'a
concept 'a ct5 = "'a ct4" + c5 :: 'a

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  fun check actual expected =
    if actual = expected then () else error ("Unexpected text:\n" ^ actual);
  fun full x = Sign.full_name thy (Binding.name x);
  val names = Concept_Type.reserved_view_names thy o full;
  val _ = \<^assert> (names "ct1" = []);
  val _ = \<^assert> (names "ct2" = ["ct1"]);
  val _ = \<^assert> (names "ct3" = []);
  val _ = \<^assert> (names "ct4" = ["ct3", "ct1"]);
  val _ = \<^assert> (names "ct5" = ["ct4", "ct3", "ct1"]);

  (*reading expands a composite name into its chain of views*)
  val read = Syntax.read_term ctxt;
  val _ = \<^assert> (read "ct5.ct1 (S :: 'a ct5)" aconv read "ct2.ct1 (ct4.ct3 (ct5.ct4 (S :: 'a ct5)))");
  val _ = \<^assert> (read "ct5.ct3 (S :: 'a ct5)" aconv read "ct4.ct3 (ct5.ct4 (S :: 'a ct5))");
  val _ = \<^assert> (read "ct4.ct1 (S :: 'a ct4)" aconv read "ct2.ct1 (ct4.ct3 (S :: 'a ct4))");
  (*also where the right-hand side of an abbreviation is read, which expands the internal
    abbreviations only: an abbreviation of the user over a composite name is one over the views,
    and folds back as such*)
  val _ =
    \<^assert> (Proof_Context.read_term_abbrev ctxt "ct5.ct1 (S :: 'a ct5)" aconv
      read "ct2.ct1 (ct4.ct3 (ct5.ct4 (S :: 'a ct5)))");
  val abbreviation = can (Consts.the_abbreviation (Sign.consts_of thy));
  val _ = \<^assert> (abbreviation (full "ct5" ^ ".ct1") andalso abbreviation (full "ct4" ^ ".ct1"));
  val _ = \<^assert> (not (abbreviation (full "ct4" ^ ".ct2") orelse abbreviation (full "ct4" ^ ".ct3")));
  val composite = Concept_Type.is_composite_name thy;
  val _ = \<^assert> (composite (full "ct5" ^ ".ct1") andalso composite (full "ct5" ^ ".ct3"));
  val _ = \<^assert> (not (composite (full "ct5" ^ ".ct4") orelse composite (full "ct5" ^ ".c5")));

  (*printing never folds it into the composite name; it hides the view ct4.ct3*)
  val _ =
    check (Protocol_Message.clean_output (Syntax.string_of_term ctxt (read "ct5.ct1 (S :: 'a ct5)")))
      "ct2.ct1 (ct5.ct4 S)";

  (*a theorem has the chain of views*)
  val c = Const (full "ct5" ^ ".ct1", \<^typ>\<open>'a ct5 \<Rightarrow> 'a ct1\<close>) $ Free ("S", \<^typ>\<open>'a ct5\<close>);
  val _ =
    \<^assert> (Thm.term_of (Thm.cterm_of ctxt c) aconv read "ct2.ct1 (ct4.ct3 (ct5.ct4 (S :: 'a ct5)))");
\<close>

text \<open>no field or qualifier of a concept below has the name of a concept on its major chain,
  ct2, which only the refinement ct3 leads to, included; the names of views are reserved for a
  constant of the block\<close>

ML \<open>
  fun header s =
    #1 (Scan.finite Token.stopper Concept_Package.header
      (filter Token.is_proper (Token.explode (Thy_Header.get_keywords thy) Position.none s)));
  fun error_of s =
    (Concept_Package.declare (header s) thy; "no error")
    handle ERROR msg => Protocol_Message.clean_output msg;
  val _ = check (error_of "'a ct6 = \"'a ct5\" + ct5 :: 'a")
    "You cannot name a component as \"ct5\" as it clashes with the ct5 concept of \"ct6\"";
  val _ = check (error_of "'a ct6 = \"'a ct5\" + ct4 :: 'a")
    "You cannot name a component as \"ct4\" as it clashes with the ct4 concept of \"ct6\"";
  val _ = check (error_of "'a ct6 = \"'a ct5\" + ct3 :: 'a")
    "You cannot name a component as \"ct3\" as it clashes with the ct3 concept of \"ct6\"";
  val _ = check (error_of "'a ct6 = \"'a ct5\" + ct1: \"'a ct1\"")
    "You cannot name a component as \"ct1\" as it clashes with the ct1 concept of \"ct6\"";
  val _ = check (error_of "'a ct6 = \"'a ct5\" + ct2 :: 'a")
    "You cannot name a component as \"ct2\" as it clashes with the ct2 concept of \"ct6\"";
\<close>

text \<open>what the declaration prints: the view of the major parent and the composite names, in the
  order of the chain, then the fields; no ct5.ct2\<close>
ML \<open>
  val _ =
    check
      (Protocol_Message.clean_output (Pretty.string_of
        (Concept_Package.pretty_constants thy (header "'a ct5 = \"'a ct4\" + c5 :: 'a"))))
      ("Defined the new constants\n" ^
       "  ct5 :: \"'a ct5 \<Rightarrow> bool\"\n" ^
       "  ct5.ct4 :: \"'a ct5 \<Rightarrow> 'a ct4\"\n" ^
       "  ct5.ct3 :: \"'a ct5 \<Rightarrow> 'a ct2\"\n" ^
       "  ct5.ct1 :: \"'a ct5 \<Rightarrow> 'a ct1\"\n" ^
       "  ct5.c5 :: \"'a ct5 \<Rightarrow> 'a\"");
\<close>

context ct5 begin
local_setup \<open>fn lthy =>
  let
    fun refused b =
      (Local_Theory.define ((b, NoSyn), ((Binding.empty, []), \<^term>\<open>0::nat\<close>)) lthy; "no error")
      handle ERROR msg => Protocol_Message.clean_output msg;
    val _ = check (refused \<^binding>\<open>ct4\<close>)
      "The constant name \"ct4\" is already bound to the constant ct5.ct4";
    val _ = check (refused \<^binding>\<open>ct1\<close>)
      "The constant name \"ct1\" is already bound to the constant ct5.ct1";
    val _ = check (refused \<^binding>\<open>ct2\<close>) "no error";
    fun refused_abbrev b =
      (Local_Theory.abbrev Syntax.mode_default ((b, NoSyn), \<^term>\<open>0::nat\<close>) lthy;
        "no error")
      handle ERROR msg => Protocol_Message.clean_output msg;
    val _ = check (refused_abbrev \<^binding>\<open>ct3\<close>)
      "The constant name \"ct3\" is already bound to the constant ct5.ct3";
  in lthy end\<close>
end

section \<open>The option no_type_reuse (CONCEPT_MAJOR_PARENT_NAME_PLAN.md 5)\<close>

text \<open>a concept with a major parent and no leaves of its own: with the option it owns its type,
  without it is a refinement; on a concept that owns its type anyway the option changes nothing.
  ct7 is on the refinement ct3: the view ct7.ct3 leads to the type of ct2, and ct7.ct1 is a
  composite name\<close>

concept (no_type_reuse) 'a ct7 = "'a ct3"
concept 'a ct8 = "'a ct2"
concept (no_type_reuse) 'a ct9 = "'a ct2" + c9 :: 'a
concept 'a ct10 = "'a ct2" + c9 :: 'a

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  fun full x = Sign.full_name thy (Binding.name x);
  fun owns x = #owner (Concept_Type.the_info thy (full x)) = full x;
  val names = Concept_Type.reserved_view_names thy o full;
  val _ = \<^assert> (owns "ct7" andalso not (owns "ct8") andalso owns "ct9" andalso owns "ct10");
  (*its type is printed by its own name; that of a refinement is the type it shares*)
  fun printed s =
    Protocol_Message.clean_output (Syntax.string_of_typ ctxt (Syntax.read_typ ctxt s));
  val _ = \<^assert> (printed "'a ct7" = "'a ct7" andalso printed "'a ct8" = "'a ct2");
  (*the view of its major parent, the composite names above it, its equality*)
  val _ = \<^assert> (names "ct7" = ["ct3", "ct1"] andalso names "ct8" = []);
  val _ = \<^assert> (Concept_Type.is_composite_name thy (full "ct7" ^ ".ct1"));
  val _ = \<^assert> (is_some (Concept_Type.equality thy (full "ct7")));
  val _ = \<^assert> (is_none (Concept_Type.equality thy (full "ct8")));
  (*the option on a concept owning its type: the same as without it*)
  fun shape x = let val {parent, views, ...} = Concept_Type.the_info thy (full x) in (parent, length views) end;
  val _ = \<^assert> (shape "ct9" = shape "ct10");
  val _ = \<^assert> (names "ct9" = names "ct10");
  val _ = \<^assert> (printed "'a ct9" = "'a ct9");
\<close>

text \<open>an instance of it by the name of its major parent, whose view gives back the value\<close>

setup \<open>fn thy =>
  let
    fun def (q, n) c wh thy =
      Concept_Type.define_instance (Proof_Context.init_global thy)
        {family = NONE, name = Binding.qualify true q (Binding.name n), define = true,
         concept = ([\<^typ>\<open>int\<close>], Sign.full_name thy (Binding.name c)), params = [],
         where_ =
          map (pair true o apfst (fn p => [(p, Position.none)])) wh,
         premises = [], conditions = NONE} thy
      |> (fn {define, ...} => define [] thy)
      |> snd;
  in
    thy
    |> def ("z", "ct2") "ct2" [("c1", "UNIV"), ("c2", "0")]
    |> def ("z", "ct7") "ct7" [("ct3", "z.ct2")]
  end\<close>

lemma "ct7.ct3 z.ct7 = z.ct2" by simp

end
