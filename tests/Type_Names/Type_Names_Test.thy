(*types declared in the blocks of concepts and in the contexts of instances: as in stock Isabelle;
  their short names are the stock aliases of the declaring block, and come through the qualifiers
  of blocks and instance contexts elsewhere (design D 10)*)
theory Type_Names_Test
  imports Concept.Concept
begin

ML \<open>
  fun check actual expected =
    if actual = expected then ()
    else error ("Unexpected text:\n" ^ actual ^ "\nExpected:\n" ^ expected);
  (*commands as a user writes them, in a theory: the first error, or "no error"*)
  fun run_in thy text =
    let
      fun run [] _ = "no error"
        | run (tr :: trs) st =
            (case Toplevel.command_errors tr st of
              ([], SOME st') => run trs st'
            | (errs, _) => cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs));
    in
      run (Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.none text)
        (Toplevel.make_state (SOME (Context.Theory thy)))
    end;
  fun read_error ctxt s =
    (case Exn.result (Syntax.read_typ ctxt) s of
      Exn.Res _ => "no error"
    | Exn.Exn exn => Protocol_Message.clean_output (Runtime.exn_message exn));
  (*T prints as the expected text, which reads back as T*)
  fun prints ctxt T expected =
    let val s = Protocol_Message.clean_output (Syntax.string_of_typ ctxt T)
    in check s expected; \<^assert> (Syntax.read_typ ctxt s = T) end;
  (*a declaration in a context gives what it gives in a context that fixes 'a, the control: the
    same error, or none; and the expected error, if any*)
  fun as_control thy target decl expected =
    let
      val actual = run_in thy ("context " ^ target ^ " begin " ^ decl ^ " end");
      val control = run_in thy ("context fixes x :: 'a begin " ^ decl ^ " end");
    in
      check actual control;
      \<^assert> (if expected = "" then actual = "no error" else String.isPrefix expected actual)
    end;
\<close>


section \<open>Declarations in the block of a concept\<close>

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes unit: "one \<in> carrier"
begin

type_synonym 'b q = "'b list"
datatype tr = Lf | Nd tr tr
typedecl u
typedef tb = "{True}" by auto
typedef 'b bx = "UNIV :: 'b set" by auto

ML \<open>
  val ctxt = \<^context>;
  val tr = Type (\<^type_name>\<open>monoid.tr\<close>, []);
  val _ = \<^assert> (Syntax.read_typ ctxt "nat q" = \<^typ>\<open>nat list\<close>);
  val _ = \<^assert> (Syntax.read_typ ctxt "'a q" = \<^typ>\<open>'a list\<close>);
  val _ = \<^assert> (Syntax.read_typ ctxt "tr" = tr);
  val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>monoid.Nd\<close> = tr --> tr --> tr);
  val _ = \<^assert> (Syntax.read_typ ctxt "u" = Type (\<^type_name>\<open>monoid.u\<close>, []));
  val _ = \<^assert> (Syntax.read_typ ctxt "tb" = Type (\<^type_name>\<open>monoid.tb\<close>, []));
  val _ = \<^assert> (Syntax.read_typ ctxt "nat bx" = Type (\<^type_name>\<open>monoid.bx\<close>, [\<^typ>\<open>nat\<close>]));
  (*the short names print here; a type synonym prints expanded*)
  val _ = prints ctxt tr "tr";
  val _ = prints ctxt (Type (\<^type_name>\<open>monoid.u\<close>, [])) "u";
  val _ = prints ctxt \<^typ>\<open>nat list\<close> "nat list";
\<close>

primrec leaves :: "tr \<Rightarrow> nat" where
  "leaves Lf = 1"
| "leaves (Nd l r) = leaves l + leaves r"

lemma "(x :: u) = x" by simp

end

text \<open>a declaration that depends on the type parameter of the block is refused as where 'a is
  fixed; so is a type argument named as the type parameter of the block\<close>

ML \<open>
  val as_block = as_control \<^theory> "monoid";
  val _ = as_block "type_synonym q2 = \"'a list\"" "Extra variables on rhs: \"'a\"";
  val _ = as_block "datatype d2 = D2 'a" "Extra type variables on right-hand side: \"'a\"";
  val _ = as_block "typedef t2 = \"UNIV :: 'a set\" by auto" "Extra type variables in representing set";
  val _ = as_block "typedecl 'a t3" "Locally fixed type arguments";
  val _ = as_block "typedef 'a t4 = \"UNIV :: 'a set\" by auto" "Locally fixed type arguments";
\<close>


section \<open>Outside the block\<close>

text \<open>the long names read; a short name is what it is in stock Isabelle, also where a structure
  of the concept is at hand\<close>

ML \<open>
  val ctxt = \<^context>;
  val tr = Type (\<^type_name>\<open>monoid.tr\<close>, []);
  val _ = \<^assert> (Syntax.read_typ ctxt "monoid.tr" = tr);
  val _ = \<^assert> (Syntax.read_typ ctxt "nat monoid.q" = \<^typ>\<open>nat list\<close>);
  val _ = check (read_error ctxt "tr") "Undefined type name: \"tr\"\nFailed to parse type";
  val _ = prints ctxt tr "monoid.tr";
\<close>

typedecl u

ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "u" = Type (\<^type_name>\<open>Type_Names_Test.u\<close>, []))\<close>

ML \<open>
  fun undefined_tr text =
    check (run_in \<^theory> text) "Undefined type name: \"tr\"\nFailed to parse type";
  val _ = undefined_tr "lemma fixes G :: \"nat monoid\" and x :: tr assumes \"monoid G\" (structure) shows \"x = x\" by simp";
  val _ = undefined_tr "lemma fixes x :: tr structure \"G\" :: \"nat monoid\" shows \"x = x\" by simp";
  val _ = undefined_tr "concept 'a m2 = \"'a monoid\" + c :: tr";
  val _ = check (run_in \<^theory> "lemma fixes x :: monoid.tr structure \"G\" :: \"nat monoid\" shows \"x = x\" by simp") "no error";
  val _ = check (run_in \<^theory> "concept 'a m2 = \"'a monoid\" + c :: monoid.tr") "no error";
\<close>


section \<open>The context of an instance\<close>

concept_instance lm: monoid
  where carrier = "UNIV :: 'a list set" (transparent)  mult = "(@)" (transparent)  one = "[]" (transparent)
  by -

text \<open>declarations there are those in a context that fixes 'a\<close>

ML \<open>
  val as_lm = as_control \<^theory> "lm";
  val _ = as_lm "type_synonym q2 = \"'a list\"" "Extra variables on rhs: \"'a\"";
  val _ = as_lm "datatype d2 = D2 'a" "Extra type variables on right-hand side: \"'a\"";
  val _ = as_lm "typedef t2 = \"UNIV :: 'a set\" by auto" "Extra type variables in representing set";
  val _ = as_lm "typedecl 'a t3" "Locally fixed type arguments";
  val _ = as_lm "typedef 'a t4 = \"UNIV :: 'a set\" by auto" "Locally fixed type arguments";
  val _ = as_lm "type_synonym 'b q5 = \"'b list\"" "";
  val _ = as_lm "datatype d6 = E1 | E2 d6" "";
\<close>

context lm begin
datatype sq = S1 | S2 sq
ML \<open>
  val sq = Type (\<^type_name>\<open>lm.sq\<close>, []);
  val _ = \<^assert> (Syntax.read_typ \<^context> "sq" = sq);
  val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>lm.S2\<close> = sq --> sq);
  val _ = prints \<^context> sq "sq";
\<close>
end


section \<open>A type whose generated constant is a name of the concept (design D 14.73)\<close>

text \<open>monoid's tr gives monoid.case_tr; a datatype tr in the context of an instance of monoid
  would bind case_tr there to another term\<close>

concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"

concept_instance (in group) gm: monoid = "group.monoid \<S>" (transparent)
  done

ML \<open>
  val _ = check (run_in \<^theory> "context group.gm begin datatype tr = G3 end")
    (cat_lines
     ["The name \"case_tr\" is already bound to \"monoid.case_tr\" in concept \"monoid\"",
      "The instance context \"group.gm\" cannot bind it to another term",
      "Please use a different name"]);
\<close>


section \<open>A type parameter named as the type parameter of the block\<close>

text \<open>type_synonym and datatype take a type parameter named as the fixed \<open>'a\<close> of the block: it
  is a parameter of its own, without the sort of the block's \<open>'a\<close>, and the type takes as many
  arguments in the block as outside (type_parameter_shadowing)\<close>

concept ('a::order) ord_c = top_c :: 'a
begin

type_synonym 'a relation = "('a \<times> 'a) set"
datatype 'a box = Box 'a

ML \<open>
  val ctxt = \<^context>;
  val box = \<^type_name>\<open>ord_c.box\<close>;
  val _ = \<^assert> (Syntax.read_typ ctxt "'b relation" = \<^typ>\<open>('b \<times> 'b) set\<close>);
  val _ = \<^assert> (Syntax.read_typ ctxt "'a box" = Type (box, [TFree ("'a", \<^sort>\<open>order\<close>)]));
  val _ = \<^assert> (Sign.arity_number \<^theory> box = 1);
  (*the constructor's type variable has the default sort, not that of the block's 'a*)
  val _ =
    \<^assert> (map snd (Term.add_tvarsT (Sign.the_const_type \<^theory> \<^const_name>\<open>ord_c.Box\<close>) []) =
      [\<^sort>\<open>type\<close>]);
\<close>

end

ML \<open>
  val ctxt = \<^context>;
  val _ = \<^assert> (Syntax.read_typ ctxt "nat ord_c.box" = Type (\<^type_name>\<open>ord_c.box\<close>, [\<^typ>\<open>nat\<close>]));
  val _ = \<^assert> (Syntax.read_typ ctxt "nat ord_c.relation" = \<^typ>\<open>(nat \<times> nat) set\<close>);
\<close>

text \<open>in the context of an instance whose \<open>'a\<close> has a sort: the same\<close>

concept_instance lo: monoid
  where carrier = "UNIV :: ('a::order) set" (transparent)  mult = "\<lambda>x y. x" (transparent)  one = "undefined" (transparent)
  by -

context lo begin
datatype 'a box3 = Box3 'a
ML \<open>
  val box3 = \<^type_name>\<open>lo.box3\<close>;
  val _ = \<^assert> (Syntax.read_typ \<^context> "'a box3" = Type (box3, [TFree ("'a", \<^sort>\<open>order\<close>)]));
  val _ =
    \<^assert> (map snd (Term.add_tvarsT (Sign.the_const_type \<^theory> \<^const_name>\<open>lo.Box3\<close>) []) =
      [\<^sort>\<open>type\<close>]);
\<close>
end

text \<open>in the context of an instance and in a block whose \<open>'a\<close> has no sort, as where \<open>'a\<close> is fixed\<close>

ML \<open>
  val _ = as_lm "type_synonym 'a rel2 = \"('a \<times> 'a) set\"" "";
  val _ = as_lm "datatype 'a box2 = Box2 'a" "";
  val _ = as_block "type_synonym 'a rel2 = \"('a \<times> 'a) set\"" "";
  val _ = as_block "datatype 'a box2 = Box2 'a" "";
\<close>


section \<open>Short names through the qualifiers of a block\<close>

text \<open>a block and the context of an instance carry the qualifiers of their lookup chain, and type
  names are read and printed through them as fact names are (default_fact_qualifiers): in a block
  opened again, in the block of a child concept, and in the context of an instance\<close>

context monoid begin
ML \<open>
  val ctxt = \<^context>;
  val tr = Type (\<^type_name>\<open>monoid.tr\<close>, []);
  val _ = \<^assert> (Syntax.read_typ ctxt "tr" = tr);
  val _ = prints ctxt tr "tr";
  val _ = \<^assert> (\<^type_name>\<open>tr\<close> = "Type_Names_Test.monoid.tr" andalso \<^typ>\<open>tr\<close> = tr);
  (*monoid.u hides the theory's u, which prints by a name that reads back*)
  val _ = \<^assert> (Syntax.read_typ ctxt "u" = Type (\<^type_name>\<open>monoid.u\<close>, []));
  val _ = prints ctxt (Type (\<^type_name>\<open>Type_Names_Test.u\<close>, [])) "Type_Names_Test.u";
\<close>
text \<open>@{type tr}\<close>
end

text \<open>in the block of a child concept: the parent's types, and its own before the parent's, also
  in the recursive occurrence of a datatype\<close>

context group begin
datatype u = U0 | U1 u
ML \<open>
  val ctxt = \<^context>;
  val tr = Type (\<^type_name>\<open>monoid.tr\<close>, []);
  val gu = Type (\<^type_name>\<open>group.u\<close>, []);
  val _ = \<^assert> (Syntax.read_typ ctxt "tr" = tr);
  val _ = prints ctxt tr "tr";
  val _ = \<^assert> (Syntax.read_typ ctxt "u" = gu);
  val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>group.U1\<close> = gu --> gu);
  val _ = prints ctxt (Type (\<^type_name>\<open>monoid.u\<close>, [])) "monoid.u";
\<close>
end

text \<open>opened again, without the alias of the declaration: the chain puts group before monoid\<close>

context group begin
ML \<open>
  val ctxt = \<^context>;
  val gu = Type (\<^type_name>\<open>group.u\<close>, []);
  val _ = \<^assert> (Syntax.read_typ ctxt "u" = gu);
  val _ = prints ctxt gu "u";
  val _ = prints ctxt (Type (\<^type_name>\<open>monoid.u\<close>, [])) "monoid.u";
\<close>
end

text \<open>in the context of a global instance: the instance's own names, then its concept's chain\<close>

context lm begin
typedecl u
end

context lm begin
ML \<open>
  val ctxt = \<^context>;
  val tr = Type (\<^type_name>\<open>monoid.tr\<close>, []);
  val _ = \<^assert> (Syntax.read_typ ctxt "tr" = tr);
  val _ = prints ctxt tr "tr";
  val _ = \<^assert> (Syntax.read_typ ctxt "sq" = Type (\<^type_name>\<open>lm.sq\<close>, []));
  val _ = \<^assert> (Syntax.read_typ ctxt "u" = Type (\<^type_name>\<open>lm.u\<close>, []));
\<close>
end

text \<open>in the context of a member of a family: the names of the members with the same head, here
  the member of monoid that the member of a refinement continues\<close>

concept 'a cmo = "'a monoid" + assumes cmo_triv: "True"

concept_family tfam

concept_instance tfam: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by -

concept_instance tfam: cmo
  by -

context tfam.monoid begin
typedecl fu
end

context tfam.cmo begin
ML \<open>
  val fu = Type (\<^type_name>\<open>tfam.monoid.fu\<close>, []);
  val _ = \<^assert> (Syntax.read_typ \<^context> "fu" = fu);
  val _ = prints \<^context> fu "fu";
\<close>
end

text \<open>in the context of an instance in a concept: only the chain of the concept it is in, so pt0's
  types are read; the types of the instance's own concept, not on that chain, are written with
  their long names\<close>

concept 'a pt0 = pt_c :: 'a

context pt0 begin
typedecl pv
end

concept_instance (in pt0) pm: monoid
  where carrier = "UNIV :: 'a set" (transparent)  mult = "\<lambda>x y. x" (transparent)  one = "pt0.pt_c \<S>" (transparent)
  by -

context pt0.pm begin
ML \<open>
  val ctxt = \<^context>;
  val _ = check (read_error ctxt "tr") "Undefined type name: \"tr\"\nFailed to parse type";
  val _ = \<^assert> (Syntax.read_typ ctxt "monoid.tr" = Type (\<^type_name>\<open>monoid.tr\<close>, []));
  val _ = \<^assert> (Syntax.read_typ ctxt "pv" = Type (\<^type_name>\<open>pt0.pv\<close>, []));
\<close>
end

end
