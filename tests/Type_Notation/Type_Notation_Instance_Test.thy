(*short names of types in the context of an instance, and types of Isabelle with the name of a
  short name, declared in a block or older than the short name; aliases in blocks*)
theory Type_Notation_Instance_Test
  imports Type_Notation_Datatype_Test
begin

section \<open>The context of an instance\<close>

text \<open>lm is a monoid of lists: the short names of monoid are read at its type.  The type u of
  the theory was there before the block: the short name wins\<close>

context lm begin
ML \<open>
  val ctxt = \<^context>;
  val _ = \<^assert> (Syntax.read_typ ctxt "q" = \<^typ>\<open>'a list list\<close>);
  val _ = \<^assert> (Syntax.read_typ ctxt "(nat, bool) r" = \<^typ>\<open>'a list \<times> nat \<Rightarrow> bool\<close>);
  val _ = \<^assert> (Syntax.read_typ ctxt "nat pair" = \<^typ>\<open>nat \<times> nat\<close>);
  val _ = \<^assert> (Syntax.read_typ ctxt "tr" = Type (\<^type_name>\<open>monoid.tr\<close>, []));
  val _ = \<^assert> (Syntax.read_typ ctxt "u" = Type (\<^type_name>\<open>monoid.u\<close>, []));
\<close>
lemma "length (xs :: q) = length xs" by simp
end


section \<open>A type declared in a block with the name of a short name\<close>

text \<open>In the context of an instance a declared type is a type of the theory.  It is accepted,
  its name means it from there to the end of the block, and its recursive occurrences are
  itself; the other short names are read as before\<close>

context lm begin
datatype sq = S1 | S2 sq
type_synonym sr = nat
ML \<open>
  val sq = Type (\<^type_name>\<open>lm.sq\<close>, []);
  val _ = \<^assert> (Syntax.read_typ \<^context> "sq" = sq);
  val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>lm.S2\<close> = sq --> sq);
  val _ = \<^assert> (Syntax.read_typ \<^context> "sr" = \<^typ>\<open>nat\<close>);
  val _ = \<^assert> (Syntax.read_typ \<^context> "q" = \<^typ>\<open>'a list list\<close>);
  (*no structure provides sq any more, so the type prints by it*)
  val _ = check (Protocol_Message.clean_output (Syntax.string_of_typ \<^context> sq)) "sq";
\<close>
lemma "(x :: sq) = x" by simp
end

text \<open>the block entered again starts from the names of the theory\<close>

context lm begin
ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "sq" = \<^typ>\<open>'a list list\<close>);
  val _ = \<^assert> (Syntax.read_typ \<^context> "sr" = \<^typ>\<open>'a list list\<close>);
\<close>
end

text \<open>outside the block the type is written by its long name; its short name is the name of a
  short name that no structure provides there\<close>

ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "lm.sq" = Type (\<^type_name>\<open>lm.sq\<close>, []));
  val _ = check (read_error \<^context> "sq")
    (cat_lines
     ["Undefined type name: \"sq\"",
      "It is a type name of concept \"monoid\", but no structure here provides it",
      "Please write the intended type directly instead of the name",
      "Failed to parse type"]);
\<close>

text \<open>in a nested context of the block, and in a statement with the instance as its target\<close>

context lm begin
context begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "q" = \<^typ>\<open>'a list list\<close>)\<close>
datatype ov = O1 | O2 ov
ML \<open>
  val ov = Type (\<^type_name>\<open>lm.ov\<close>, []);
  val _ = \<^assert> (Syntax.read_typ \<^context> "ov" = ov);
  val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>lm.O2\<close> = ov --> ov);
\<close>
end
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "ov" = Type (\<^type_name>\<open>lm.ov\<close>, []))\<close>
end

context lm begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "ov" = \<^typ>\<open>'a list list\<close>)\<close>
end

lemma (in lm) "TYPE(q) = TYPE('a list list)" by (rule refl)

text \<open>An alias in the block of a concept of a name that its structure provides is refused,
  whatever it points to\<close>

ML \<open>
  val _ = check (run_in \<^theory> "context monoid begin type_alias ov = nat end")
    (cat_lines
     ["The alias \"ov\" (line 1) is not allowed in concept, because the concept mechanism takes over the parsing of this short name",
      "Please write \"Nat.nat\" instead"]);
\<close>

text \<open>A short name that the block declares after an alias of the same name is the newer one:
  it is read, and the recursive occurrences of the datatype are itself.  Also where the alias
  was made in a nested context\<close>

context monoid begin
type_alias tz = nat
datatype tz = Lz | Nz tz tz
type_alias sz = nat
type_synonym sz = "'a set"
ML \<open>
  val tz = Type (\<^type_name>\<open>monoid.tz\<close>, []);
  val _ = \<^assert> (Syntax.read_typ \<^context> "tz" = tz);
  val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>monoid.Nz\<close> = tz --> tz --> tz);
  val _ = \<^assert> (Syntax.read_typ \<^context> "sz" = \<^typ>\<open>'a set\<close>);
\<close>
end

context monoid begin
context begin
type_alias tn = nat
end
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "tn" = \<^typ>\<open>nat\<close>)\<close>
datatype tn = T1 | T2 tn
ML \<open>
  val tn = Type (\<^type_name>\<open>monoid.tn\<close>, []);
  val _ = \<^assert> (Syntax.read_typ \<^context> "tn" = tn);
  val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>monoid.T2\<close> = tn --> tn);
\<close>
end

text \<open>a short name declared in a nested context is read in the outer level after the nested
  context ends: each level keeps what it read the name as\<close>

context monoid begin
type_alias sk = nat
context begin
type_synonym sk = "'a set"
end
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "sk" = \<^typ>\<open>'a set\<close>)\<close>
end

text \<open>The other order: an alias of a short name that the block has declared is refused too;
  in the theory it would take the long name of the datatype\<close>

ML \<open>
  val _ = check
    (run_in \<^theory> "context monoid begin datatype tw = W1 | W2 tw type_alias tw = nat end")
    (cat_lines
     ["The alias \"tw\" (line 1) is not allowed in concept, because the concept mechanism takes over the parsing of this short name",
      "Please write \"Nat.nat\" instead"]);
\<close>


section \<open>A type of the theory that is older than the short name\<close>

text \<open>The short name is declared and read in the block all the same, and the recursive
  occurrences of a datatype are itself; at the theory the name is the type of the theory\<close>

typedecl gq
datatype pd = PD

context monoid begin
type_synonym gq = "'a set"
datatype pd = E1 | E2 pd
ML \<open>
  val pd = Type (\<^type_name>\<open>monoid.pd\<close>, []);
  val _ = \<^assert> (Syntax.read_typ \<^context> "gq" = \<^typ>\<open>'a set\<close>);
  val _ = \<^assert> (Syntax.read_typ \<^context> "pd" = pd);
  val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>monoid.E2\<close> = pd --> pd);
\<close>
end

ML \<open>
  val _ = \<^assert> (Syntax.read_typ \<^context> "gq" = Type (\<^type_name>\<open>gq\<close>, []));
  val _ = \<^assert> (Syntax.read_typ \<^context> "pd" = Type (\<^type_name>\<open>pd\<close>, []));
  val _ = \<^assert> (\<^type_name>\<open>pd\<close> <> \<^type_name>\<open>monoid.pd\<close>);
\<close>

text \<open>An alias of that name in a block is refused, also one to the type of the theory, which is
  written by its long name.  In the context of an instance, so is an alias whose name is that of
  a type already; the alias that a package gives to the type it declares is let through\<close>

ML \<open>
  val thy = \<^theory>;
  val gq = "Type_Notation_Instance_Test.gq";
  val _ = check (run_in thy ("context monoid begin type_alias gq = " ^ gq ^ " end"))
    (cat_lines
     ["The alias \"gq\" (line 1) is not allowed in concept, because the concept mechanism takes over the parsing of this short name",
      "Please write \"" ^ gq ^ "\" instead"]);
  val _ = check (run_in thy ("context lm begin type_alias gq = " ^ gq ^ " end"))
    (cat_lines
     ["The alias \"gq\" (line 1) is not allowed in instance contexts, because the concept mechanism takes over the parsing of this short name",
      "Please write \"" ^ gq ^ "\" instead"]);
  (*the position is that of the name*)
  val _ = check (run_in thy "context monoid begin\ntype_alias\ngq = nat end")
    (cat_lines
     ["The alias \"gq\" (line 3) is not allowed in concept, because the concept mechanism takes over the parsing of this short name",
      "Please write \"Nat.nat\" instead"]);
  (*a short name that the block of a concept declared after an alias of that name*)
  val _ = check
    (run_in thy
      "context monoid begin type_alias hz = nat type_synonym hz = \"'a set\" type_alias hz = nat end")
    (cat_lines
     ["The alias \"hz\" (line 1) is not allowed in concept, because the concept mechanism takes over the parsing of this short name",
      "Please write \"Nat.nat\" instead"]);
  (*a type that the context of an instance declared: no structure provides its name there*)
  val _ = check
    (run_in thy ("context lm begin datatype gq = Z1 | Z2 gq type_alias gq = " ^ gq ^ " end"))
    (cat_lines
     ["The alias \"gq\" (line 1) is not allowed in instance contexts, because \"lm.gq\" is already a type",
      "Please use a different name"]);
  (*no short name; a short name that no structure here provides (cq is comm_group's); an alias
    of a constant*)
  val _ = check (run_in thy "context monoid begin type_alias bool = HOL.bool end") "no error";
  val _ = check (run_in thy "context monoid begin type_alias cq = nat end") "no error";
  val _ = check (run_in thy "context monoid begin alias q = True end") "no error";
  (*the theory and a plain context, also where the name is that of a type already*)
  val _ = check (run_in thy "type_alias gq = nat") "no error";
  val _ = check (run_in thy "context begin type_alias gq = nat end") "no error";
\<close>


text \<open>outside the blocks, an alias after which a structure still provides the name has no
  effect: one to the type that the name was read as when the structure took effect.  The
  structure is written by hand, as the reading of marks will give it\<close>

ML \<open>
  val lthy = Named_Target.theory_init \<^theory>;
  val G =
    provider \<^type_name>\<open>monoid\<close> (SOME \<^typ>\<open>nat monoid\<close>)
      (Name_Space.intern (Proof_Context.type_space lthy)) "G";
  fun alias_warnings lthy ps key name =
    warnings_of
      (Concept_Type_Notation.alias_check lthy (Concept_Type_Notation.type_alias_kind lthy (K ps)))
      {kind = Markup.type_nameN, binding = Binding.name key, name = name};
  fun no_effect key name =
    ["The alias \"" ^ key ^ "\" has no effect, because the concept mechanism takes over the parsing of the short name \"" ^ key ^ "\", and the short name is overloaded with multiple types",
     "Please write \"" ^ name ^ "\" instead"];
  val u = \<^type_name>\<open>u\<close>;
  val _ = \<^assert> (u = "Type_Notation_Test.u");
  val _ = check (cat_lines (alias_warnings lthy [G] "u" u)) (cat_lines (no_effect "u" u));
  val _ = \<^assert> (null (alias_warnings lthy [G] "u" \<^type_name>\<open>nat\<close>));
  val _ = \<^assert> (null (alias_warnings lthy [] "u" u));
  (*also an alias to its own full name: the type of this theory*)
  val gq = \<^type_name>\<open>gq\<close>;
  val _ = \<^assert> (gq = "Type_Notation_Instance_Test.gq");
  val _ = check (cat_lines (alias_warnings lthy [G] "gq" gq)) (cat_lines (no_effect "gq" gq));
  (*also after the name was pointed elsewhere and back*)
  val lthy' = Local_Theory.type_alias (Binding.name "u") \<^type_name>\<open>nat\<close> lthy;
  val _ = check (cat_lines (alias_warnings lthy' [G] "u" u)) (cat_lines (no_effect "u" u));
\<close>

section \<open>An instance in a concept\<close>

text \<open>The instance term and the structure of the concept both provide short names.  Where they
  read a name as the same type it is read; group has declared tr again, so tr has two readings\<close>

concept_instance (in group) gm: monoid = "group.monoid \<S>" (transparent)
  done

context group.gm begin
ML \<open>
  val ctxt = \<^context>;
  val _ = \<^assert> (Syntax.read_typ ctxt "q" = \<^typ>\<open>'a list\<close>);
  val _ = check (read_error ctxt "tr")
    (cat_lines
     ["Ambiguous type name \"tr\"",
      "Candidates:",
      "  monoid.tr    (from \"Type_Notation_Test.monoid gm\")",
      "  group.tr     (from \"Type_Notation_Test.group \<S>\")",
      "Please write one of the above candidate types",
      "Failed to parse type"]);
\<close>
end

text \<open>an alias there of a name that both structures provide is refused\<close>

ML \<open>
  val _ = check (run_in \<^theory> "context group.gm begin type_alias q = nat end")
    (cat_lines
     ["The alias \"q\" (line 1) is not allowed in instance contexts, because the concept mechanism takes over the parsing of this short name",
      "Please write \"Nat.nat\" instead"]);
\<close>

text \<open>a datatype named tr there is refused: its generated case_tr is a name of monoid, which
  the instance context may not bind to another term\<close>

ML \<open>
  val _ = check (run_in \<^theory> "context group.gm begin datatype tr = G3 end")
    (cat_lines
     ["The name \"case_tr\" is already bound to \"monoid.case_tr\" in concept \"monoid\"",
      "The instance context \"group.gm\" cannot bind it to another term",
      "Please use a different name"]);
\<close>

text \<open>a type declared there with that name: neither structure provides the name from there
  to the end of the block; its recursive occurrence is the new type (not tr, refused above)\<close>

context group.gm begin
datatype q = G1 | G2 q
ML \<open>
  val q = Type (\<^type_name>\<open>group.gm.q\<close>, []);
  val _ = \<^assert> (Syntax.read_typ \<^context> "q" = q);
  val _ = \<^assert> (Sign.the_const_type \<^theory> \<^const_name>\<open>group.gm.G2\<close> = q --> q);
\<close>
end

context group.gm begin
ML \<open>val _ = \<^assert> (Syntax.read_typ \<^context> "q" = \<^typ>\<open>'a list\<close>)\<close>
end

text \<open>comm_group has no type of its own and has the tr of group: the candidate of the structure
  of the concept is shown with comm_group, the concept of that structure\<close>

concept_instance (in comm_group) cgm: monoid = "group.monoid \<S>" (transparent)
  done

context comm_group.cgm begin
ML \<open>
  val ctxt = \<^context>;
  val _ = \<^assert> (Syntax.read_typ ctxt "q" = \<^typ>\<open>'a list\<close>);
  val _ = check (read_error ctxt "tr")
    (cat_lines
     ["Ambiguous type name \"tr\"",
      "Candidates:",
      "  monoid.tr    (from \"Type_Notation_Test.monoid cgm\")",
      "  group.tr     (from \"comm_group \<S>\")",
      "Please write one of the above candidate types",
      "Failed to parse type"]);
\<close>
end


section \<open>Types that blocks declare the stock way, printed by their short names (10.7)\<close>

text \<open>A type prints by its short name where the structures here read that name back as the type
  with the same arguments, by the stock name otherwise; either reads back (prints).\<close>

ML \<open>
  val tr = Type (\<^type_name>\<open>monoid.tr\<close>, []);
  val group_tr = Type (\<^type_name>\<open>group.tr\<close>, []);
  val block_u = Type (\<^type_name>\<open>monoid.u\<close>, []);
  val theory_u = Type (\<^type_name>\<open>Type_Notation_Test.u\<close>, []);
\<close>

context monoid begin
ML \<open>
  val ctxt = \<^context>;
  val _ = prints ctxt tr "tr";
  val _ = prints ctxt (Type (\<^type_name>\<open>monoid.tl\<close>, [\<^typ>\<open>bool\<close>])) "bool tl";
  val _ = prints ctxt (Type (\<^type_name>\<open>monoid.t2\<close>, [])) "t2";
  val _ = prints ctxt (Type (\<^type_name>\<open>monoid.w\<close>, [])) "w";
  val _ = prints ctxt block_u "u";
  (*the type of the theory: by the next name that reads back, as before*)
  val _ = prints ctxt theory_u "Type_Notation_Test.u";
  (*inside other types*)
  val _ = prints ctxt (Type (\<^type_name>\<open>list\<close>, [tr])) "tr list";
  val _ = prints ctxt (tr --> tr) "tr \<Rightarrow> tr";
  (*bool, not nat: the alias sk = nat above prints nat as monoid.sk, as Isabelle prints an alias*)
  val _ = prints ctxt
    (Type (\<^type_name>\<open>list\<close>, [tr]) --> Type (\<^type_name>\<open>monoid.tl\<close>, [\<^typ>\<open>bool\<close>]) -->
      Type (\<^type_name>\<open>monoid.t2\<close>, []))
    "tr list \<Rightarrow> bool tl \<Rightarrow> t2";
  (*the meaning of an abbreviation prints expanded; a type with hidden parameters, long*)
  val _ = prints ctxt \<^typ>\<open>'a list\<close> "'a list";
  val _ = prints ctxt (Type (\<^type_name>\<open>monoid.ht\<close>, [\<^typ>\<open>'a\<close>])) "'a monoid.ht";
  (*in terms: a type constraint, TYPE*)
  val _ = check (Protocol_Message.clean_output
    (Syntax.string_of_term (Config.put show_types true ctxt) (Free ("x", tr)))) "x::tr";
  val _ = check (Protocol_Message.clean_output (Syntax.string_of_term ctxt (Logic.mk_type tr)))
    "TYPE(tr)";
  (*names_long: the full name; show_concepts: a name that Isabelle reads (8.6)*)
  val _ = prints (Config.put Name_Space.names_long true ctxt) tr \<^type_name>\<open>monoid.tr\<close>;
  val _ = prints (Config.put Concept_View_Step.show_concepts true ctxt) tr "monoid.tr";
  (*where only the name of a type constructor is read: the long name*)
  val _ = check (Proof_Context.extern_type ctxt \<^type_name>\<open>monoid.tr\<close>) "monoid.tr";
  val _ = \<^assert> (String.isSubstring "monoid"
    (XML.content_of
      (Document_Output.output_document ctxt {markdown = false} (Input.string "@{type monoid.tr}"))));
  (*the printed short name has the markup of the type: the entity markups of a printed text,
    each with its full name and the text that it covers*)
  fun entities prt =
    let
      fun tree (XML.Elem ((name, props), body)) =
            (name = Markup.entityN ? cons (Properties.get props Markup.nameN, XML.content_of body))
            #> fold tree body
        | tree (XML.Text _) = I;
    in fold tree (YXML.parse_body (Pretty.string_of_ops (Pretty.markup_output_ops NONE) prt)) [] end;
  val _ = \<^assert>
    (member (op =) (entities (Syntax.pretty_typ ctxt tr)) (SOME \<^type_name>\<open>monoid.tr\<close>, "tr"));
\<close>
end

lemma (in monoid) "(x :: tr) = x"
  ML_val \<open>prints \<^context> tr "tr"\<close>
  by simp

text \<open>the context of an instance; blocks that obtain the name; a block that declares it again,
  and its descendant; two structures that read it as different types\<close>

context lm begin
ML \<open>
  val _ = prints \<^context> tr "tr";
  val _ = prints \<^context> block_u "u";
  val _ = prints \<^context> theory_u "Type_Notation_Test.u";
\<close>
end

context natm begin
ML \<open>val _ = prints \<^context> tr "tr"\<close>
end

context pm begin
ML \<open>val _ = prints \<^context> tr "tr"\<close>
end

context group begin
ML \<open>
  val _ = prints \<^context> group_tr "tr";
  val _ = prints \<^context> tr "monoid.tr";
\<close>
end

context comm_group begin
ML \<open>
  val _ = prints \<^context> group_tr "tr";
  val _ = prints \<^context> tr "monoid.tr";
\<close>
end

context group.gm begin
ML \<open>
  val _ = prints \<^context> tr "monoid.tr";
  val _ = prints \<^context> group_tr "group.tr";
\<close>
end

text \<open>outside the blocks: without a mark the stock names; marks in effect provide the short
  names, also two that read one by the same type, but not two that read it differently\<close>

ML \<open>
  val _ = prints \<^context> tr "monoid.tr";
  val _ = prints \<^context> block_u "monoid.u";
\<close>

context fixes G :: "nat monoid" (structure)
begin
ML \<open>
  val _ = prints \<^context> tr "tr";
  val _ = prints \<^context> block_u "u";
  val _ = prints \<^context> theory_u "Type_Notation_Test.u";
\<close>
end

context fixes G :: "nat monoid" (structure) and H :: "int monoid" (structure)
begin
ML \<open>val _ = prints \<^context> tr "tr"\<close>
end

context fixes G :: "nat monoid" (structure) and K :: "nat group" (structure)
begin
ML \<open>
  val _ = prints \<^context> tr "monoid.tr";
  val _ = prints \<^context> group_tr "group.tr";
\<close>
end

text \<open>a short name that is a keyword of the grammar in force: the type prints long, since the
  name would not be read back (HOL's ASCII notation of comp)\<close>

context monoid begin
typedecl o
ML \<open>
  val _ = \<^assert> (Syntax.is_keyword (Proof_Context.syntax_of \<^context>) "o");
  val _ = prints \<^context> (Type (\<^type_name>\<open>monoid.o\<close>, [])) "monoid.o";
\<close>
end

text \<open>a short name whose entry names an abbreviation of the theory that expands to the type: it
  prints by the short name, since meanings are compared, not names\<close>

concept 'a trh = trv :: 'a
begin
type_synonym tr = "monoid.tr"
ML \<open>val _ = prints \<^context> tr "tr"\<close>
end

end
