theory Indexed_Test
  imports Indexed_Lib Concept.Concept
begin

text \<open>A concept template takes the key of an indexed production: the production and its
  rules leave the grammar, and the constant is recorded (CONCEPT_D_INDEXED_SYNTAX_PLAN.md 3.3;
  notation plan 6.12 (4)).  Every failed check fails the build.\<close>

ML \<open>fun check name b = if b then () else error ("Indexed_Test: failed: " ^ name);\<close>

concept 'a mag = op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv: "True"

ML \<open>
(*before: Isabelle's indexed notation reads*)
val _ = check "the indexed notation before"
  (can (Syntax.read_term \<^context>) "x \<odot>\<^bsub>M\<^esub> y");
\<close>

setup \<open>fn thy =>
  let
    val term = #term (the (find_first (fn e: Concept_Notation.own => #key e = "op")
      (Concept_Notation.own_entries thy \<^const_name>\<open>mag\<close>)));
  in
    Concept_Notation.declare_notation {concept = \<^const_name>\<open>mag\<close>, name = "op", term = term,
      mixfix = Infixl (Input.string "\<odot>", 70, Position.no_range)} thy
  end\<close>

ML \<open>
val thy = \<^theory>;
val reg = the (Concept_Notation.registration thy "_infix_odot");
val _ = check "the indexed constant is recorded" (#indexed reg = [\<^const_name>\<open>mmul\<close>]);
val _ = check "no original constant" (null (#originals reg));
val indexed_target = Lexicon.mark_indexed (Lexicon.mark_const \<^const_name>\<open>mmul\<close>);
val _ = check "the indexed productions are gone"
  (null (#1 (Syntax.remove_xprods (fn Syntax_Ext.XProd (_, _, c, _) => c = indexed_target)
    (Sign.syntax_of thy))));
val _ = check "its rules are gone"
  (null (Syntax.parse_rules (Sign.syntax_of thy) indexed_target));
\<close>

context mag
begin
ML \<open>
val _ = check "the symbol is the concept's in its block"
  (Syntax.read_term \<^context> "x \<odot> y" aconv Syntax.read_term \<^context> "mag.op \<S> x y");
\<close>
end


section \<open>The displaced constant as a candidate (2.11)\<close>

text \<open>On Isabelle's default structure, after every implicit structure and before what the type
  has of its own; on a written structure of its type, by type, without (structure).  It prints
  as the symbol, with the structure where the default one is not it.\<close>

ML \<open>
fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));
fun print ctxt t = Protocol_Message.clean_output (Print_Mode.setmp [] (Syntax.string_of_term ctxt) t);
\<close>

context mloc
begin
ML \<open>
val ctxt = \<^context>;
val mmul_M = Syntax.read_term ctxt "mmul M (x::'a) y";
val _ = check "the default structure of the library's locale"
  (Syntax.read_term ctxt "x \<odot> y" aconv mmul_M);
val _ = check "it prints as the symbol" (print ctxt mmul_M = "x \<odot> y");
val _ = check "a mark on the same element type comes first"
  (Syntax.read_prop ctxt "mag (N::'a mag) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<odot> y = z" aconv
    Syntax.read_prop ctxt "mag (N::'a mag) \<Longrightarrow> mag.op N x y = z");
val _ = check "a mark on another element type: the default structure where the type says so"
  (Syntax.read_prop ctxt "mag (N::'b mag) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (x::'a) \<odot> y = z" aconv
    Syntax.read_prop ctxt "mag (N::'b mag) \<Longrightarrow> mmul M x y = z");
val ctxt_H = ctxt |> Proof_Context.add_fixes [(\<^binding>\<open>H\<close>, SOME \<^typ>\<open>'a mstruct\<close>, NoSyn)] |> #2;
val _ = check "another structure of the library's type prints with its structure"
  (print ctxt_H (Syntax.read_term ctxt_H "mmul H (x::'a) y") = "x \<odot>\<^bsub>H\<^esub> y");
val _ = check "both fit: ambiguous, the line of the default structure"
  (case message (fn () => Syntax.read_prop ctxt "mag (N::'b mag) \<lbrakk>structure\<rbrakk> \<Longrightarrow> x \<odot> y = z") of
    SOME msg =>
      String.isPrefix "Ambiguous notation" msg andalso
      String.isSubstring "(from the structure \"M\")" msg
  | NONE => false);
\<close>
end

ML \<open>
val ctxt = \<^context> |> Proof_Context.add_fixes [(\<^binding>\<open>H\<close>, SOME \<^typ>\<open>'a mstruct\<close>, NoSyn)] |> #2;
val mmul_H = Syntax.read_term ctxt "mmul H (x::'a) y";
val _ = check "a written structure of the library's type, by type"
  (Syntax.read_term ctxt "x \<odot>\<^bsub>H\<^esub> y" aconv mmul_H);
val _ = check "it prints with its structure" (print ctxt mmul_H = "x \<odot>\<^bsub>H\<^esub> y");
val _ = check "a written structure whose type is not known yet: the library's constant by type"
  (Syntax.read_term ctxt "x \<odot>\<^bsub>K\<^esub> y = mmul K x y" aconv
    Syntax.read_term ctxt "mmul K x y = mmul K x y");
val _ = check "without a structure nothing provides it"
  (is_some (message (fn () => Syntax.read_term ctxt "(x::'a) \<odot> y")));
\<close>

text \<open>A theorem's structure of the library's type prints with its structure: the schematic
  more type of \<open>?H\<close> is not in the type of the operation.\<close>

lemma mmul_scheme: "P (mmul H x y) \<Longrightarrow> P (mmul H x y)"
  by assumption

ML \<open>
val mmul_scheme_printed = print \<^context> (Thm.prop_of @{thm mmul_scheme});
val _ = check ("a schematic type variable in the structure's type only, got " ^ mmul_scheme_printed)
  (String.isSubstring "?x \<odot>\<^bsub>?H\<^esub> ?y" mmul_scheme_printed);
\<close>

context mag
begin
ML \<open>
val ctxt = \<^context> |> Proof_Context.add_fixes [(\<^binding>\<open>H\<close>, SOME \<^typ>\<open>'a mstruct\<close>, NoSyn)] |> #2;
val _ = check "in a block, a written structure of the library's type"
  (Syntax.read_term ctxt "x \<odot>\<^bsub>H\<^esub> y" aconv Syntax.read_term ctxt "mmul H (x::'a) y");
\<close>
end

text \<open>A key that a constant of its own and a displaced indexed constant both had: the default
  structure comes before what the type has of its own.\<close>

concept 'a mag2 = op2 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + op3 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + assumes triv2: "True"

ML \<open>
fun template name mixfix thy =
  let
    val term = #term (the (find_first (fn e: Concept_Notation.own => #key e = name)
      (Concept_Notation.own_entries thy \<^const_name>\<open>mag2\<close>)));
  in
    Concept_Notation.declare_notation
      {concept = \<^const_name>\<open>mag2\<close>, name = name, term = term, mixfix = mixfix} thy
  end;
\<close>

setup \<open>template "op2" (Infixl (Input.string "\<oplus>", 65, Position.no_range))\<close>

ML \<open>
val reg = the (Concept_Notation.registration \<^theory> "_infix_oplus");
val _ = check "the constant of its own and the indexed one"
  (#originals reg = [\<^const_name>\<open>pl\<close>] andalso #indexed reg = [\<^const_name>\<open>padd\<close>]);
\<close>

context ploc
begin
ML \<open>
val _ = check "the default structure before the constant of its own"
  (Syntax.read_term \<^context> "(x::'a) \<oplus> y" aconv Syntax.read_term \<^context> "padd P (x::'a) y");
\<close>
end

ML \<open>
val _ = check "without a default structure, the constant of its own"
  (Syntax.read_term \<^context> "(x::'a) \<oplus> y" aconv Syntax.read_term \<^context> "pl (x::'a) y");
\<close>

text \<open>A displaced indexed abbreviation.\<close>

setup \<open>template "op3" (Infixl (Input.string "\<oslash>", 70, Position.no_range))\<close>

context mloc
begin
ML \<open>
val ctxt = \<^context>;
val twice_M = Syntax.read_term ctxt "mtwice M (x::'a) y";
val _ = check "an indexed abbreviation on the default structure"
  (Syntax.read_term ctxt "x \<oslash> y" aconv twice_M);
val _ = check "it prints as the symbol" (print ctxt twice_M = "x \<oslash> y");
\<close>
end

ML \<open>
val ctxt = \<^context> |> Proof_Context.add_fixes [(\<^binding>\<open>H\<close>, SOME \<^typ>\<open>'a mstruct\<close>, NoSyn)] |> #2;
val _ = check "an indexed abbreviation on a written structure, by type"
  (Syntax.read_term ctxt "x \<oslash>\<^bsub>H\<^esub> y" aconv Syntax.read_term ctxt "mtwice H (x::'a) y");
\<close>


section \<open>Obsolete usage: Isabelle's indexed syntax and structures written anew (2.11, 12.4)\<close>

text \<open>A new annotation with \<open>\<index>\<close>, an argument of type \<open>index\<close> in a syntax declaration,
  \<open>(structure)\<close> on a variable of no concept type: the warning outside a block in flex mode,
  the error in a block and in strict mode; \<open>(structure)\<close> without a type is an error
  everywhere.  Only an annotation with the position of its text is reported.\<close>

ML_file "../thread_messages.ML"

ML \<open>
val obsolete = filter (String.isPrefix "Obsolete usage");
(*the commands of a text run on a theory, its positions from line 1: the first line of the
  error, if any, and the obsolete usage warnings given meanwhile*)
fun run_obsolete thy text =
  let
    val (result, warnings) =
      Thread_Messages.warnings (fn () =>
        Exn.result (fn () =>
          fold Toplevel.command_exception
            (Outer_Syntax.parse_text thy (K {skip_theory = false, theory = thy}) Position.start text)
            (Toplevel.make_state (SOME (Context.Theory thy)))) ());
  in
    (case result of
      Exn.Res _ => NONE
    | Exn.Exn exn => SOME (hd (split_lines (Protocol_Message.clean_output (Runtime.exn_message exn)))),
     obsolete warnings)
  end;
(*a text that runs without an error and gives these warnings*)
fun warns thy name text expected =
  (case run_obsolete thy text of
    (NONE, ws) => check (name ^ ", got: " ^ commas_quote ws) (ws = expected)
  | (SOME msg, _) => check (name ^ ", got the error: " ^ msg) false);
(*a text that fails with this first line, and gives no obsolete usage warning before it*)
fun refused thy name text expected =
  (case run_obsolete thy text of
    (SOME msg, ws) =>
      check (name ^ ", got: " ^ msg ^ (if null ws then "" else ", after: " ^ commas_quote ws))
        (msg = expected andalso null ws)
  | (NONE, _) => check (name ^ ", got no error") false);
\<close>

ML \<open>
val thy = \<^theory>;

(*(structure) on a variable of no concept type; the type as Isabelle prints it, here by the
  record's print translation*)
val _ = warns thy "(structure) on a type of the library, outside a block"
  "lemma fixes M :: \"('a, 'b) mstruct_scheme\" (structure) shows True by simp"
  ["Obsolete usage: the variable \"M\" marked with \"(structure)\" (line 1) should have a concept type, but its type is \"('a, 'b) mstruct_scheme\""];
val _ = refused thy "(structure) on a type of the library, in a block"
  "context mag begin lemma fixes M :: \"('a, 'b) mstruct_scheme\" (structure) shows True by simp end"
  "The variable \"M\" marked with \"(structure)\" (line 1) must have a concept type, but its type is \"('a, 'b) mstruct_scheme\"";
val _ = refused thy "(structure) on a type of the library, in strict mode"
  "declare [[concept_strict_mode]] lemma fixes M :: \"('a, 'b) mstruct_scheme\" (structure) shows True by simp"
  "The variable \"M\" marked with \"(structure)\" (line 1) must have a concept type, but its type is \"('a, 'b) mstruct_scheme\"";
(*a short name that a concept type has too: the long name (14 item 47)*)
val _ = warns thy "(structure) on a type whose short name a concept type has too"
  "concept 'a mstruct = mv :: 'a lemma fixes M :: \"'a Indexed_Lib.mstruct\" (structure) shows True by simp"
  ["Obsolete usage: the variable \"M\" marked with \"(structure)\" (line 1) should have a concept type, but its type is \"'a Indexed_Lib.mstruct\""];
(*without a type: the error everywhere*)
val _ = refused thy "(structure) without a type"
  "locale lr = mloc M for M (structure)"
  "The variable \"M\" marked with \"(structure)\" (line 1) must be annotated with its type";
val _ =
  let
    val ctxt = Config.put Concept_Package.strict_mode true \<^context>;
    val (_, ws) =
      Thread_Messages.warnings (fn () =>
        Proof_Context.add_fixes_cmd [(\<^binding>\<open>M\<close>, SOME "nat", Structure Position.no_range)] ctxt);
  in check "(structure) without a position: no report, also in strict mode" (null (obsolete ws)) end;

(*\<index> in a new annotation*)
val _ = warns thy "\<index> in a new annotation, outside a block"
  "notation mmul (\<open>DX\<index> _ _\<close> [1000, 1000] 999)"
  ["Obsolete usage: the mixfix annotation of \"mmul\" (line 1) should not contain \"\<index>\""];
val _ = refused thy "\<index> in a new annotation, in a block"
  "context mag begin definition df :: \"'a \<Rightarrow> 'a\" (\<open>DX\<index>\<close>) where \"df x = x\" end"
  "The mixfix annotation of \"df\" (line 1) must not contain \"\<index>\"";
val _ = refused thy "\<index> in a new annotation, in strict mode"
  "declare [[concept_strict_mode]] notation mmul (\<open>DX\<index> _ _\<close> [1000, 1000] 999)"
  "The mixfix annotation of \"mmul\" (line 1) must not contain \"\<index>\"";
(*a template: the notation of a block, a component in a header*)
val _ = refused thy "\<index> in the notation of a block"
  "context mag begin notation op (\<open>DX\<index>\<close>) end"
  "The mixfix annotation of \"op\" (line 1) must not contain \"\<index>\"";
val _ = refused thy "\<index> in the annotation of a component in a header"
  "concept 'a hx = hf :: \"'a \<Rightarrow> 'a\" (\<open>DX\<index>\<close>)"
  "The mixfix annotation of \"hf\" (line 1) must not contain \"\<index>\"";
(*\<index> decided on the annotation alone, before Pure's checks on the declared type, which has
  no argument for the structure*)
val _ = refused thy "\<index> on a component that is no function"
  "concept 'a he = e :: 'a (\<open>E\<index>\<close>)"
  "The mixfix annotation of \"e\" (line 1) must not contain \"\<index>\"";
val _ = refused thy "\<index> in an infix of a component, in a header"
  "concept 'a hm = mult :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \<open>\<otimes>\<index>\<close> 70)"
  "The mixfix annotation of \"mult\" (line 1) must not contain \"\<index>\"";
val _ = refused thy "\<index> in an infix of a definition, in a block"
  "context mag begin definition dm :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \<open>\<otimes>\<index>\<close> 70) where \"dm x y = x\" end"
  "The mixfix annotation of \"dm\" (line 1) must not contain \"\<index>\"";
val _ = refused thy "\<index> in an infix of the notation of a block"
  "context mag begin notation op (infixl \<open>\<otimes>\<index>\<close> 70) end"
  "The mixfix annotation of \"op\" (line 1) must not contain \"\<index>\"";
(*on a variable of the for of an assumes clause: the header is read as a block, one error and
  no warning before it*)
val _ = refused thy "\<index> on a variable of a for in a header"
  "concept 'a hg = gv :: 'a + assumes a: \"True\" for g :: \"'a \<Rightarrow> 'a\" (\<open>DG\<index>\<close>)"
  "The mixfix annotation of \"g\" (line 1) must not contain \"\<index>\"";

(*an argument of type index in a syntax declaration*)
val index_syntax = "syntax \"_dx\" :: \"index \<Rightarrow> logic \<Rightarrow> logic\" (\<open>DX__\<close> [1000, 1000] 999)";
val _ = warns thy "an argument of type index, outside a block" index_syntax
  ["Obsolete usage: the syntax declaration of \"_dx\" (line 1) should not have an argument of type \"index\""];
val _ = refused thy "an argument of type index, in a block"
  ("context mag begin " ^ index_syntax ^ " end")
  "The syntax declaration of \"_dx\" (line 1) must not have an argument of type \"index\"";
val _ = refused thy "an argument of type index, in strict mode"
  ("declare [[concept_strict_mode]] " ^ index_syntax)
  "The syntax declaration of \"_dx\" (line 1) must not have an argument of type \"index\"";

(*never reported: the library's notation imported, its locale opened, printing, an annotation
  made in ML without a position*)
val _ =
  let
    val parents = map (Context.get_theory {long = false} thy) ["Indexed_Lib", "Concept"];
    val (_, ws) =
      Thread_Messages.warnings (fn () => Theory.begin_theory ("Indexed_Again", Position.none) parents);
  in check "a theory that imports the library's indexed notation: no report" (null (obsolete ws)) end;
val _ = warns thy "the library's notation in its locale, opened"
  "context mloc begin lemma \"x \<odot> y = mmul M x y\" by (rule refl) end" [];
val _ = warns thy "the library's locale, opened by (in ...)"
  "lemma (in mloc) \"x \<odot>\<^bsub>M\<^esub> y = mmul M x y\" by (rule refl)" [];
val _ =
  let
    val ctxt = \<^context> |> Proof_Context.add_fixes [(\<^binding>\<open>H\<close>, SOME \<^typ>\<open>'a mstruct\<close>, NoSyn)] |> #2;
    val (_, ws) = Thread_Messages.warnings (fn () => print ctxt (Syntax.read_term ctxt "mmul H (x::'a) y"));
  in check "printing: no report" (null (obsolete ws)) end;
val _ =
  let
    val ctxt = Config.put Concept_Package.strict_mode true (Proof_Context.init_global thy);
    val (_, ws) =
      Thread_Messages.warnings (fn () =>
        Sign.declare_const ctxt
          ((\<^binding>\<open>mlx\<close>, \<^typ>\<open>('a, 'b) mstruct_scheme \<Rightarrow> 'a \<Rightarrow> 'a\<close>),
            Mixfix (Input.string "DX\<index> _", [1000], 999, Position.no_range)) thy);
  in check "an annotation made in ML without a position: no report, also in strict mode" (null (obsolete ws)) end;
\<close>

text \<open>M4 of concept_D_open_items_2026-12-15/fable/unsigned_G1.md (design D 13): the number of
  obsolete usage warnings of one new \<open>\<index>\<close> annotation (for \<open>syntax\<close> also of an argument of
  type \<open>index\<close>), per command, written to indexed_test.out: one each, as Isabelle hands an
  annotation on without its position after reading it once; two for \<open>class\<close>, which reads its
  parameters as text once and then declares their constants with the annotations as written
  (Class_Declaration.add_consts).  Every count is checked in one comparison, with every command
  run without an error.\<close>

ML \<open>
val annotation = "(\<open>DX\<index> _\<close> [1000] 999)";
val scheme_fun = "\"('a, 'b) mstruct_scheme \<Rightarrow> 'a \<Rightarrow> 'a\"";
val m4 =
 [("definition", 1, "definition dx :: " ^ scheme_fun ^ " " ^ annotation ^ " where \"dx M x = x\""),
  ("fun", 1, "fun fx :: " ^ scheme_fun ^ " " ^ annotation ^ " where \"fx M x = x\""),
  ("inductive", 1,
    "inductive ix :: \"('a, 'b) mstruct_scheme \<Rightarrow> 'a \<Rightarrow> bool\" " ^ annotation ^ " where \"ix M x\""),
  ("axiomatization", 1, "axiomatization ax :: " ^ scheme_fun ^ " " ^ annotation),
  ("consts", 1, "consts cx :: " ^ scheme_fun ^ " " ^ annotation),
  ("record", 1, "record 'a rx = rmul :: \"'a \<Rightarrow> 'a\" " ^ annotation),
  ("datatype", 1, "datatype 'a dx = DC 'a (\<open>DX\<index>\<close>)"),
  ("class", 2, "class cx = fixes cf :: \"'a \<Rightarrow> 'a\" (\<open>DX\<index>\<close>)"),
  ("locale", 1, "locale lx = fixes lf :: " ^ scheme_fun ^ " " ^ annotation),
  ("lemma fixes", 1, "lemma fixes lf :: " ^ scheme_fun ^ " " ^ annotation ^ " shows True by simp"),
  ("notation", 1, "notation mmul (\<open>DX\<index> _ _\<close> [1000, 1000] 999)"),
  ("syntax", 1, "syntax \"_dy\" :: \"logic \<Rightarrow> logic \<Rightarrow> logic\" " ^ annotation),
  ("syntax, index argument", 1, index_syntax)];
val counts = map (fn (label, _, text) => (label, run_obsolete thy text)) m4;
fun count_text (NONE, ws) = string_of_int (length ws)
  | count_text (SOME msg, _) = "(error: " ^ msg ^ ")";
val _ =
  File.write (\<^master_dir> + \<^path>\<open>indexed_test.out\<close>)
    (cat_lines
      ("== M4: obsolete usage warnings per command" ::
       commas (map (fn (label, result) => label ^ " " ^ count_text result) counts) ::
       maps (fn (label, (_, ws)) => ("-- " ^ label) :: ws) counts) ^ "\n");
val _ =
  check ("the counts, got: " ^ commas (map (fn (label, result) => label ^ " " ^ count_text result) counts))
    (map (fn (label, (failed, ws)) => (label, (failed, length ws))) counts =
      map (fn (label, n, _) => (label, (NONE, n))) m4);
fun warnings_of label = (case AList.lookup (op =) counts label of SOME (NONE, ws) => SOME ws | _ => NONE);
val _ = check "definition at theory level: one warning"
  (warnings_of "definition" =
    SOME ["Obsolete usage: the mixfix annotation of \"dx\" (line 1) should not contain \"\<index>\""]);
val _ = check "axiomatization: one warning"
  (warnings_of "axiomatization" =
    SOME ["Obsolete usage: the mixfix annotation of \"ax\" (line 1) should not contain \"\<index>\""]);
\<close>

end
