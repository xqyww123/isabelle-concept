theory Instance_Test
  imports Concept.Concept
begin

text \<open>The name of an instance in the body of a concept is a name of the concept (notation plan
  6.1 "实例名是 key", 6.2 table).  Every failed check fails the build.\<close>

ML \<open>fun check name b = if b then () else error ("Instance_Test: failed: " ^ name);\<close>

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
    and assoc: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> z \<in> carrier \<Longrightarrow> mult (mult x y) z = mult x (mult y z)"
    and unit [simp]: "one \<in> carrier" "x \<in> carrier \<Longrightarrow> mult one x = x" "x \<in> carrier \<Longrightarrow> mult x one = x"
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
  + assumes inv_closed: "x \<in> carrier \<Longrightarrow> inv x \<in> carrier"
    and l_inv: "x \<in> carrier \<Longrightarrow> mult (inv x) x = one"

concept_instance (in group) sub: group
  where carrier = "H" (transparent)
    mult = "monoid.mult (group.monoid \<S>)" (transparent)
    one = "monoid.one (group.monoid \<S>)" (transparent)
    inv = "group.inv \<S>" (transparent)
  if closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult (group.monoid \<S>) x y \<in> H"
    and one_in: "monoid.one (group.monoid \<S>) \<in> H"
    and inv_in: "\<And>x. x \<in> H \<Longrightarrow> group.inv \<S> x \<in> H"
    and subset: "H \<subseteq> monoid.carrier (group.monoid \<S>)"
  for H :: "'a set"
  by (simp_all add: closed one_in inv_in subsetD[OF subset]
    monoid.assoc[OF group.monoid[OF group_axiom]] group.monoid[OF group_axiom]
    group.l_inv[OF group_axiom])

ML \<open>
val thy = \<^theory>;
val _ = check "sub is a name" (Concept_Notation.is_name_key thy "sub");
\<close>

context group
begin
ML \<open>
val ctxt = \<^context>;
val _ = check "sub H in the block"
  (Syntax.read_term ctxt "sub H" aconv Syntax.read_term ctxt "group.sub \<S> H");
val _ = check "the carrier of a subgroup, by its long name"
  (can (Syntax.read_term ctxt) "monoid.carrier (group.monoid (sub H))");
(*6.11: a structure term as a proposition reads as its concept*)
val _ = check "sub H as a proposition"
  (Syntax.read_prop ctxt "sub H" aconv Syntax.read_prop ctxt "Instance_Test.group (group.sub \<S> H)");
val _ = check "the long form as a proposition"
  (Syntax.read_prop ctxt "Instance_Test.group (sub H)" aconv
    Syntax.read_prop ctxt "Instance_Test.group (group.sub \<S> H)");
(*B7 for a name: the block's inv and Isabelle's own reading of "inv"*)
val untyped = (case Exn.result (fn () => Syntax.read_term ctxt "inv x = y") () of
    Exn.Res _ => "(none)"
  | Exn.Exn exn => Protocol_Message.clean_output (Runtime.exn_message exn));
val _ = check "B7 for a name"
  (untyped = cat_lines
    ["Ambiguous name \"inv\"",
     "Candidates:",
     "  group.inv \<S>         : 'a \<Rightarrow> 'a                    (from \"Instance_Test.group \<S>\")",
     "  Hilbert_Choice.inv  : (?'a \<Rightarrow> ?'b) \<Rightarrow> ?'b \<Rightarrow> ?'a    (without a structure)",
     "Please annotate \"inv\" with its type"]);
(*an alias of a name the concept mechanism takes over is refused in the block (6.1 consequence 3; the
  texts in 10.1)*)
fun alias name target = {kind = Markup.constantN, binding = Binding.name name, name = target};
fun refused place name reason hint =
  SOME (cat_lines
    ["The alias " ^ quote name ^ " is not allowed in " ^ place ^ ", because " ^ reason, hint]);
val taken_over = "the concept mechanism takes over the parsing of this short name";
val _ = check "an alias of a component of the concept"
  (Concept_Notation.alias_error_text ctxt (alias "inv" "Hilbert_Choice.inv") =
    refused "concept" "inv" taken_over "Please write \"Hilbert_Choice.inv\" instead");
val _ = check "an alias of an inherited component"
  (Concept_Notation.alias_error_text ctxt (alias "mult" \<^const_name>\<open>times\<close>) =
    refused "concept" "mult" taken_over "Please write \"Groups.times_class.times\" instead");
val _ = check "a name no source provides: no error"
  (Concept_Notation.alias_error_text ctxt (alias "my_inv" "Hilbert_Choice.inv") = NONE);
val _ = check "no warning in a block"
  (Concept_Notation.alias_warning_text ctxt (alias "inv" "Hilbert_Choice.inv") = NONE);
val _ = check "the declaration of the alias is refused"
  (is_none (try (Local_Theory.const_alias (Binding.name "inv") "Hilbert_Choice.inv") ctxt));
\<close>
end

text \<open>The context of an instance: its sources are the instance term with its concept, then the
  structure of the host with the concept of \<open>(in C)\<close> (notation plan 6.3.7 item 5).\<close>

context group.sub
begin
ML \<open>
val ctxt = \<^context>;
fun reads text long = Syntax.read_term ctxt text aconv Syntax.read_term ctxt long;
val plain = XML.content_of o YXML.parse_body;
val _ = check "the sources of an instance context"
  (map (fn {structure_term, concepts, ...} => (Concept_Notation.written_structure structure_term, concepts)) (Concept_Notation.sources ctxt) =
    [(Syntax.read_term ctxt "group.sub \<S> H", ["Instance_Test.group"]),
     (Syntax.read_term ctxt "\<S>", ["Instance_Test.group"])]);
val _ = check "carrier is that of the instance"
  (reads "carrier" "monoid.carrier (group.monoid (group.sub \<S> H))");
val _ = check "mult x y is that of the instance"
  (reads "mult x y" "monoid.mult (group.monoid (group.sub \<S> H)) x y");
val _ = check "inv x is that of the instance, not of the host"
  (reads "inv (x::'a)" "group.inv (group.sub \<S> H) (x::'a)");
val _ = check "the host's, by its structure"
  (reads "inv\<^bsub>\<S>\<^esub> x" "group.inv \<S> x");
(*a long candidate stays on one line, so that the table is aligned*)
val untyped = (case Exn.result (fn () => Syntax.read_term ctxt "inv x = y") () of
    Exn.Res _ => "(none)"
  | Exn.Exn exn => Protocol_Message.clean_output (Runtime.exn_message exn));
val _ = check "B7 for a name in an instance context"
  (untyped = cat_lines
    ["Ambiguous name \"inv\"",
     "Candidates:",
     "  group.inv (group.sub \<S> H)  : 'a \<Rightarrow> 'a                    (from \"Instance_Test.group (sub\<^bsub>\<S>\<^esub> H)\")",
     "  Hilbert_Choice.inv         : (?'a \<Rightarrow> ?'b) \<Rightarrow> ?'b \<Rightarrow> ?'a    (without a structure)",
     "Please annotate \"inv\" with its type"]);
val _ = check "carrier prints back"
  (plain (Syntax.string_of_term ctxt (Syntax.read_term ctxt "carrier")) = "carrier");
val _ = check "x \<in> carrier prints back"
  (plain (Syntax.string_of_term ctxt (Syntax.read_term ctxt "x \<in> carrier")) = "x \<in> carrier");
\<close>
end

ML \<open>
val _ = check "outside the block: no warning"
  (Concept_Notation.alias_warning_text \<^context>
    {kind = Markup.constantN, binding = Binding.name "inv", name = "Hilbert_Choice.inv"} = NONE);
\<close>

text \<open>The table of an instance (6.3.5): what its context defines is read and printed there by its
  short name and symbol; a key that the type of the instance term has already is refused
  (6.16 item 3).\<close>

context group.sub
begin
definition twice :: "'a \<Rightarrow> 'a" where "twice x = mult x x"
definition cube :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<odot>\<close> 70) where "cube x y = mult x (mult y y)"
ML \<open>
val ctxt = \<^context>;
fun reads text long = Syntax.read_term ctxt text aconv Syntax.read_term ctxt long;
val plain = XML.content_of o YXML.parse_body;
val _ = check "a definition of the instance context, by its short name"
  (reads "twice (x::'a)" "group.sub.twice \<S> H (x::'a)");
val _ = check "it prints back"
  (plain (Syntax.string_of_term ctxt (Syntax.read_term ctxt "twice (x::'a)")) = "twice x");
val _ = check "its symbol"
  (reads "(x::'a) \<odot> y" "group.sub.cube \<S> H (x::'a) y");
val refused_text = Unsynchronized.ref "";
\<close>
local_setup \<open>fn lthy =>
  (case Exn.result (fn () =>
      Local_Theory.define ((Binding.name "inv", NoSyn), ((Binding.empty, []), \<^term>\<open>\<lambda>x::'a. x\<close>)) lthy) () of
    Exn.Res _ => lthy
  | Exn.Exn exn => (refused_text := Protocol_Message.clean_output (Runtime.exn_message exn); lthy))\<close>
notation mult (infixl \<open>\<oplus>\<close> 65)
ML \<open>
val ctxt = \<^context>;
val _ = check "notation in the instance context: the instance's operation"
  (Syntax.read_term ctxt "(x::'a) \<oplus> y" aconv
    Syntax.read_term ctxt "monoid.mult (group.monoid (group.sub \<S> H)) (x::'a) y");
val no_notation_text = Unsynchronized.ref "";
\<close>
local_setup \<open>fn lthy =>
  (case Exn.result (fn () => Local_Theory.notation_cmd false Syntax.mode_default [("mult", NoSyn)] lthy) () of
    Exn.Res lthy' => lthy'
  | Exn.Exn exn => (no_notation_text := Protocol_Message.clean_output (Runtime.exn_message exn); lthy))\<close>
ML \<open>
val _ = check "no_notation in the instance context"
  (String.isPrefix "no_notation cannot be used in the instance context \"group.sub\"" (! no_notation_text) andalso
   String.isSubstring "\nPlease write no_notation outside the instance context" (! no_notation_text));
val _ = check "a key that the type has already is refused"
  (! refused_text = cat_lines
    ["The name \"inv\" is already bound to \"group.inv\" in concept \"group\"",
     "The instance context \"group.sub\" cannot bind it to another term",
     "Please use a different name"]);
\<close>
end

text \<open>An alias of a name that nothing provides yet, then a definition of that name in the block:
  the definition is a key of the block, and its full name reads as the definition.\<close>

context group begin
alias later = Hilbert_Choice.inv
definition later :: "'a \<Rightarrow> 'a" where "later x = mult x x"
ML \<open>
val ctxt = \<^context>;
val _ = check "the bare name after alias and definition: the block's"
  (Syntax.read_term ctxt "later (x::'a)" aconv Syntax.read_term ctxt "group.later \<S> (x::'a)");
val _ = check "its full name: the definition"
  (case Syntax.read_term ctxt "Instance_Test.group.later" of
    Const (c, _) => c = "Instance_Test.group.later"
  | _ => false);
\<close>
end

text \<open>The name of the alias is that of a constant under the prefix of the block, which no source
  provides: here a concealed one.\<close>

context group begin
local_setup \<open>fn lthy =>
  lthy |> Local_Theory.define
    ((Binding.concealed (Binding.name "hidden_c"), NoSyn), ((Binding.empty, []), \<^term>\<open>True\<close>)) |> #2\<close>
ML \<open>
val ctxt = \<^context>;
val _ = check "an alias whose name is that of a constant already"
  (Concept_Notation.alias_error_text ctxt (alias "hidden_c" \<^const_name>\<open>True\<close>) =
    refused "concept" "hidden_c" "\"group.hidden_c\" is already a constant" "Please use a different name");
\<close>
end
text \<open>A package names what it has just declared by an alias to it, as typedef does for its
  morphisms: such an alias takes no name and is not refused.\<close>

context group begin
typedef tt = "UNIV :: nat set" ..
ML \<open>
val ctxt = \<^context>;
val full = Local_Theory.full_name ctxt (Binding.name "hidden_c");
val _ = check "an alias to the constant of its own full name: no error"
  (Concept_Notation.alias_error_text ctxt (alias "hidden_c" full) = NONE);
val _ = check "typedef in the block: its morphisms"
  (can (Syntax.read_term ctxt) "Rep_tt" andalso can (Syntax.read_term ctxt) "Abs_tt");
\<close>
end

context group.sub begin
ML \<open>
val ctxt = \<^context>;
val _ = check "an alias in the context of an instance"
  (Concept_Notation.alias_error_text ctxt (alias "one" \<^const_name>\<open>one_class.one\<close>) =
    refused "instance contexts" "one" taken_over "Please write \"Groups.one_class.one\" instead");
val _ = check "a name no source provides, in the context of an instance: no error"
  (Concept_Notation.alias_error_text ctxt (alias "my_one" \<^const_name>\<open>one_class.one\<close>) = NONE);
\<close>
end
text \<open>A mark written after a proposition that reads as the concept of an instance (5.10): the
  mark is that concept on the instance term, as if written out.\<close>

context group begin
ML \<open>
val ctxt = \<^context>;
val marked = Syntax.read_prop ctxt "sub (K::'a set) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y";
val _ = check "a mark after sub K: the instance's table"
  (marked aconv
    Syntax.read_prop ctxt "group (group.sub \<S> K) \<Longrightarrow> group.sub.twice \<S> K (x::'a) = y");
val _ = check "a mark after sub K: as written out"
  (marked aconv
    Syntax.read_prop ctxt "group (sub (K::'a set)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y");
(*below a connective, a position that asks bool, as at the whole statement (5.10)*)
val below = Syntax.read_prop ctxt "sub K \<lbrakk>structure\<rbrakk> \<and> True";
val _ = check "a mark after sub K below a connective: as written out"
  (below aconv
    Syntax.read_prop ctxt "Instance_Test.group (sub K) \<lbrakk>structure\<rbrakk> \<and> True" andalso
   below aconv Syntax.read_prop ctxt "Instance_Test.group (group.sub \<S> K) \<and> True");
(*the structure written prints as the rest of the term, here in the names of the block (8.4)*)
val in_block = Syntax.read_term ctxt "group.sub.twice \<S> K (x::'a)";
val in_block_printed = XML.content_of (YXML.parse_body (Syntax.string_of_term ctxt in_block));
val _ = check ("in the block, the instance's name in the subscript, got " ^ in_block_printed)
  (in_block_printed = "twice\<^bsub>sub K\<^esub> x" andalso
   Syntax.read_term (Variable.declare_term in_block ctxt) in_block_printed aconv in_block);
\<close>
end

ML \<open>
val ctxt = \<^context>;
val plain = XML.content_of o YXML.parse_body;
val long = Syntax.read_term ctxt "group.sub.twice (G::'a group) K (x::'a)";
val _ = check "outside the instance context, with its structure written"
  (Syntax.read_term ctxt "twice\<^bsub>group.sub (G::'a group) K\<^esub> (x::'a)" aconv long);
val printed = plain (Syntax.string_of_term ctxt long);
(*the structure written prints as the rest of the term (8.4)*)
val _ = check "outside the instance context, it prints with its structure and reads back"
  (printed = "twice\<^bsub>sub\<^bsub>G\<^esub> K\<^esub> x" andalso
   Syntax.read_term ctxt ("(" ^ printed ^ ") :: 'a") aconv long);
\<close>

ML \<open>
val _ = check "outside the block: no error"
  (Concept_Notation.alias_error_text \<^context> (alias "inv" "Hilbert_Choice.inv") = NONE);
\<close>

text \<open>The table of an instance on a marked structure that is its instance term (ruling M7 step 8).\<close>

lemma fixes G :: "'a group" and K :: "'a set" assumes "group (group.sub G K)" (structure) shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "a mark on an instance term gives the instance's table"
      (Syntax.read_term ctxt "twice (x::'a)" aconv Syntax.read_term ctxt "group.sub.twice G K (x::'a)");
  \<close>
  show ?thesis ..
qed

text \<open>Another constant named like a name of the table of an instance prints with a longer name
  where a source gives that table (6.4 "打印" step 4).\<close>

definition twice :: "'b \<Rightarrow> 'b" where "twice y = y"

ML \<open>
(*t prints as s, and s reads back as t, as a proposition where t is one*)
fun prints ctxt s t =
  let
    val printed = plain (Syntax.string_of_term ctxt t);
    val read = if fastype_of t = propT then Syntax.read_prop else Syntax.read_term;
  in
    check ("prints " ^ quote s ^ ", got " ^ quote printed) (printed = s);
    check ("reads back " ^ quote s) (read (Variable.declare_term t ctxt) s aconv t)
  end;
val twice_x = Syntax.read_term \<^context> "Instance_Test.twice (x::'a)";
val _ = prints \<^context> "twice x" twice_x;
\<close>

lemma fixes G :: "'a group" and K :: "'a set" assumes "group (group.sub G K)" (structure) shows True
proof -
  ML_val \<open>val _ = prints \<^context> "Instance_Test.twice x" twice_x\<close>
  show ?thesis ..
qed

context group.sub begin
ML \<open>
val _ = check "an alias of a name of the instance's table, in its context"
  (Concept_Notation.alias_error_text \<^context> (alias "twice" \<^const_name>\<open>Instance_Test.twice\<close>) =
    refused "instance contexts" "twice" taken_over "Please write \"Instance_Test.twice\" instead");
\<close>
end

text \<open>A command's bracket on a global instance is a source of known type when printing, as when
  reading: the instance's table counts.\<close>

concept_instance zint: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

context zint begin
definition twice :: "int \<Rightarrow> int" where "twice i = i + i"
end

ML \<open>
val ctxt = \<^context>;
val twice_i = Syntax.read_term ctxt "Instance_Test.twice (i::int)";
val _ = prints ctxt "twice i" twice_i;
val _ = prints (Proof_Context.read_bracket [("zint", SOME "int monoid")] ctxt) "Instance_Test.twice i" twice_i;
val _ =
  (case Exn.result (Syntax.read_term ctxt) "twice\<^bsub>G\<^esub> x" of
    Exn.Exn exn =>
      \<^assert> (Protocol_Message.clean_output (Runtime.exn_message exn) =
        "The name \"twice\<^bsub>G\<^esub>\" cannot be resolved: no concept provides \"twice\"")
  | Exn.Res _ => error "Expected an error for an instance-only name on a structure of unknown type");
\<close>

text \<open>A bracket on a global instance whose name is also a name of a concept: the stored bracket
  holds the name parsed, as a trigger, and printing reads it as reading does, so the source is of
  known type and the instance's table counts (notation plan 11.2 item 12).  A bracket that reading
  refuses gives no source when printing, and printing does not fail.\<close>

concept 'a named = zq :: 'a + assumes named_triv: "True"

concept_instance zq: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

context zq begin
definition thrice :: "int \<Rightarrow> int" where "thrice i = i + i + i"
end

ML \<open>
val ctxt = \<^context>;
val _ = check "zq is a name" (Concept_Notation.is_name_key \<^theory> "zq");
val thrice_i = Syntax.read_term ctxt "Instance_Test.zq.thrice (i::int)";
val _ = prints (Proof_Context.read_bracket [("zq", SOME "int monoid")] ctxt) "thrice i" thrice_i;
val _ =
  let val printed = plain (Syntax.string_of_term (Proof_Context.read_bracket [("G", SOME "nat")] ctxt) twice_i)
  in check ("under a bracket that reading refuses: prints " ^ quote printed) (printed = "twice i") end;
\<close>

text \<open>The entries of an instance's table are added to those the structure has otherwise, never put
  first and never left out (notation plan 6.4 (c), 11.2 item 11): \<open>k\<^bsub>C K\<^esub>\<close> reads the
  instance's entry where \<open>C\<close> has none; a concept on the type that declares the key later gives
  a second term, which is an ambiguity.\<close>

ML \<open>
fun message f =
  (case Exn.result f () of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));
val ctxt = \<^context>;
val zint_twice = Syntax.read_term ctxt "Instance_Test.zint.twice (i::int)";
val _ = check "twice\<^bsub>monoid zint\<^esub>: the instance's entry, as monoid has none"
  (Syntax.read_term ctxt "twice\<^bsub>monoid zint\<^esub> (i::int)" aconv zint_twice);
val _ = check "twice\<^bsub>zint\<^esub>: the instance's entry, as the type has none"
  (Syntax.read_term ctxt "twice\<^bsub>zint\<^esub> (i::int)" aconv zint_twice);
val _ = prints ctxt "twice\<^bsub>zint\<^esub> i" zint_twice;
\<close>

concept 'a mon2 = "'a monoid" + assumes mon2_triv: "True"

context mon2 begin
definition twice :: "'a \<Rightarrow> 'a" where "twice x = mult x x"
end

ML \<open>
val ctxt = \<^context>;
val _ = check "twice\<^bsub>zint\<^esub>: mon2 on the type gives another term: ambiguous"
  (case message (fn () => Syntax.read_term ctxt "twice\<^bsub>zint\<^esub> (i::int)") of
    SOME msg => String.isPrefix "Ambiguous name" msg
  | NONE => false);
(*a row of an instance's table has no concept, so no k\<^bsub>C K\<^esub> (6.8 P1.1)*)
val _ = prints ctxt "zint.twice i" zint_twice;
\<close>

text \<open>A source on the structure whose concepts lack the key: reading goes on by type, and the
  instance's entry is added to those of the type (6.4 (c) items 2 and 3).\<close>

ML \<open>
val ctxt = \<^context>;
val _ = check "twice\<^bsub>zint\<^esub> under a bracket of monoid zint: by type, ambiguous with mon2"
  (case message (fn () =>
      Syntax.read_term (Proof_Context.read_bracket [("zint", SOME "int monoid")] ctxt) "twice\<^bsub>zint\<^esub> (i::int)") of
    SOME msg => String.isPrefix "Ambiguous name" msg
  | NONE => false);
(*printing asks the same: twice\<^bsub>zint\<^esub> would not read back; a fixed twice blocks the
  form without a structure*)
val ctxt_b =
  Proof_Context.read_bracket [("zint", SOME "int monoid")] ctxt
  |> Proof_Context.add_fixes [(\<^binding>\<open>twice\<close>, NONE, NoSyn)] |> #2;
val _ = prints ctxt_b "zint.twice i" zint_twice;
\<close>

text \<open>A structure whose type is known only in part (11.2 item 11, the structure of a source): a
  constant applied to subterms is typed by its own type, and a subterm of unknown type is a copy.
  The instance term group.sub ?S ?H then matches by the ordinary typed matching, so the instance's
  table counts on a mark, on a written structure, and on a command's bracket when printing.\<close>

ML \<open>
val ctxt = \<^context>;
val sub_twice = Syntax.read_term ctxt "group.sub.twice (G::'a group) K (x::'a)";
val _ = check "a mark on an instance term, K of unknown type"
  (Syntax.read_prop ctxt "group (group.sub (G::'a group) K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y" aconv
    Syntax.read_prop ctxt "group (group.sub (G::'a group) K) \<Longrightarrow> group.sub.twice G K (x::'a) = y");
val _ = check "a mark on an instance term, G and K of unknown type"
  (Syntax.read_prop ctxt "group (group.sub G K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> cube (x::'a) y = z" aconv
    Syntax.read_prop ctxt "group (group.sub (G::'a group) K) \<Longrightarrow> group.sub.cube G K (x::'a) y = z");
(*the type of G is linked to that of x only by the instance's entry; Isabelle's own twice reads
  for every other type of G, so the types do not decide (E2); the type of the occurrence is
  determined, so several terms fit and the report asks for one (R6.4)*)
val twice_lines =
  ["Candidates:",
   "  group.sub.twice G K  : ?'a \<Rightarrow> ?'a    (from \"Instance_Test.group (group.sub G K)\")",
   "  Instance_Test.twice  : ?'a \<Rightarrow> ?'a    (without a structure)"];
val _ = check "the same with a name that Isabelle also reads: ambiguous"
  (message (fn () => Syntax.read_prop ctxt "group (group.sub G K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y") =
    SOME (cat_lines
     ["Ambiguous name \"twice\"",
      "Candidates:",
      "  group.sub.twice G K  : 'a \<Rightarrow> 'a    (from \"Instance_Test.group (group.sub G K)\", if G :: 'a group)",
      "  Instance_Test.twice  : 'a \<Rightarrow> 'a    (without a structure)",
      "Please write one of the above terms"]));
val _ = check "the same with the type of the occurrence open: B7"
  (message (fn () => Syntax.read_prop ctxt "group (group.sub G K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice x = y") =
    SOME (cat_lines (["Ambiguous name \"twice\""] @ twice_lines @ ["Please annotate \"twice\" with its type"])));
val _ = check "the same with K typed" (Syntax.read_prop ctxt
  "group (group.sub G (K::'a set)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y" aconv
  Syntax.read_prop ctxt "group (group.sub G (K::'a set)) \<Longrightarrow> group.sub.twice G K (x::'a) = y");
val _ = check "the same with the structure typed" (Syntax.read_prop ctxt
  "group (group.sub G K :: 'a group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y" aconv
  Syntax.read_prop ctxt "group (group.sub (G::'a group) K) \<Longrightarrow> group.sub.twice G K (x::'a) = y");
val _ = check "the same with the structure of another type: Isabelle's twice" (Syntax.read_prop ctxt
  "group (group.sub G K :: 'b group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y" aconv
  Syntax.read_prop ctxt "group (group.sub (G::'b group) K) \<Longrightarrow> Instance_Test.twice (x::'a) = y");
val _ = check "a written structure, G and K of unknown type"
  (Syntax.read_term ctxt "twice\<^bsub>group.sub G K\<^esub> (x::'a)" aconv sub_twice);
val _ = prints (Proof_Context.read_bracket [("group.sub G K", SOME "'a group")] ctxt) "twice x" sub_twice;
\<close>

text \<open>A bracket that reading refuses, on a structure whose printing asks the printing rows: it
  is read in a context where it is no source yet, so its message prints and printing returns.\<close>

ML \<open>
val ctxt = \<^context>;
val no_type = Proof_Context.read_bracket [("group.sub G K", NONE)] ctxt;
val _ = check "printing under a bracket without a type returns, as without the bracket"
  (plain (Syntax.string_of_term no_type sub_twice) = "twice\<^bsub>sub\<^bsub>G\<^esub> K\<^esub> x");
val _ = check "reading under it gives the message"
  (case message (fn () => Syntax.read_term no_type "x") of
    SOME msg => String.isPrefix "The structure \"group.sub G K\"" msg andalso
      String.isSubstring " must be annotated with a concept type" msg
  | NONE => false);
\<close>

text \<open>A structure whose first argument has a type variable of its own: the concept's type
  arguments stay apart from it.\<close>

definition img :: "('b \<Rightarrow> 'a) \<Rightarrow> 'b group \<Rightarrow> 'a group" where "img f G = undefined"

ML \<open>
val ctxt = \<^context>;
val _ = check "group.sub (img f G) H, f :: nat => int"
  (Syntax.read_prop ctxt "group (group.sub (img (f::nat \<Rightarrow> int) G) H) \<lbrakk>structure\<rbrakk> \<Longrightarrow> cube (x::int) y = z" aconv
    Syntax.read_prop ctxt "group (group.sub (img (f::nat \<Rightarrow> int) G) H) \<Longrightarrow> group.sub.cube (img f G) H (x::int) y = z");
val _ = check "the condition is on f"
  (message (fn () => Syntax.read_prop ctxt
      "group (group.sub (img f G) H) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y") =
    SOME (cat_lines
     ["Ambiguous name \"twice\"",
      "Candidates:",
      "  group.sub.twice (img f G) H  : 'a \<Rightarrow> 'a    (from \"Instance_Test.group (group.sub (img f G) H)\", if f :: _ \<Rightarrow> 'a)",
      "  Instance_Test.twice          : 'a \<Rightarrow> 'a    (without a structure)",
      "Please write one of the above terms"]));
\<close>

text \<open>A copy whose type the candidate leaves free, before the copy that needs a type: the
  condition is on the latter (R6.4).\<close>

definition pinned :: "'u \<Rightarrow> 'a group \<Rightarrow> 'a group" where "pinned u G = G"

ML \<open>
val ctxt = \<^context>;
val free_copy = message (fn () => Syntax.read_prop ctxt
  "group (group.sub (pinned u G) H) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y");
val _ = check ("the condition is on G, got " ^ the_default "(none)" free_copy)
  (free_copy =
    SOME (cat_lines
     ["Ambiguous name \"twice\"",
      "Candidates:",
      "  group.sub.twice (pinned u G) H  : 'a \<Rightarrow> 'a    (from \"Instance_Test.group (group.sub (pinned u G) H)\", if G :: 'a group)",
      "  Instance_Test.twice             : 'a \<Rightarrow> 'a    (without a structure)",
      "Please write one of the above terms"]));
\<close>

text \<open>A global instance whose constant has a type variable and no argument: its table counts.\<close>

concept_instance pset: "'a set monoid"
  where carrier = "UNIV" (transparent)  mult = "(\<union>)" (transparent)  one = "{}" (transparent)
  by auto

context pset begin
definition sq :: "'a set \<Rightarrow> 'a set" where "sq X = mult X X"
end

ML \<open>
val ctxt = \<^context>;
val pset_sq = Syntax.read_term ctxt "Instance_Test.pset.sq (X::nat set)";
val _ = check "sq\<^bsub>pset\<^esub>: the instance's entry"
  (Syntax.read_term ctxt "sq\<^bsub>pset\<^esub> (X::nat set)" aconv pset_sq);
val _ = prints ctxt "sq\<^bsub>pset\<^esub> X" pset_sq;
(*the instance term is found in the structure as read, also where its type is open (5.5); the
  type of the instance's entry is that of the premise's pset*)
val _ = check "a mark on the instance: the instance's entry"
  (Syntax.read_prop ctxt "monoid pset \<lbrakk>structure\<rbrakk> \<Longrightarrow> sq (X::nat set) = Y" aconv
    Syntax.read_prop ctxt
      "monoid (pset :: nat set monoid) \<Longrightarrow> Instance_Test.pset.sq (X::nat set) = Y");
(*one mark has one set of type parameters (5.5)*)
val two_types =
  the_default "(none)" (message (fn () =>
    Syntax.read_prop (Config.put Subtyping.coercion_enabled false ctxt)
      ("monoid pset \<lbrakk>structure\<rbrakk> \<Longrightarrow> " ^
        "sq (X::nat set) = Y \<and> sq (Z::bool set) = W")));
val _ = check ("a mark on the instance, used at two types: refused, got:\n" ^ two_types)
  (String.isSubstring "Clash of types \"bool\" and \"nat\"" two_types andalso
   String.isSubstring "Operator:  sq :: nat set \<Rightarrow> nat set" two_types andalso
   String.isSubstring "Operand:   Z :: bool set" two_types);
(*the type of {} is neither in the type of the structure nor fixed by its variables (5.5)*)
val separate =
  Syntax.read_prop ctxt
    "group (pinned {} G) \<lbrakk>structure\<rbrakk> \<Longrightarrow> mult (x::'a) y = z \<and> mult z x = y";
val _ = check "a type variable that only a constant of the structure has: apart at each use"
  (length (Term.fold_aterms
    (fn Const (c, T) => c = \<^const_name>\<open>pinned\<close> ? insert (op =) T | _ => I) separate []) = 3);
\<close>

text \<open>Two notations for one symbol in one instance context: the later supersedes, as in a concept
  (3.8).\<close>

context zint begin
definition zp1 :: "int \<Rightarrow> int \<Rightarrow> int" where "zp1 i j = i + j"
definition zp2 :: "int \<Rightarrow> int \<Rightarrow> int" where "zp2 i j = i - j"
notation zp1 (infixl \<open>\<oslash>\<close> 70)
notation zp2 (infixl \<open>\<oslash>\<close> 70)
ML \<open>
val _ = check "the later notation for one symbol in an instance context supersedes"
  (Syntax.read_term \<^context> "(x::int) \<oslash> y" aconv Syntax.read_term \<^context> "Instance_Test.zint.zp2 (x::int) y");
\<close>
end

text \<open>Two tables on one constant: the member \<open>fam.cmon\<close> of a family continues \<open>fam.monoid\<close>.
  In an instance context the first table on its lookup chain with the key wins; elsewhere two
  different terms are an ambiguity (3.5).\<close>

concept 'a cmon = "'a monoid" + assumes cmon_comm: "mult x y = mult y x"

concept_family fam

concept_instance fam: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

concept_instance fam: cmon
  by (auto simp: algebra_simps)

context fam.monoid begin
definition dbl :: "int \<Rightarrow> int" where "dbl i = i + i"
end

context fam.cmon begin
definition dbl :: "int \<Rightarrow> int" where "dbl i = 2 * i"
ML \<open>
val _ = check "in the context of fam.cmon: its own table first on the chain"
  (Syntax.read_term \<^context> "dbl\<^bsub>fam.monoid\<^esub> (i::int)" aconv
    Syntax.read_term \<^context> "Instance_Test.fam.cmon.dbl (i::int)");
\<close>
end

context fam.monoid begin
ML \<open>
val _ = check "in the context of fam.monoid: fam.cmon is not on its chain"
  (Syntax.read_term \<^context> "dbl\<^bsub>fam.monoid\<^esub> (i::int)" aconv
    Syntax.read_term \<^context> "Instance_Test.fam.monoid.dbl (i::int)");
\<close>
end

ML \<open>
val _ = check "outside the instance contexts: two tables, two terms, an ambiguity"
  (case message (fn () => Syntax.read_term \<^context> "dbl\<^bsub>fam.monoid\<^esub> (i::int)") of
    SOME msg => String.isPrefix "Ambiguous name" msg
  | NONE => false);
\<close>

text \<open>fam.cmon defines no constant: the symbols of its table are listed on the constant of fam.monoid
  (8.7).\<close>

context fam.cmon begin
definition only_cmon :: "int \<Rightarrow> int \<Rightarrow> int" (infixl \<open>\<boxplus>\<close> 70) where "only_cmon i j = i"
end

ML \<open>
fun lists_it ctxt =
  exists (String.isSubstring "\<boxplus>") (Concept_Notation.notation_lines ctxt {names = false});
\<close>

context fam.cmon begin
ML \<open>val _ = check "the symbol of a member without a constant, in its context" (lists_it \<^context>);\<close>
end

context structure "fam.monoid" :: "int monoid" begin
ML \<open>val _ = check "the same under a mark on the constant that it continues" (lists_it \<^context>);\<close>
end

context structure "zint" :: "int monoid" begin
ML \<open>val _ = check "not under a mark on another instance" (not (lists_it \<^context>));\<close>
end

text \<open>The lookup chain, not the order of the declarations: a key defined first in fam.cmon, then in
  fam.monoid.\<close>

context fam.cmon begin
definition trp :: "int \<Rightarrow> int" where "trp i = 3 * i"
end

context fam.monoid begin
definition trp :: "int \<Rightarrow> int" where "trp i = i + i + i"
end

context fam.cmon begin
ML \<open>
val _ = check "in the context of fam.cmon: its own table first, whatever was declared first"
  (Syntax.read_term \<^context> "trp\<^bsub>fam.monoid\<^esub> (i::int)" aconv
    Syntax.read_term \<^context> "Instance_Test.fam.cmon.trp (i::int)");
\<close>
end

text \<open>A table on the constant that is not on the chain does not count in an instance context:
  fam.ccmon is below fam.cmon.\<close>

concept 'a ccmon = "'a cmon" + assumes ccmon_triv: "True"

concept_instance fam: ccmon
  by -

context fam.monoid begin
definition qd :: "int \<Rightarrow> int" where "qd i = i"
end

context fam.ccmon begin
definition qd :: "int \<Rightarrow> int" where "qd i = 0 + i"
end

context fam.cmon begin
ML \<open>
val _ = check "in the context of fam.cmon: the first table on its chain, fam.ccmon not counted"
  (Syntax.read_term \<^context> "qd\<^bsub>fam.monoid\<^esub> (i::int)" aconv
    Syntax.read_term \<^context> "Instance_Test.fam.monoid.qd (i::int)");
\<close>
end

text \<open>The chain is taken for each key: a symbol at another pattern from a table further on the
  chain still counts (3.5, a symbol's key is its name and pattern).\<close>

context fam.monoid begin
definition sop :: "int set \<Rightarrow> int set \<Rightarrow> int set" (infixl \<open>\<circledcirc>\<close> 70) where "sop A B = A \<inter> B"
end

context fam.cmon begin
definition eop :: "int \<Rightarrow> int \<Rightarrow> int" (infixl \<open>\<circledcirc>\<close> 70) where "eop i j = i * j"
ML \<open>
val _ = check "in the context of fam.cmon: the symbol on sets from fam.monoid"
  (Syntax.read_term \<^context> "(A::int set) \<circledcirc>\<^bsub>fam.monoid\<^esub> B" aconv
    Syntax.read_term \<^context> "Instance_Test.fam.monoid.sop A B");
val _ = check "in the context of fam.cmon: the symbol on elements from its own table"
  (Syntax.read_term \<^context> "(i::int) \<circledcirc>\<^bsub>fam.monoid\<^esub> j" aconv
    Syntax.read_term \<^context> "Instance_Test.fam.cmon.eop i j");
\<close>
end

text \<open>An entry of an instance's table that does not take the ambient structure: its structure
  pattern keeps a variable, so no form with a written structure is printed (P4).\<close>

context group.sub begin
definition hset :: "'a set" where "hset = H \<inter> H"
end

ML \<open>
val ctxt = \<^context>;
val _ = check "a split subscript types even the ambient structure"
  (Syntax.read_term ctxt (Syntax.implode_input
    \<open>hset\<^bsub>group.sub G (H::nat set)\<^esub> = H \<and> G = G\<close>) aconv
   Syntax.read_term ctxt (Syntax.implode_input
    \<open>group.sub.hset (H::nat set) = H \<and> (G::nat group) = G\<close>));
val _ = check "the type on a split subscript is checked"
  (case Exn.result (Syntax.read_term ctxt) (Syntax.implode_input
      \<open>hset\<^bsub>(group.sub G H :: nat group)\<^esub> = H \<and> G = (G::bool group)\<close>) of
    Exn.Exn (ERROR msg) => String.isPrefix "Type unification failed" (Protocol_Message.clean_output msg)
  | _ => false);
val _ =
  let
    fun observe _ ts =
      (check "before inference an instance parameter stands in its slot and in the structure"
        (Term.fold_aterms (fn Free ("H", _) => Integer.add 1 | _ => I) (hd ts) 0 = 4); ts);
    val ctxt' = Context.proof_map (Syntax_Phases.term_check ~199 "observe" observe) ctxt;
    val nested = Syntax.implode_input
      \<open>hset\<^bsub>group.sub G (hset\<^bsub>group.sub G (H::nat set)\<^esub>)\<^esub>\<close>;
  in check "nested split subscripts"
    (Syntax.read_term ctxt' nested aconv Syntax.read_term ctxt (Syntax.implode_input
      \<open>group.sub.hset (group.sub.hset (H::nat set))\<close>)) end;
val _ = check "a split subscript under a binder"
  (Syntax.read_term ctxt (Syntax.implode_input \<open>\<lambda>H. hset\<^bsub>group.sub (G::nat group) H\<^esub>\<close>) aconv
   Syntax.read_term ctxt (Syntax.implode_input \<open>\<lambda>H::nat set. group.sub.hset H\<close>));
val _ = check "a split subscript keeps an eta-redex in an instance parameter"
  (Syntax.read_term ctxt (Syntax.implode_input
     \<open>hset\<^bsub>group.sub (G::nat group) (p (\<lambda>x::nat. (f::nat \<Rightarrow> nat) x))\<^esub>\<close>) aconv
   Syntax.read_term ctxt (Syntax.implode_input
     \<open>group.sub.hset ((p (\<lambda>x::nat. (f::nat \<Rightarrow> nat) x))::nat set)\<close>));
val hset = Syntax.read_term ctxt "group.sub.hset";
val hset_t =
  list_comb (hset, map_index (fn (i, T) => Free ("v" ^ string_of_int i, T)) (binder_types (fastype_of hset)));
val printed = plain (Syntax.string_of_term ctxt hset_t);
val _ = check ("an entry without the ambient structure prints no variable: " ^ quote printed)
  (not (String.isSubstring "?" printed) andalso
   can (Syntax.read_term (Variable.declare_term hset_t ctxt)) printed);
\<close>

text \<open>A schematic structure is no variable of the row: the forms with a written structure are
  printed (8.3, P4).\<close>

ML \<open>
val ctxt = \<^context>;
val ctxt_s = Proof_Context.set_mode Proof_Context.mode_schematic ctxt;
val schematic = Syntax.read_term ctxt_s;
val _ = prints ctxt_s "carrier\<^bsub>Instance_Test.group ?G\<^esub>"
  (schematic "monoid.carrier (group.monoid (?G::'a group))");
val _ = prints ctxt_s "twice\<^bsub>sub\<^bsub>?G\<^esub> ?K\<^esub> ?x"
  (schematic "group.sub.twice (?G::'a group) ?K (?x::'a)");
\<close>

text \<open>The structure written prints as the rest of the term (8.4): \<open>k\<^bsub>K\<^esub>\<close> leaves the view
  out where the head of \<open>K\<close> gives its concept; \<open>k\<^bsub>C K\<^esub>\<close> with an operation in \<open>K\<close>, whose
  head \<open>F\<close> gives no concept here.\<close>

ML \<open>
val ctxt = \<^context>;
val _ = prints ctxt "carrier\<^bsub>sub\<^bsub>G\<^esub> K\<^esub>"
  (Syntax.read_term ctxt "monoid.carrier (group.monoid (group.sub (G::'a group) K))");
val _ = prints ctxt "carrier\<^bsub>Instance_Test.group (F one\<^bsub>M\<^esub>)\<^esub>"
  (Syntax.read_term ctxt
    "monoid.carrier (group.monoid ((F::'a \<Rightarrow> 'a group) (monoid.one (M::'a monoid))))");
\<close>

text \<open>A name that is a keyword of the grammar here is not printed with a written structure
  (8.4): \<open>carrier\<^bsub>M\<^esub>\<close> would not parse.\<close>

context fixes M :: "'a monoid"
begin

notation Set.empty (\<open>carrier\<close>)

ML \<open>
val ctxt = \<^context>;
val t = Syntax.read_term ctxt "monoid.carrier M";
val printed = plain (Syntax.string_of_term ctxt t);
val _ = check ("a name that is a keyword: no written structure, got " ^ quote printed)
  (not (String.isSubstring "\<^bsub>" printed) andalso Syntax.read_term ctxt printed aconv t);
\<close>

(*notation of a global constant here is global: taken back*)
no_notation Set.empty (\<open>carrier\<close>)

end

section \<open>The hooks of concept_instance (C 4, 7.2)\<close>

ML \<open>
val shown_text = Protocol_Message.clean_output;
(*the errors of the commands of a text, which are run from the theory*)
fun errors_of thy text =
  let
    val trs =
      Outer_Syntax.parse_text thy (fn () => {skip_theory = false, theory = thy})
        Position.start text;
    fun run tr (msgs, SOME st) =
          let val (errs, st') = Toplevel.command_errors tr st
          in (msgs @ map (shown_text o #2 o #1) errs, st') end
      | run _ result = result;
  in #1 (fold run trs ([], SOME (Toplevel.make_state (SOME (Context.Theory thy))))) end;
fun complaint thy text =
  (case errors_of thy text of [] => "no error" | msgs => cat_lines msgs);
\<close>

text \<open>A nested instance's name is checked where the command has defined the constant, before the
  proof: the command alone, which no proof ends, is refused (3.7).\<close>

ML \<open>
val got =
  complaint \<^theory>
    ("concept_instance (in mon2) carrier: monoid where carrier = \"H\" " ^
     "mult = \"monoid.mult \<S>\" one = \"monoid.one \<S>\" for H");
val _ = check ("a nested instance of a refinement named after an inherited name, refused at the command: " ^ quote got)
  (got = cat_lines
    ["The name \"carrier\" is already bound to \"monoid.carrier\" in concept \"monoid\"",
     "Concept \"mon2\" inherits this name and cannot define it again",
     "Please use a different name"]);
\<close>

text \<open>A message that the declaration of a concept prints about one of its facts, where the type
  layer has the concept but zone A's package has not stored it yet and zone D's data has no place
  for it: printing raises nothing.\<close>

ML \<open>
val got =
  complaint \<^theory>
    "concept 'a e4 = \"'a group\" + f :: 'a + assumes equality: \"x = (x :: 'a)\"";
val _ = check ("a fact printed while its concept is declared: " ^ quote got)
  (String.isPrefix "The name \"equality\" is already bound to the fact e4.equality" got andalso
   not (String.isSubstring "Unknown concept" got));
\<close>

text \<open>A member of a family whose condition writes a symbol under a mark, where only the member link
  gives the type of a parameter: the trials of the links read in the reading that asks only
  whether the types fit (C 4, 5.9).\<close>

concept 'a lmonoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a lgroup = "'a lmonoid" + inv :: "'a \<Rightarrow> 'a"

setup \<open>
  fn thy =>
    let
      val {term, ...} =
        the (find_first (fn e: Concept_Notation.own => #key e = "mult")
          (Concept_Notation.own_entries thy \<^const_name>\<open>lmonoid\<close>));
    in
      Concept_Notation.declare_notation {concept = \<^const_name>\<open>lmonoid\<close>, name = "mult", term = term,
        mixfix = Infixl (Input.string "*", 70, Position.no_range)} thy
    end
\<close>

declare [[quick_and_dirty]]

concept_family lfam

concept_instance lfam: lmonoid
  where carrier = "H" (transparent)  mult = "lmonoid.mult G" (transparent)  one = "lmonoid.one G" (transparent)
  if G: "'a lmonoid"
  for H :: "'a set"
  sorry

concept_instance lfam: lgroup
  where inv = "lgroup.inv G" (transparent)
  if G: "'a lgroup" (structure)
    and closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> x * y \<in> H"
  for H
  sorry

declare [[quick_and_dirty = false]]

ML \<open>
val T = Logic.unvarifyT_global (Sign.the_const_type \<^theory> \<^const_name>\<open>lfam.lgroup\<close>);
val _ = check ("the member link gives the type of H: " ^ Syntax.string_of_typ \<^context> T)
  (T = \<^typ>\<open>'a lgroup \<Rightarrow> 'a set \<Rightarrow> 'a lgroup\<close>);
\<close>

section \<open>What a check reports (2.2, 5.7)\<close>

ML_file "../thread_messages.ML"

ML \<open>
val ctxt = \<^context>;
(*what the check of a term reports, also where it fails*)
fun reports_of ctxt = Thread_Messages.reports_of (try (Syntax.read_term ctxt));
(*the types reported at the first symbol of the text*)
fun types_at_start ctxt text =
  maps YXML.parse_body (reports_of ctxt text)
  |> map_filter (fn XML.Elem ((name, props), body) =>
      if name = Markup.typingN andalso Properties.get props Markup.offsetN = SOME "1"
      then SOME (XML.content_of body) else NONE
    | _ => NONE)
  |> distinct (op =);
fun type_at_start name ctxt text T =
  let val got = types_at_start ctxt text
  in check (name ^ ", got: " ^ commas_quote got) (got = [T]) end;

(*at an occurrence written with its structure, the type after the structure*)
val _ = type_at_start "the type at an explicit form" ctxt
  "mult\<^bsub>M\<^esub> (x::'a) y = z \<and> M = (N::'a monoid)" "'a \<Rightarrow> 'a \<Rightarrow> 'a";
val _ = type_at_start "the type at an instance's entry that takes parts of the structure" ctxt
  "twice\<^bsub>group.sub (G::'a group) K\<^esub> (x::'a)" "'a \<Rightarrow> 'a";
val _ = type_at_start "the type at a name with two candidates"
  (Proof_Context.read_bracket [("group.sub G K", SOME "'a group")] ctxt)
  "twice (x::'a)" "'a \<Rightarrow> 'a";

(*a type error at an instance's entry that takes parts of the structure: as written*)
val parts_error =
  the_default "(none)" (message (fn () =>
    Syntax.read_term ctxt "twice\<^bsub>group.sub (G::nat group) K\<^esub> (b::bool)"));
val _ = check ("a type error at an entry that takes parts, got:\n" ^ parts_error)
  (String.isPrefix "Type unification failed" parts_error andalso
   String.isSubstring "twice\<^bsub>group.sub G K\<^esub> :: nat \<Rightarrow> nat" parts_error);

(*the entity of an operation is reported only where the whole check succeeds*)
fun reports_mult text = exists (String.isSubstring "monoid.mult") (reports_of ctxt text);
val _ = check "the operation of a term that reads is reported"
  (reports_mult "mult\<^bsub>(M::'a monoid)\<^esub> (x::'a) y");
val _ = check "the operation of a term with a type error is not reported"
  (not (reports_mult "mult\<^bsub>(M::'a monoid)\<^esub> (x::'a) (b::bool)"));

(*an occurrence in a part stands twice in the term under check*)
val outer = "hset\<^bsub>group.sub (G::'a group) (";
val hsets =
  maps YXML.parse_body (reports_of ctxt (outer ^ "hset\<^bsub>group.sub (G::'a group) K\<^esub>)\<^esub>"))
  |> map_filter (fn XML.Elem ((name, props), _) =>
      if name = Markup.entityN andalso
        Properties.get props Markup.nameN = SOME \<^const_name>\<open>group.sub.hset\<close>
      then SOME props else NONE
    | _ => NONE);
val offsets = map (fn props => the (Properties.get props Markup.offsetN)) hsets;
val _ = check ("an occurrence in a part: each position reported once, got: " ^ commas offsets)
  (not (has_duplicates (op =) hsets) andalso
   eq_set (op =) (offsets, ["1", string_of_int (1 + length (Symbol.explode outer))]));
\<close>

section \<open>A mark written in a value of an instance (4.6)\<close>

text \<open>Each value is a statement of its own for the marks written in it, whether or not the
  declaration leaves a type open: such a mark reaches neither the other values, the conditions
  nor the proof.  The declaration's marks reach every value, after the value's own.\<close>

concept 'a vm = vcar :: "'a set" + vmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<circledast>\<close> 70)
concept 'a vc = velems :: "'a set" + vop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

ML \<open>
val unprovided = cat_lines
  ["Notation \"\<circledast>\" cannot be resolved: no implicit structure here provides it",
   "Please write \"\<circledast>\<^bsub>the structure\<^esub>\" to say which structure is meant"];
val marked_value = "velems = \"{x. vm K \<lbrakk>structure\<rbrakk> \<and> x \<in> vcar}\"";
fun refused_with name text =
  let val got = complaint \<^theory> text
  in check (name ^ ": " ^ quote got) (String.isPrefix unprovided got) end;
val _ = refused_with "types written, a mark in a value, its symbol in another"
  ("concept_instance vi1: \"nat vc\" where " ^ marked_value ^ " vop = \"\<lambda>x y. x \<circledast> y\" " ^
   "for K :: \"nat vm\" by -");
val _ = refused_with "no type written, a mark in a value, its symbol in another"
  ("concept_instance vi2: vc where " ^ marked_value ^ " vop = \"\<lambda>x y. x \<circledast> y\" for K by -");
val _ = refused_with "no type written, a mark in a value, its symbol in a condition"
  ("concept_instance vi3: vc where " ^ marked_value ^ " vop = \"vm.vmul K\" " ^
   "if c: \"a \<circledast> a = a\" for K a by -");
val _ = refused_with "no type written, a mark in a value, its symbol in the proof"
  ("concept_instance vi4: vc where " ^ marked_value ^ " vop = \"vm.vmul K\" for K " ^
   "proof - have \"a \<circledast> a = a \<circledast> a\" by (rule refl) qed");
val _ = refused_with "a mark in a value, its symbol in the structure of a mark in a condition"
  ("concept_instance vi8: vc where " ^ marked_value ^ " vop = \"vm.vmul K\" " ^
   "if c: \"vm (F (a \<circledast> a)) \<lbrakk>structure\<rbrakk>\" for K F a by -");
val _ = check "a mark in a value and its symbol in the same value"
  (complaint \<^theory>
    ("concept_instance vi5: vc where velems = \"{x. vm K \<lbrakk>structure\<rbrakk> \<and> x \<circledast> x \<in> vcar}\" " ^
     "vop = \"vm.vmul K\" for K by -") = "no error");
\<close>

concept_instance vi6: vc
  where velems = "{x. vm L \<lbrakk>structure\<rbrakk> \<and> x \<circledast> x \<in> vcar}" (transparent)  vop = "\<lambda>x y. x \<circledast> y" (transparent)
  if k: "vm K" (structure)
  for K L :: "'a vm"
  by -

lemma "concept (vi6 K L) \<Longrightarrow> vc.velems (vi6 K L) = {x. vm L \<and> vm.vmul L x x \<in> vm.vcar L}"
  by simp
lemma "concept (vi6 K L) \<Longrightarrow> vc.vop (vi6 K L) = vm.vmul K"
  by simp

text \<open>The command's bracket comes before a value's own mark.\<close>

concept_instance vi7: vc
  where (structure "K" :: "_ vm")
    velems = "{x. vm L \<lbrakk>structure\<rbrakk> \<and> x \<circledast> x \<in> vcar}" (transparent)  vop = "vm.vmul L" (transparent)
  for K L :: "'a vm"
  by -

text \<open>Without the type of K and L the two marks say nothing of which of them is meant.\<close>

ML \<open>
fun ambiguous name text =
  let val got = complaint \<^theory> text
  in check (name ^ ": " ^ quote got) (String.isSubstring "Ambiguous notation \"\<circledast>\"" got) end;
val own_value = "velems = \"{x. vm L \<lbrakk>structure\<rbrakk> \<and> x \<circledast> x \<in> vcar}\" ";
val _ = ambiguous "no type written, a mark in a value and one in a condition"
  ("concept_instance vi9: vc where " ^ own_value ^ "vop = \"vm.vmul K\" if k: \"vm K\" (structure) " ^
   "for K L by -");
val _ = ambiguous "no type written, a mark in a value and one in the bracket"
  ("concept_instance vi10: vc where (structure \"K\" :: \"_ vm\") " ^ own_value ^ "vop = \"vm.vmul L\" " ^
   "for K L by -");
\<close>

lemma "concept (vi7 K L) \<Longrightarrow> vc.velems (vi7 K L) = {x. vm L \<and> vm.vmul K x x \<in> vm.vcar K}"
  by simp

text \<open>The command's bracket comes before a condition's own mark too, in the condition the instance
  keeps.\<close>

concept_instance vi11: vc
  where (structure "K" :: "nat vm") velems = "vm.vcar K" (transparent)  vop = "vm.vmul K" (transparent)
  if l: "vm L" (structure) and c: "a \<circledast> a = a"
  for K L :: "nat vm" and a :: nat
  by -

lemma "vc (vi11 K L a) \<longleftrightarrow> vm L \<and> vm.vmul K a a = a"
  by (rule vi11)

section \<open>A proposition whose head is written with its structure (5.10)\<close>

text \<open>It reads as the one written as a concept fact; so does a mark after it, by the type of the
  structure, by a structure in scope, and where the type is not known.\<close>

ML \<open>
(*s reads as t in ctxt; a failed check shows what s gives*)
fun reads_like ctxt name s t =
  let
    val got =
      (case Exn.result (Syntax.read_prop ctxt) s of
        Exn.Res u =>
          if u aconv Syntax.read_prop ctxt t then NONE
          else SOME (Syntax.string_of_term (Config.put show_types true ctxt) u)
      | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn)));
  in check (name ^ ", got:\n" ^ the_default "" got) (is_none got) end;
\<close>

context fixes G :: "'a group" begin
ML \<open>
val ctxt = \<^context>;
fun same name s t = check name (Syntax.read_prop ctxt s aconv Syntax.read_prop ctxt t);
val _ = same "the proposition" "sub\<^bsub>G\<^esub> K" "group (group.sub G K)";
val _ = same "the proposition, the structure says its concept" "sub\<^bsub>group G\<^esub> K"
  "group (group.sub G K)";
val _ = same "the proposition, on an implicit structure whose type is not known"
  "group P \<lbrakk>structure\<rbrakk> \<Longrightarrow> sub\<^bsub>P\<^esub> K" "group P \<Longrightarrow> group (group.sub P K)";
val _ = same "the proposition, the type of the structure not known" "sub\<^bsub>U\<^esub> K" "group (group.sub U K)";
val _ = same "a mark after it" "sub\<^bsub>G\<^esub> K \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y"
  "group (group.sub G K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y";
val _ = same "the structure says its concept" "sub\<^bsub>group G\<^esub> K \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y"
  "group (group.sub G K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y";
val _ = same "nested" "sub\<^bsub>sub\<^bsub>G\<^esub> K\<^esub> L \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y"
  "group (group.sub (group.sub G K) L) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y";
val _ = same "on an implicit structure"
  "group (P::'a group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> sub\<^bsub>P\<^esub> K \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y"
  "group (P::'a group) \<Longrightarrow> group (group.sub P K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y";
val _ = same "the head of a structure term, no proposition" "carrier\<^bsub>sub\<^bsub>G\<^esub> K\<^esub> = {}"
  "carrier\<^bsub>group.sub G K\<^esub> = {}";
(*a message about something inside e quotes e as written*)
val _ = check "R3 inside the structure term"
  (message (fn () => Syntax.read_prop ctxt
      "sub\<^bsub>G\<^esub> (F carrier) \<lbrakk>structure\<rbrakk> \<Longrightarrow> group H \<lbrakk>structure\<rbrakk> \<Longrightarrow> True") =
    SOME (cat_lines
     ["The name \"carrier\" cannot be resolved inside \"sub\<^bsub>G\<^esub> (F carrier)\"",
      "Please write its structure: \"carrier\<^bsub>H\<^esub>\"; or if \"carrier\" is meant as a variable, please fix it first"]));
(*a type written around e or on its head constrains the instance's own type (5.10)*)
val _ = reads_like ctxt "a type written around it"
  "(sub\<^bsub>G\<^esub> K :: 'a group) \<Longrightarrow> True" "group (group.sub G K) \<Longrightarrow> True";
val _ = reads_like ctxt "a type written on its head"
  "(sub\<^bsub>G\<^esub> :: 'a set \<Rightarrow> 'a group) K \<Longrightarrow> True" "group (group.sub G K) \<Longrightarrow> True";
(*a type that the instance does not have: Isabelle's type error*)
val typed_bool =
  the_default "(none)" (message (fn () =>
    Syntax.read_prop ctxt "(sub\<^bsub>G\<^esub> K :: bool) \<Longrightarrow> True"));
val _ =
  check ("another type written around it, no mark: Isabelle's type error, got:\n" ^ typed_bool)
    (String.isPrefix "Type unification failed: Clash of types \"_ group\" and \"bool\"" typed_bool);
(*a mark after it: the mark looks at the head alone, the type stays inside C e*)
val _ = reads_like ctxt "a type written around it, a mark after it"
  "(sub\<^bsub>G\<^esub> K :: 'a group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y"
  "group (group.sub G K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y";
val _ = reads_like ctxt "a type written on its head, a mark after it"
  "(sub\<^bsub>G\<^esub> :: 'a set \<Rightarrow> 'a group) K \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y"
  "group (group.sub G K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y";
val typed_variable =
  the_default "(none)" (message (fn () =>
    Syntax.read_prop ctxt "(G :: 'a group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"));
val _ =
  check ("a variable with a type, a mark after it: no concept fact, got:\n" ^ typed_variable)
    (typed_variable = "The term \"G::'a group\" marked as an implicit structure must be a concept fact");
(*below a connective, as at the whole statement (5.10)*)
val _ = reads_like ctxt "a type written around it, a mark after it, below a connective"
  "(sub\<^bsub>G\<^esub> K :: 'a group) \<lbrakk>structure\<rbrakk> \<and> True"
  "group (group.sub G K) \<and> True";
val other_type =
  the_default "(none)" (message (fn () =>
    Syntax.read_prop ctxt "(sub\<^bsub>G\<^esub> K :: bool) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"));
val other_type_inside =
  the_default "(none)" (message (fn () =>
    Syntax.read_prop ctxt "group (sub\<^bsub>G\<^esub> K :: bool) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"));
val _ =
  check ("another type written around it, a mark after it: the error of C e written out, got:\n" ^
      other_type ^ "\nwritten out:\n" ^ other_type_inside)
    (other_type <> "(none)" andalso other_type = other_type_inside);
val _ = same "a type written inside C e" "group (sub\<^bsub>G\<^esub> K :: 'a group)" "group (group.sub G K)";
val _ = check "a candidate from the mark, with its source"
  (message (fn () => Syntax.read_prop ctxt "sub\<^bsub>G\<^esub> K \<lbrakk>structure\<rbrakk> \<Longrightarrow> inv x = y") =
    SOME (cat_lines
     ["Ambiguous name \"inv\"",
      "Candidates:",
      "  group.inv (group.sub G K)  : 'a \<Rightarrow> 'a                    (from \"Instance_Test.group (sub\<^bsub>G\<^esub> K)\")",
      "  Hilbert_Choice.inv         : (?'a \<Rightarrow> ?'b) \<Rightarrow> ?'b \<Rightarrow> ?'a    (without a structure)",
      "Please annotate \"inv\" with its type"]));
\<close>
end

context group begin
ML \<open>
val _ = check "in the block, the proposition with its structure"
  (Syntax.read_prop \<^context> "sub\<^bsub>\<S>\<^esub> K" aconv Syntax.read_prop \<^context> "group (group.sub \<S> K)");
\<close>
end

text \<open>The same with the long name written: the head alone says the concept.\<close>

concept_instance dcm: cmon
  where carrier = "UNIV :: nat set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

inductive lnb :: "'a group \<Rightarrow> 'a set \<Rightarrow> bool" where (structure "G" :: "'a group")
  "group.sub G K \<Longrightarrow> lnb G K"

context fixes G :: "'a group" begin
ML \<open>
val ctxt = \<^context>;
fun same name s t = check name (Syntax.read_prop ctxt s aconv Syntax.read_prop ctxt t);
val _ = check "in a clause, with the command's bracket around it"
  (Thm.prop_of @{thm lnb.intros} aconv
    Logic.varify_global (Syntax.read_prop ctxt "group (group.sub G K) \<Longrightarrow> lnb G K"));
val _ = same "the long name of an instance" "group.sub G K" "group (group.sub G K)";
val _ = same "under binders and premises" "\<And>K. group.sub G K \<Longrightarrow> group.sub G (f K)"
  "\<And>K. group (group.sub G K) \<Longrightarrow> group (group.sub G (f K))";
val _ = same "a type written on it" "(group.sub G K :: 'a group)" "group (group.sub G K)";
val _ = same "a type written on it, a mark after it"
  "(group.sub G K :: 'a group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"
  "group (group.sub G K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True";
val _ = same "a type written on its head" "(group.sub G :: 'a set \<Rightarrow> 'a group) K"
  "group (group.sub G K)";
val _ = same "the long name of a view" "group.monoid G" "monoid (group.monoid G)";
val _ = same "a mark after it" "group.sub G K \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y"
  "group (group.sub G K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y";
val _ = same "an annotation around it" "group.sub G K \<lbrakk>structure: group G\<rbrakk>" "group (group.sub G K)";
val _ = same "the concept of the declaration, not of the type" "dcm" "cmon dcm";
val _ = check "not applied to all its arguments: no concept fact"
  (message (fn () => Syntax.read_prop ctxt "group.sub G \<lbrakk>structure\<rbrakk> \<Longrightarrow> True") =
    SOME "The term \"group.sub G\" marked as an implicit structure must be a concept fact");
(*below a connective, a position that asks bool (5.10)*)
val _ = same "below a connective" "group.sub G K \<and> True" "group (group.sub G K) \<and> True";
val _ = same "below a quantifier, under a mark"
  "\<forall>K. group.sub G K \<lbrakk>structure\<rbrakk> \<longrightarrow> True"
  "\<forall>K. group (group.sub G K) \<longrightarrow> True";
val _ = check "an operand of = stays a structure"
  (case HOLogic.dest_Trueprop (Syntax.read_prop ctxt "group.sub G K = group.sub G L") of
    Const (\<^const_name>\<open>HOL.eq\<close>, _) $ (Const (c, _) $ _ $ _) $ _ =>
      c = \<^const_name>\<open>group.sub\<close>
  | _ => false);
\<close>
lemma "group.sub G K \<Longrightarrow> True" by simp
end

lemma long: fixes G :: "'a group" assumes k: "group.sub G K" (structure) shows "twice (x::'a) = twice x"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "an assumption with its long name is the concept fact"
      (Thm.prop_of @{thm k} aconv Syntax.read_prop ctxt "group (group.sub G K)");
  \<close>
  show ?thesis by (rule refl)
qed

lemma fixes G :: "'a group" assumes k: "(sub\<^bsub>G\<^esub> K :: 'a group)" (structure)
  shows "twice (x::'a) = twice x"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check ("an assumption with its head written with its structure and a type around it " ^
        "is the concept fact, got: " ^ Syntax.string_of_term ctxt (Thm.prop_of @{thm k}))
      (Thm.prop_of @{thm k} aconv Syntax.read_prop ctxt "group (group.sub G K)");
  \<close>
  show ?thesis by (rule refl)
qed

lemma fixes G :: "'a group" assumes k: "(sub\<^bsub>G\<^esub> K :: 'a group)" shows "True"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check ("the same without a mark is the concept fact, got: " ^
        Syntax.string_of_term ctxt (Thm.prop_of @{thm k}))
      (Thm.prop_of @{thm k} aconv Syntax.read_prop ctxt "group (group.sub G K)");
  \<close>
  show ?thesis by (rule TrueI)
qed

text \<open>a constant of the same name is a candidate too, and no concept fact\<close>

concept_instance (in group) quotient: group
  where carrier = "monoid.carrier (group.monoid \<S>)" (transparent)
    mult = "monoid.mult (group.monoid \<S>)" (transparent)
    one = "monoid.one (group.monoid \<S>)" (transparent)
    inv = "group.inv \<S>" (transparent)
  for N :: "'a set"
  by (simp_all add: group.l_inv[OF group_axiom] group.inv_closed[OF group_axiom]
    monoid.closed[OF group.monoid[OF group_axiom]] monoid.assoc[OF group.monoid[OF group_axiom]]
    group.monoid[OF group_axiom])

context group begin
ML \<open>
val ctxt = \<^context>;
val _ = check "a mark after a name that Isabelle has a constant of"
  (Syntax.read_prop ctxt "quotient (N::'a set) \<lbrakk>structure\<rbrakk> \<Longrightarrow> mult (x::'a) y = y" aconv
    Syntax.read_prop ctxt "group (group.quotient \<S> (N::'a set)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> mult (x::'a) y = y");
(*in a written structure only what reading puts in on the spot (5.3 (d), 8.4): quotient has two
  candidates here, so in the subscript it is written with its structure*)
val _ = prints ctxt "carrier\<^bsub>quotient\<^bsub>\<S>\<^esub> N\<^esub>"
  (Syntax.read_term ctxt "monoid.carrier (group.monoid (group.quotient \<S> (N::'a set)))");
\<close>
end

ML \<open>
val got =
  (case Exn.result (Syntax.read_prop \<^context>) "sub\<^bsub>(m :: 'a monoid)\<^esub> K \<lbrakk>structure\<rbrakk> \<Longrightarrow> True" of
    Exn.Exn exn => Protocol_Message.clean_output (Runtime.exn_message exn)
  | Exn.Res _ => "no error");
val _ = check ("a mark after a head that its structure does not provide: the error of the head, got: " ^ got)
  (String.isPrefix "The name \"sub\<^bsub>" got andalso
    String.isSubstring "cannot be resolved: no concept with the type \"'a monoid\"" got);
val _ = check "the type of the structure not known"
  (Syntax.read_prop \<^context> "sub\<^bsub>U\<^esub> (K::'a set) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y" aconv
    Syntax.read_prop \<^context> "group (group.sub U (K::'a set)) \<lbrakk>structure\<rbrakk> \<Longrightarrow> twice (x::'a) = y");
\<close>

text \<open>At the whole of a proposition a candidate is wrapped in its concept (6.11), applied to
  variables with plain names, named apart from its own: a variable of a proof named like one of
  them, \<open>fix x0\<close>, stays in the structure of a line of the message, whose binder is then
  \<open>x0a\<close> (audit N5).  A line to be copied reads back (12.1).\<close>

ML \<open>
val ([_, _, _], ctxt) =
  Proof_Context.add_fixes
    [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a group\<close>, NoSyn), (\<^binding>\<open>x0\<close>, SOME \<^typ>\<open>'a set\<close>, NoSyn),
     (\<^binding>\<open>G2\<close>, SOME \<^typ>\<open>'b group\<close>, NoSyn)]
    (Variable.set_body true \<^context>);
val two_marks =
  the_default "(none)" (message (fn () => Syntax.read_prop ctxt
    "group (group.sub G x0) \<lbrakk>structure\<rbrakk> \<Longrightarrow> group G2 \<lbrakk>structure\<rbrakk> \<Longrightarrow> sub K"));
val _ =
  check ("a variable of the proof named like an operand of a wrapped candidate, got:\n" ^ two_marks)
    (two_marks = cat_lines
      ["Ambiguous name \"sub\"",
       "Candidates:",
       "  \<lambda>x0a. Instance_Test.group (group.sub (group.sub G x0) x0a)  : 'a set \<Rightarrow> bool    (from \"Instance_Test.group (sub\<^bsub>G\<^esub> x0)\")",
       "  \<lambda>x0. Instance_Test.group (group.sub G2 x0)                  : 'b set \<Rightarrow> bool    (from \"Instance_Test.group G2\")",
       "Please annotate the operand with its type"]);
\<close>

text \<open>The last line of a name with a wrapped candidate is that of a symbol: its lines show the
  type of the whole proposition, which on the name is Isabelle's type error; a type on the
  operand reads (12.2), and so does the instance's own type on the name (5.10).  Not at the whole
  of a proposition the name keeps its own last line, which there can be followed.\<close>

ML \<open>
val two = "group (group.sub G x0) \<lbrakk>structure\<rbrakk> \<Longrightarrow> group G2 \<lbrakk>structure\<rbrakk> \<Longrightarrow> ";
fun reads_as s t = Syntax.read_prop ctxt (two ^ s) aconv Syntax.read_prop ctxt (two ^ t);
fun type_clash T s =
  (case message (fn () => Syntax.read_prop ctxt (two ^ s)) of
    SOME msg => String.isPrefix ("Type unification failed: Clash of types \"_ " ^ T ^ "\" and \"bool\"") msg
  | NONE => false);
val _ = check "the last line followed: a type on the operand"
  (reads_as "sub (K :: 'b set)" "Instance_Test.group (group.sub G2 (K :: 'b set))" andalso
   reads_as "sub (K :: 'a set)" "Instance_Test.group (group.sub (group.sub G x0) (K :: 'a set))");
val _ = check "a type on the name, the type of the line: Isabelle's type error"
  (type_clash "group" "(sub :: 'b set \<Rightarrow> bool) K");
val _ = reads_like ctxt "a type on the name, the type of an instance"
  (two ^ "(sub :: 'b set \<Rightarrow> 'b group) K") (two ^ "Instance_Test.group (group.sub G2 K)");
val _ = reads_like ctxt "a type on the name, the type of the other instance"
  (two ^ "(sub :: 'a set \<Rightarrow> 'a group) K")
  (two ^ "Instance_Test.group (group.sub (group.sub G x0) K)");
val not_whole = the_default "(none)" (message (fn () => Syntax.read_prop ctxt (two ^ "P (sub K)")));
val _ =
  check ("not at the whole of a proposition, got:\n" ^ not_whole)
    (not_whole = cat_lines
      ["Ambiguous name \"sub\"",
       "Candidates:",
       "  group.sub (group.sub G x0)  : 'a set \<Rightarrow> 'a group    (from \"Instance_Test.group (sub\<^bsub>G\<^esub> x0)\")",
       "  group.sub G2                : 'b set \<Rightarrow> 'b group    (from \"Instance_Test.group G2\")",
       "Please annotate \"sub\" with its type"]);
val _ = check "there a type on the name reads"
  (reads_as "P ((sub :: 'b set \<Rightarrow> 'b group) K)" "P (group.sub G2 K)");
\<close>

ML \<open>
val ctxt = \<^context>;
val marks = "group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> group G2 \<lbrakk>structure\<rbrakk> \<Longrightarrow> ";
val to_copy =
  the_default "(none)" (message (fn () => Syntax.read_prop ctxt (marks ^ "sub (K::'a set)")));
val _ =
  check ("wrapped candidates in lines to be copied, got:\n" ^ to_copy)
    (to_copy = cat_lines
      ["Ambiguous name \"sub\"",
       "Candidates:",
       "  \<lambda>x0. Instance_Test.group (group.sub G x0)   : 'a set \<Rightarrow> bool    (from \"Instance_Test.group G\", if G :: 'a group)",
       "  \<lambda>x0. Instance_Test.group (group.sub G2 x0)  : 'a set \<Rightarrow> bool    (from \"Instance_Test.group G2\", if G2 :: 'a group)",
       "Please write one of the above terms"]);
(*each line, written in place of sub, reads as its candidate*)
fun copied line expected =
  let val t = Envir.beta_norm (Syntax.read_prop ctxt (marks ^ "(" ^ line ^ ") (K::'a set)")) in
    check ("the line " ^ quote line ^ " reads back, got:\n" ^ Syntax.string_of_term ctxt t)
      (t aconv Syntax.read_prop ctxt (marks ^ expected))
  end;
val _ = copied "\<lambda>x0. Instance_Test.group (group.sub G x0)"
  "Instance_Test.group (group.sub G (K::'a set))";
val _ = copied "\<lambda>x0. Instance_Test.group (group.sub G2 x0)"
  "Instance_Test.group (group.sub G2 (K::'a set))";
(*G and G2 of two types: after a mark the last line, a type on the name, followed on e*)
val ([_, _], typed) =
  Proof_Context.add_fixes
    [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a group\<close>, NoSyn), (\<^binding>\<open>G2\<close>, SOME \<^typ>\<open>'b group\<close>, NoSyn)]
    (Variable.set_body true ctxt);
val _ = reads_like typed "the last line after a mark followed on e"
  (marks ^ "(sub :: 'b set \<Rightarrow> 'b group) K \<lbrakk>structure\<rbrakk> \<Longrightarrow> True")
  (marks ^ "Instance_Test.group (group.sub G2 K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True");
\<close>

text \<open>A wrapped candidate beside one that is not takes the same last line.  Two wrapped
  candidates are told apart by the types of the structures they give, as in the \<open>C e\<close> written
  out: where those differ and the operands do not tell them apart, an ambiguity, not the earlier
  mark (5.10).\<close>

concept 'a wp1 = wp1_c :: "'a set" + assumes wp1_triv: "True"
concept_instance (in wp1) wsub: wp1 where wp1_c = "H" (transparent) for H :: "'a set" by -
concept_instance (in wp1) wfull: wp1 where wp1_c = "UNIV" (transparent) by -
concept_instance (in wp1) wsame: wp1 where wp1_c = "wp1.wp1_c \<S>" (transparent) by -
concept_instance (in wp1) wnat: wp1
  where wp1_c = "if n = 0 then wp1.wp1_c \<S> else {}" (transparent) for n :: nat by -
concept_instance (in wp1) wtwo: wp1
  where wp1_c = "if n = m then wp1.wp1_c \<S> else {}" (transparent) for n m :: nat by -
concept 'a wp2 = wsub :: "'a list \<Rightarrow> bool" + assumes wp2_triv: "True"
concept 'a wp3 = wp3_c :: "'a set" + wsame :: bool + assumes wp3_triv: "True"
concept 'a wp4 = wp4_c :: "'a set" + assumes wp4_triv: "True"
concept_instance (in wp4) wsame: wp1 where wp1_c = "UNIV" (transparent) by -
concept_instance (in wp1) wany: wp1
  where wp1_c = "if x = x then wp1.wp1_c \<S> else {}" (transparent) for x :: 'd by -
concept 'a wp5 = wp5_c :: "'a set" + wany :: "nat \<Rightarrow> bool" + assumes wp5_triv: "True"

ML \<open>
val ctxt0 = \<^context>;
val ([_, _, _, _, _, _, _], ctxt) =
  Proof_Context.add_fixes
    [(\<^binding>\<open>A\<close>, SOME \<^typ>\<open>'a wp1\<close>, NoSyn), (\<^binding>\<open>A2\<close>, SOME \<^typ>\<open>'b wp1\<close>, NoSyn),
     (\<^binding>\<open>A3\<close>, SOME \<^typ>\<open>'a wp1\<close>, NoSyn), (\<^binding>\<open>B\<close>, SOME \<^typ>\<open>'b wp2\<close>, NoSyn),
     (\<^binding>\<open>C\<close>, SOME \<^typ>\<open>'c wp3\<close>, NoSyn), (\<^binding>\<open>D\<close>, SOME \<^typ>\<open>'a wp4\<close>, NoSyn),
     (\<^binding>\<open>E\<close>, SOME \<^typ>\<open>'c wp5\<close>, NoSyn)]
    (Variable.set_body true \<^context>);
fun marked ms = implode (map (fn m => m ^ " \<lbrakk>structure\<rbrakk> \<Longrightarrow> ") ms);
fun said s = the_default "(none)" (message (fn () => Syntax.read_prop ctxt s));
fun same ms s t = Syntax.read_prop ctxt (marked ms ^ s) aconv Syntax.read_prop ctxt (marked ms ^ t);
val beside = said (marked ["wp1 A", "wp2 B"] ^ "wsub K");
val _ =
  check ("a wrapped candidate beside one that is not, got:\n" ^ beside)
    (beside = cat_lines
      ["Ambiguous name \"wsub\"",
       "Candidates:",
       "  \<lambda>x0. wp1 (wp1.wsub A x0)  : 'a set \<Rightarrow> bool     (from \"wp1 A\")",
       "  wp2.wsub B                : 'b list \<Rightarrow> bool    (from \"wp2 B\")",
       "Please annotate the operand with its type"]);
val _ = check "there the operand annotated"
  (same ["wp1 A", "wp2 B"] "wsub (K :: 'b list)" "wp2.wsub B K" andalso
   same ["wp1 A", "wp2 B"] "wsub (K :: 'a set)" "wp1 (wp1.wsub A K)");
fun apart_rows name rows = cat_lines
  (("Ambiguous name " ^ quote name) :: "Candidates:" :: rows @ ["Please write one of the above terms"]);
val apart = said (marked ["wp1 A", "wp1 A2"] ^ "wsame");
val _ =
  check ("two wrapped candidates whose structures differ in type, got:\n" ^ apart)
    (apart = apart_rows "wsame"
      ["  wp1 (wp1.wsame A)   : bool    (from \"wp1 A\")",
       "  wp1 (wp1.wsame A2)  : bool    (from \"wp1 A2\")"]);
val _ = check "the marks in the other order: the rows in that order"
  (said (marked ["wp1 A2", "wp1 A"] ^ "wsame") = apart_rows "wsame"
    ["  wp1 (wp1.wsame A2)  : bool    (from \"wp1 A2\")",
     "  wp1 (wp1.wsame A)   : bool    (from \"wp1 A\")"]);
val _ = check "the structure written"
  (same ["wp1 A", "wp1 A2"] "wsame\<^bsub>A2\<^esub>" "wp1 (wp1.wsame A2)");
val with_operand = said (marked ["wp1 A", "wp1 A2"] ^ "wnat n");
val _ =
  check ("an operand whose type does not tell them apart, got:\n" ^ with_operand)
    (with_operand = apart_rows "wnat"
      ["  \<lambda>x0. wp1 (wp1.wnat A x0)   : nat \<Rightarrow> bool    (from \"wp1 A\")",
       "  \<lambda>x0. wp1 (wp1.wnat A2 x0)  : nat \<Rightarrow> bool    (from \"wp1 A2\")"]);
val _ = check "a line copied"
  (same ["wp1 A", "wp1 A2"] "(\<lambda>x0. wp1 (wp1.wnat A2 x0)) n" "wp1 (wp1.wnat A2 n)");
(*each line shows the type that the occurrence has where it reads as its candidate*)
val beside_apart = said (marked ["wp1 A", "wp1 A2", "wp5 E"] ^ "wany y");
val _ =
  check ("a line that does not match the occurrence beside them, got:\n" ^ beside_apart)
    (beside_apart = apart_rows "wany"
      ["  \<lambda>x0. wp1 (wp1.wany A x0)   : ?'a \<Rightarrow> bool    (from \"wp1 A\")",
       "  \<lambda>x0. wp1 (wp1.wany A2 x0)  : ?'a \<Rightarrow> bool    (from \"wp1 A2\")",
       "  wp5.wany E                 : nat \<Rightarrow> bool    (from \"wp5 E\")"]);
val _ = check "that line copied"
  (same ["wp1 A", "wp1 A2", "wp5 E"] "wp5.wany E y" "wp5.wany E (y :: nat)");
val _ = check "the lines that match: the type of the occurrence"
  (said (marked ["wp1 A", "wp1 A2", "wp5 E"] ^ "wany (y :: int)") = apart_rows "wany"
    ["  \<lambda>x0. wp1 (wp1.wany A x0)   : int \<Rightarrow> bool    (from \"wp1 A\")",
     "  \<lambda>x0. wp1 (wp1.wany A2 x0)  : int \<Rightarrow> bool    (from \"wp1 A2\")"]);
(*the C e written out, a mark after e, and elsewhere: the ambiguity of the candidates unwrapped*)
val unwrapped = cat_lines
  ["Ambiguous name \"wsame\"",
   "Candidates:",
   "  wp1.wsame A   : 'a wp1    (from \"wp1 A\")",
   "  wp1.wsame A2  : 'b wp1    (from \"wp1 A2\")",
   "Please annotate \"wsame\" with its type"];
val _ = check "C e written out, a mark after e, not at the whole of a proposition"
  (forall (fn s => said (marked ["wp1 A", "wp1 A2"] ^ s) = unwrapped)
    ["wp1 wsame", "wsame \<lbrakk>structure\<rbrakk> \<Longrightarrow> True",
     "wp1 wsame \<lbrakk>structure\<rbrakk> \<Longrightarrow> True", "P wsame"]);
val _ = check "inside C e a type on the name reads"
  (same ["wp1 A", "wp1 A2"] "wp1 (wsame :: 'b wp1)" "wp1 (wp1.wsame A2)");
(*a type on e: the candidates that have it (5.10)*)
fun reads_after_two name s t =
  reads_like ctxt name (marked ["wp1 A", "wp1 A2"] ^ s) (marked ["wp1 A", "wp1 A2"] ^ t);
val _ = reads_after_two "a type on e" "(wsame :: 'b wp1)" "wp1 (wp1.wsame A2)";
val _ = reads_after_two "a type on e, the other structure's" "(wsame :: 'a wp1)" "wp1 (wp1.wsame A)";
val _ = reads_after_two "a type on the head, with an operand" "(wnat :: nat \<Rightarrow> 'b wp1) n"
  "wp1 (wp1.wnat A2 n)";
val _ =
  ["(wtwo :: nat \<Rightarrow> nat \<Rightarrow> 'b wp1) n m", "((wtwo n) :: nat \<Rightarrow> 'b wp1) m",
   "(wtwo n m :: 'b wp1)"]
  |> List.app (fn e => reads_after_two ("a type with two operands: " ^ e) e "wp1 (wp1.wtwo A2 n m)");
val _ =
  check "a type on e that both candidates have: the ambiguity of wsame"
    (said (marked ["wp1 A", "wp1 A2"] ^ "(wsame :: _ wp1)") = apart_rows "wsame"
      ["  wp1 (wp1.wsame A)   : bool    (from \"wp1 A\")",
       "  wp1 (wp1.wsame A2)  : bool    (from \"wp1 A2\")"]);
val _ = check "a type on e that no candidate has: Isabelle's type error"
  (String.isPrefix "Type unification failed: Clash of types \"_ wp1\" and \"bool\""
    (said (marked ["wp1 A", "wp1 A2"] ^ "(wsame :: 'c wp1)")));
(*below a connective, as at the whole statement (5.10)*)
val _ = reads_like ctxt "a type on e below a connective"
  (marked ["wp1 A", "wp1 A2"] ^ "(wsame :: 'b wp1) \<and> True")
  (marked ["wp1 A", "wp1 A2"] ^ "wp1 (wp1.wsame A2) \<and> True");
(*a mark after e: the last line of the ambiguity followed on e reads as C e*)
val _ = reads_like ctxt "the last line after a mark followed on e"
  (marked ["wp1 A", "wp1 A2"] ^ "(wsame :: 'b wp1) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True")
  (marked ["wp1 A", "wp1 A2"] ^ "wp1 (wp1.wsame A2) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True");
val _ = reads_like ctxt "the same with an operand"
  (marked ["wp1 A", "wp1 A2"] ^ "(wnat :: nat \<Rightarrow> 'b wp1) n \<lbrakk>structure\<rbrakk> \<Longrightarrow> True")
  (marked ["wp1 A", "wp1 A2"] ^ "wp1 (wp1.wnat A2 n) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True");
(*two operands, the type on the head with none or one of them*)
val _ =
  ["(wtwo :: nat \<Rightarrow> nat \<Rightarrow> 'b wp1) n m", "((wtwo n) :: nat \<Rightarrow> 'b wp1) m"]
  |> List.app (fn e =>
    reads_like ctxt ("the same with two operands: " ^ e)
      (marked ["wp1 A", "wp1 A2"] ^ e ^ " \<lbrakk>structure\<rbrakk> \<Longrightarrow> True")
      (marked ["wp1 A", "wp1 A2"] ^ "wp1 (wp1.wtwo A2 n m) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"));
(*the earlier mark where its entry matches the type of the structure that the later one gives*)
val _ = check "an earlier candidate whose structure is more general: the earlier mark"
  (same ["wp4 D", "wp1 A2"] "wsame" "wp1 (wp4.wsame D)");
val _ = check "the more general one later: the ambiguity"
  (said (marked ["wp1 A2", "wp4 D"] ^ "wsame") = apart_rows "wsame"
    ["  wp1 (wp1.wsame A2)  : bool    (from \"wp1 A2\")",
     "  wp1 (wp4.wsame D)   : bool    (from \"wp4 D\")"]);
(*structures not declared: types not written are not the same*)
val _ = check "structures not declared: the ambiguity"
  (the_default "(none)" (message (fn () =>
    Syntax.read_prop ctxt0 (marked ["wp1 A", "wp1 A2"] ^ "wsame"))) = apart_rows "wsame"
    ["  wp1 (wp1.wsame A)   : bool    (from \"wp1 A\")",
     "  wp1 (wp1.wsame A2)  : bool    (from \"wp1 A2\")"]);
val _ = check "structures not declared, written at the same type: the earlier mark"
  (Syntax.read_prop ctxt0 (marked ["wp1 (A :: 'a wp1)", "wp1 (A2 :: 'a wp1)"] ^ "wsame") aconv
    Syntax.read_prop ctxt0 (marked ["wp1 (A :: 'a wp1)", "wp1 (A2 :: 'a wp1)"] ^ "wp1 (wp1.wsame A)"));
(*key coincidence (4.7): the later candidate is left out before examining*)
val _ = check "an instance whose type does not follow its structure's: the earlier mark"
  (same ["wp1 A", "wp1 A2"] "wfull" "wp1 (wp1.wfull A)" andalso
   same ["wp1 A2", "wp1 A"] "wfull" "wp1 (wp1.wfull A2)");
val _ = check "marks of the same type: the earlier mark"
  (same ["wp1 A", "wp1 A3"] "wsame" "wp1 (wp1.wsame A)" andalso
   same ["wp1 A3", "wp1 A"] "wsame" "wp1 (wp1.wsame A3)");
(*a wrapped candidate and one that is not: the order of 5.6*)
val _ = check "a wrapped candidate beside a proposition not wrapped: the earlier one"
  (same ["wp1 A", "wp3 C"] "wsame" "wp1 (wp1.wsame A)" andalso
   same ["wp3 C", "wp1 A"] "wsame" "wp3.wsame C");
\<close>

text \<open>The same with an operand: a wrapped instance against a field of type \<open>bool\<close> with the
  operand type of the instance, the earlier mark's (5.6); Isabelle's constant of that type comes
  last.  Where the structures differ in type the types tell them apart (5.10).\<close>

concept 'a wp6 = wp6_c :: "'a set" + wsub :: "'a set \<Rightarrow> bool" + assumes wp6_triv: "True"
definition wtst :: "'a set \<Rightarrow> bool" where "wtst X = (X = {})"
concept_instance (in wp1) wtst: wp1 where wp1_c = "H" (transparent) for H :: "'a set" by -

ML \<open>
val ([_, _, _], ctxt) =
  Proof_Context.add_fixes
    [(\<^binding>\<open>A\<close>, SOME \<^typ>\<open>'a wp1\<close>, NoSyn), (\<^binding>\<open>F\<close>, SOME \<^typ>\<open>'a wp6\<close>, NoSyn),
     (\<^binding>\<open>F2\<close>, SOME \<^typ>\<open>'b wp6\<close>, NoSyn)]
    (Variable.set_body true \<^context>);
fun said s = the_default "(none)" (message (fn () => Syntax.read_prop ctxt s));
fun reads_after ms s t = reads_like ctxt (s ^ " after " ^ commas ms) (marked ms ^ s) (marked ms ^ t);
val _ = reads_after ["wp1 A", "wp6 F"] "wsub K" "wp1 (wp1.wsub A K)";
val _ = reads_after ["wp6 F", "wp1 A"] "wsub K" "wp6.wsub F K";
val _ = reads_after ["wp1 A", "wp6 F"] "wsub\<^bsub>F\<^esub> K" "wp6.wsub F K";
val _ = reads_after ["wp6 F", "wp1 A"] "wsub\<^bsub>A\<^esub> K" "wp1 (wp1.wsub A K)";
val by_type = said (marked ["wp1 A", "wp6 F2"] ^ "wsub K");
val _ =
  check ("a wrapped candidate against a field, the structures of two types, got:\n" ^ by_type)
    (by_type = cat_lines
      ["Ambiguous name \"wsub\"",
       "Candidates:",
       "  \<lambda>x0. wp1 (wp1.wsub A x0)  : 'a set \<Rightarrow> bool    (from \"wp1 A\")",
       "  wp6.wsub F2               : 'b set \<Rightarrow> bool    (from \"wp6 F2\")",
       "Please annotate the operand with its type"]);
val _ = reads_after ["wp1 A", "wp6 F2"] "wsub (K :: 'b set)" "wp6.wsub F2 K";
val _ = reads_after ["wp1 A", "wp6 F2"] "wsub (K :: 'a set)" "wp1 (wp1.wsub A K)";
(*Isabelle's constant: last; at the instance's type, written with the \<emptyset> index or its long name*)
val _ = reads_after ["wp1 A"] "wtst (K :: 'a set)" "wp1 (wp1.wtst A K)";
val constant = said (marked ["wp1 A"] ^ "wtst K");
val _ =
  check ("a wrapped candidate against Isabelle's constant, got:\n" ^ constant)
    (constant = cat_lines
      ["Ambiguous name \"wtst\"",
       "Candidates:",
       "  \<lambda>x0. wp1 (wp1.wtst A x0)  : 'a set \<Rightarrow> bool     (from \"wp1 A\")",
       "  Instance_Test.wtst        : ?'a set \<Rightarrow> bool    (without a structure)",
       "Please annotate the operand with its type"]);
fun the_constant s T =
  reads_like ctxt (s ^ " after wp1 A: Isabelle's constant") (marked ["wp1 A"] ^ s)
    ("wp1 A \<Longrightarrow> Instance_Test.wtst (K :: " ^ T ^ ")");
val _ = the_constant "wtst (K :: 'b set)" "'b set";
val _ = the_constant "wtst\<^sub>\<emptyset> (K :: 'a set)" "'a set";
val _ = the_constant "Instance_Test.wtst (K :: 'a set)" "'a set";
(*below a connective, as at the whole statement: the earlier mark's (5.10, section 14 item 115)*)
val _ = reads_after ["wp1 A", "wp6 F"] "wsub K \<and> True" "wp1 (wp1.wsub A K) \<and> True";
val _ = reads_after ["wp6 F", "wp1 A"] "wsub K \<and> True" "wp6.wsub F K \<and> True";
val _ = reads_after ["wp1 A", "wp6 F"] "\<exists>L. wsub L \<and> True" "\<exists>L. wp1 (wp1.wsub A L) \<and> True";
val _ = reads_after ["wp1 A"] "wtst (K :: 'a set) \<and> True" "wp1 (wp1.wtst A K) \<and> True";
val _ = reads_after ["wp1 A"] "wtst (K :: 'b set) \<and> True" "Instance_Test.wtst (K :: 'b set) \<and> True";
(*a type on the name: the candidates that have it, in either order (5.10)*)
val _ = [["wp1 A", "wp6 F"], ["wp6 F", "wp1 A"]] |> List.app (fn ms =>
  (reads_after ms "(wsub :: 'a set \<Rightarrow> 'a wp1) K" "wp1 (wp1.wsub A K)";
   reads_after ms "(wsub :: 'a set \<Rightarrow> bool) K" "wp6.wsub F K"));
val _ = reads_after ["wp1 A"] "(wtst :: 'a set \<Rightarrow> 'a wp1) K" "wp1 (wp1.wtst A K)";
val _ = the_constant "(wtst :: 'a set \<Rightarrow> bool) K" "'a set";
(*printing at a position that asks bool asks what reading asks there (5.10, 8.1, 8.4): after A
  the bare form reads as A's instance, so the next form prints, at a whole statement, below a
  connective and below a quantifier alike; where the types tell them apart, the bare form; a
  premise asks bool too*)
fun under order = Proof_Context.read_bracket order ctxt;
val a_f = [("A", SOME "'a wp1"), ("F", SOME "'a wp6")];
val f_a = rev a_f;
val field = Syntax.read_prop ctxt "wp6.wsub F (K :: 'a set)";
val field_and = Syntax.read_prop ctxt "wp6.wsub F (K :: 'a set) \<and> True";
val _ = prints (under a_f) "wsub\<^bsub>F\<^esub> K" field;
val _ = prints (under f_a) "wsub K" field;
val _ = prints (under a_f) "wsub\<^bsub>F\<^esub> K \<and> True" field_and;
val _ = prints (under f_a) "wsub K \<and> True" field_and;
val field_ex = Syntax.read_prop ctxt "\<exists>L. wp6.wsub F (L :: 'a set) \<and> True";
val _ = prints (under a_f) "\<exists>L. wsub\<^bsub>F\<^esub> L \<and> True" field_ex;
val _ = prints (under f_a) "\<exists>L. wsub L \<and> True" field_ex;
(*equality of bool: an argument of = asks no bool, one of \<longleftrightarrow> does*)
val _ = reads_after ["wp1 A", "wp6 F"] "wsub K = True" "wp6.wsub F K = True";
val _ = reads_after ["wp1 A", "wp6 F"] "wsub K \<longleftrightarrow> True" "wp1 (wp1.wsub A K) \<longleftrightarrow> True";
(*printed: with = in the default print modes, the bare form; with \<longleftrightarrow> in the print mode iff,
  which contracts the abbreviation at uncheck stage 0, before zone D's stage 2 asks*)
val field_iff = Syntax.read_prop ctxt "wp6.wsub F (K :: 'a set) \<longleftrightarrow> True";
val _ = prints (under a_f) "wsub K = True" field_iff;
val _ = prints (under f_a) "wsub K = True" field_iff;
val _ = Print_Mode.with_modes ["iff"]
  (prints (under a_f) "wsub\<^bsub>F\<^esub> K \<longleftrightarrow> True") field_iff;
val _ = Print_Mode.with_modes ["iff"] (prints (under f_a) "wsub K \<longleftrightarrow> True") field_iff;
val _ = prints (under [("A", SOME "'a wp1"), ("F2", SOME "'b wp6")]) "wsub K"
  (Syntax.read_prop ctxt "wp6.wsub F2 (K :: 'b set)");
val _ = prints (under a_f) "wsub\<^bsub>F\<^esub> K \<Longrightarrow> True"
  (Syntax.read_prop ctxt "wp6.wsub F (K :: 'a set) \<Longrightarrow> True");
(*an argument of a variable of type bool \<Rightarrow> bool asks bool, as at reading, where the variable's
  type is known (8.1)*)
val field_p = Syntax.read_prop ctxt "(P :: bool \<Rightarrow> bool) (wp6.wsub F (K :: 'a set))";
val _ = prints (under a_f) "P (wsub\<^bsub>F\<^esub> K)" field_p;
val _ = prints (under f_a) "P (wsub K)" field_p;
val schematic_mode = Proof_Context.set_mode Proof_Context.mode_schematic;
val _ = prints (schematic_mode (under a_f)) "?P (wsub\<^bsub>F\<^esub> K)"
  (Syntax.read_prop (schematic_mode ctxt) "(?P :: bool \<Rightarrow> bool) (wp6.wsub F (K :: 'a set))");
(*an argument of a bound variable asks nothing, with a type at its binder or without (5.10): the
  types choose the bare form; printed with types, the binder's type lets the text read back*)
val bound_head = Syntax.read_prop ctxt
  "\<forall>P :: bool \<Rightarrow> 'a wp1 \<Rightarrow> bool. P (wp6.wsub F (K :: 'a set)) A";
val printed_bound = plain (Syntax.string_of_term (under a_f) bound_head);
val _ = check ("a bound variable applied: printed " ^ quote printed_bound)
  (printed_bound = "\<forall>P. P (wsub K) A");
val printed_typed =
  plain (Syntax.string_of_term (Config.put show_types true (under a_f)) bound_head);
val _ = check ("a bound variable applied, with types: printed " ^ quote printed_typed)
  (not (String.isSubstring "\<^bsub>" printed_typed) andalso
    Syntax.read_prop (under a_f) printed_typed aconv bound_head);
(*a redex, kept for printing: the unchecks at stage 0, Proof_Context.contract_abbrevs and
  Adhoc_Overloading's, beta-reduce it (Pattern.rewrite_term_yoyo) unless show_abbrevs is off and
  show_variants on.  An abstraction that the printer contracts asks as its contraction; one that
  it does not asks only where its bound variable prints with its type, and only at its first
  argument.  Each reads back as the redex beta-reduced.*)
val keep_redex =
  Config.put Proof_Context.show_abbrevs false #> Config.put Adhoc_Overloading.show_variants true;
val with_types = Config.put show_types true;
fun redex f args = HOLogic.mk_Trueprop (Term.list_comb (f, args));
fun reads_back_beta name ctxt' t =
  let val printed = plain (Syntax.string_of_term ctxt' t) in
    check (name ^ " reads back, printed " ^ quote printed)
      (Syntax.read_prop (Variable.declare_term t ctxt') printed aconv Envir.beta_norm t);
    printed
  end;
val field_b = HOLogic.dest_Trueprop field;
fun abs_bool x b = Abs (x, HOLogic.boolT, b);
val redex_not = redex (abs_bool "x" (HOLogic.mk_not (Bound 0))) [field_b];
val _ = [(a_f, "\<not> wsub\<^bsub>F\<^esub> K"), (f_a, "\<not> wsub K")] |> List.app (fn (order, s) =>
  let val printed = reads_back_beta "\<lambda>x. \<not> x applied" (keep_redex (under order)) redex_not
  in check ("\<lambda>x. \<not> x applied prints as \<not> applied: " ^ quote printed) (printed = s) end);
val redex_and = redex (abs_bool "x" (HOLogic.mk_conj (Bound 0, \<^term>\<open>True\<close>))) [field_b];
val and_plain = reads_back_beta "\<lambda>x. x \<and> True applied" (keep_redex (under a_f)) redex_and;
val _ = check ("\<lambda>x. x \<and> True applied: printed " ^ quote and_plain)
  (and_plain = "(\<lambda>x. x \<and> True) (wsub K)");
val and_typed =
  reads_back_beta "\<lambda>x. x \<and> True applied, with types" (with_types (keep_redex (under a_f)))
    redex_and;
val _ = check ("\<lambda>x. x \<and> True applied, with types: printed " ^ quote and_typed)
  (String.isSubstring "\<lambda>x::bool. x \<and> True" and_typed andalso
    String.isSubstring "\<^bsub>" and_typed);
(*a later argument asks nothing, the binders' types printed or not*)
val redex_curried =
  redex (abs_bool "x" (abs_bool "y" (HOLogic.mk_conj (Bound 0, Bound 1))))
    [\<^term>\<open>True\<close>, field_b];
val curried_typed =
  reads_back_beta "\<lambda>x y. y \<and> x applied, with types" (with_types (keep_redex (under a_f)))
    redex_curried;
val _ = check ("\<lambda>x y. y \<and> x applied, with types: printed " ^ quote curried_typed)
  (not (String.isSubstring "\<^bsub>" curried_typed));
\<close>

section \<open>Every position that asks bool (5.10)\<close>

text \<open>A structure term reads as its concept fact wherever the head's own type asks \<open>bool\<close>:
  below the connectives, in the bodies of the quantifiers and of a set comprehension, in the
  condition of \<open>if\<close>, at an argument of a variable declared with that type or of a head
  with a type written on it (a type synonym expanded), inside the arguments of a long name and in
  the term of an annotation.  A position whose type is a type variable is none: the
  operands of \<open>=\<close>, the branches of \<open>if\<close>.  Nor is an argument of a head
  without an own type: an undeclared variable, a bound variable, a name that zone D reads, a type
  written at the binder or on the name included.  What prints reads back.\<close>

concept 'a wp7 = wp7_c :: "'a set" + wneg :: "bool \<Rightarrow> bool" + assumes wp7_triv: "True"
type_synonym bool_syn = bool

context group begin
ML \<open>
val ([_, _], ctxt) =
  Proof_Context.add_fixes
    [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a group\<close>, NoSyn),
     (\<^binding>\<open>Q\<close>, SOME \<^typ>\<open>bool \<Rightarrow> bool\<close>, NoSyn)]
    (Variable.set_body true \<^context>);
fun like name s t = reads_like ctxt name s t;
val gS = "Instance_Test.group (group.sub \<S> ";
val _ = like "a conjunction" "sub H \<and> sub K" (gS ^ "H) \<and> " ^ gS ^ "K)");
val _ = like "an equivalence, one side with its structure" "sub\<^bsub>G\<^esub> H \<longleftrightarrow> sub H"
  ("Instance_Test.group (group.sub G H) \<longleftrightarrow> " ^ gS ^ "H)");
val _ = like "a negation" "\<not> sub H" ("\<not> " ^ gS ^ "H)");
val _ = like "an existential quantifier" "\<exists>H. sub H" ("\<exists>H. " ^ gS ^ "H)");
val _ = like "a universal quantifier and an implication" "\<forall>H. sub H \<longrightarrow> H \<noteq> {}"
  ("\<forall>H. " ^ gS ^ "H) \<longrightarrow> H \<noteq> {}");
val _ = like "a set comprehension" "{H. sub H} = S" ("{H. " ^ gS ^ "H)} = S");
val _ = like "the condition of if" "(if sub H then x else y) = z"
  ("(if " ^ gS ^ "H) then x else y) = z");
val _ = like "an argument of a variable of type bool \<Rightarrow> bool" "Q (sub H)" ("Q (" ^ gS ^ "H))");
val _ = like "the operands of =" "sub H = sub K" "group.sub \<S> H = group.sub \<S> K";
val _ = like "an argument of an undeclared variable" "P (sub H)" "P (group.sub \<S> H)";
fun type_error name s =
  check (name ^ ": Isabelle's type error")
    (case message (fn () => Syntax.read_prop ctxt s) of
      SOME msg => String.isPrefix "Type unification failed" msg
    | NONE => false);
val _ = type_error "the branches of if" "if b then sub H else sub K";
(*a type written on the bound variable or around the abstraction*)
val _ = like "a quantifier with a typed bound variable" "\<exists>H :: 'a set. sub H"
  ("\<exists>H. " ^ gS ^ "H)");
val _ = like "an abstraction with a type written around it, at an argument of Collect"
  "Collect ((\<lambda>H. sub H) :: 'a set \<Rightarrow> bool) = S" ("{H. " ^ gS ^ "H)} = S");
val _ = type_error "an abstraction with a type written around it, at an argument of an undeclared variable"
  "P ((\<lambda>H. sub H) :: 'a set \<Rightarrow> bool)";
(*inside the arguments of a long name, where it is a proposition and where it is not*)
val _ = like "inside the arguments of a long name"
  "group.sub G {x. \<exists>K. group.sub G K \<and> x \<in> K}"
  "Instance_Test.group (group.sub G {x. \<exists>K. Instance_Test.group (group.sub G K) \<and> x \<in> K})";
val _ = like "inside the operands of a short name" "sub {x. \<exists>K. sub K \<and> x \<in> K}"
  (gS ^ "{x. \<exists>K. " ^ gS ^ "K) \<and> x \<in> K})");
val _ = like "inside the arguments of a long name at an operand of ="
  "group.sub G {x. \<exists>K. group.sub G K \<and> x \<in> K} = G"
  "group.sub G {x. \<exists>K. Instance_Test.group (group.sub G K) \<and> x \<in> K} = G";
(*the head a variable: declared, or with a type written on it*)
val _ = like "a long name at an argument of a declared variable" "Q (group.sub G H)"
  "Q (Instance_Test.group (group.sub G H))";
val _ = like "a mark after it at an argument of a declared variable" "Q (sub H \<lbrakk>structure\<rbrakk>)"
  ("Q (" ^ gS ^ "H))");
val _ = like "an argument of a variable with a type written on it" "(P :: bool \<Rightarrow> bool) (sub H)"
  ("P (" ^ gS ^ "H))");
(*bool through a type synonym written on the head*)
val _ = like "an argument of a variable with a type synonym written on it"
  "(P :: bool_syn \<Rightarrow> bool) (sub H)" ("P (" ^ gS ^ "H))");
(*a view's long name*)
val _ = like "a view's long name below a connective" "group.monoid G \<and> True"
  "Instance_Test.monoid (group.monoid G) \<and> True";
val _ = like "a mark after it below a quantifier" "\<forall>K. sub K \<lbrakk>structure\<rbrakk> \<longrightarrow> True"
  ("\<forall>K. " ^ gS ^ "K) \<longrightarrow> True");
(*the head a bound variable: its arguments ask nothing, a type written at its binder included; a
  type written on the head counts*)
val _ = type_error "an argument of a bound variable typed at its binder"
  "\<forall>P :: bool \<Rightarrow> 'a group \<Rightarrow> bool. P (sub K) G";
val _ = type_error "an argument of a bound variable typed at its binder, the long name"
  "\<forall>P :: bool \<Rightarrow> 'a group \<Rightarrow> bool. P (group.sub G K) G";
val _ = like "an argument of a bound variable with a type written on it"
  "\<forall>P. (P :: bool \<Rightarrow> 'a group \<Rightarrow> bool) (sub K) G" ("\<forall>P. P (" ^ gS ^ "K)) G");
val _ = like "an argument of a bound variable with a type written on it, the long name"
  "\<forall>P. (P :: bool \<Rightarrow> 'a group \<Rightarrow> bool) (group.sub G K) G"
  "\<forall>P. P (Instance_Test.group (group.sub G K)) G";
(*an operand of a name that zone D reads asks nothing, a type written on the name included; an
  argument of its long name asks what the constant's type asks*)
val _ = type_error "an operand of a name with a type written on it"
  "wp7 B \<lbrakk>structure\<rbrakk> \<Longrightarrow> (wneg :: bool \<Rightarrow> bool) (group.sub G H)";
val _ = like "an argument of the long name of that field" "wp7.wneg B (group.sub G H)"
  "wp7.wneg B (Instance_Test.group (group.sub G H))";
(*what prints reads back (8.1)*)
val _ = ["sub H \<and> (\<exists>K. sub\<^bsub>G\<^esub> K)", "{H. sub H} = S \<longleftrightarrow> \<not> sub K"]
  |> List.app (fn s =>
    let
      val t = Syntax.read_prop ctxt s;
      val printed = XML.content_of (YXML.parse_body (Syntax.string_of_term ctxt t));
    in
      check ("reads back: " ^ quote s ^ ", printed " ^ quote printed)
        (Syntax.read_prop (Variable.declare_term t ctxt) printed aconv t)
    end);
\<close>
end

context fixes G :: "'a group" begin
ML \<open>
(*the term of an annotation in the structure term of a mark asks what the annotation's position
  asks, as outside it*)
val _ = reads_like \<^context> "an annotation in the structure term of a mark, below a connective"
  "group.sub G {x. (sub K \<lbrakk>structure: group G\<rbrakk>) \<and> x \<in> K} \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"
  "Instance_Test.group (group.sub G {x. Instance_Test.group (group.sub G K) \<and> x \<in> K}) \<Longrightarrow> True";
\<close>
end

section \<open>A mark after a proposition whose candidates give different concepts (5.10)\<close>

text \<open>No candidate is preferred by its order: the mark is refused.  Without the mark, the
  instances of the two concepts at the whole of a proposition are an ambiguity too, as the types
  of their structures differ.  A type written on e leaves the candidates that have it, with a
  mark and without (5.10).\<close>

concept 'a pt0 = pt0_c :: "'a set" + assumes pt0_triv: "True"

concept_instance (in pt0) sub: pt0 where pt0_c = "H" (transparent) for H :: "'a set" by -

context group begin
ML \<open>
val _ = check "candidates of two concepts: no concept fact"
  (case Exn.result (Syntax.read_prop \<^context>)
      "pt0 (P::'a pt0) \<lbrakk>structure\<rbrakk> \<Longrightarrow> sub K \<lbrakk>structure\<rbrakk> \<Longrightarrow> True" of
    Exn.Exn exn =>
      Protocol_Message.clean_output (Runtime.exn_message exn) =
        "The term \"sub K\" marked as an implicit structure must be a concept fact"
  | Exn.Res _ => false);
val ([_], ctxt) =
  Proof_Context.add_fixes [(\<^binding>\<open>P\<close>, SOME \<^typ>\<open>'a pt0\<close>, NoSyn)]
    (Variable.set_body true \<^context>);
val two_concepts =
  the_default "(none)" (message (fn () =>
    Syntax.read_prop ctxt "pt0 P \<lbrakk>structure\<rbrakk> \<Longrightarrow> sub (K::'a set)"));
val _ =
  check ("instances of two concepts at the whole of a proposition: no order, got:\n" ^ two_concepts)
    (two_concepts = cat_lines
      ["Ambiguous name \"sub\"",
       "Candidates:",
       "  \<lambda>x0. pt0 (pt0.sub P x0)                    : 'a set \<Rightarrow> bool    (from \"pt0 P\")",
       "  \<lambda>x0. Instance_Test.group (group.sub \<S> x0)  : 'a set \<Rightarrow> bool    (from \"Instance_Test.group \<S>\")",
       "Please write one of the above terms"]);
(*a type written on e leaves the candidates that have it, which give one concept (5.10)*)
val _ =
  reads_like \<^context> "candidates of two concepts, a type written on e, a mark after it"
    "pt0 (P::'a pt0) \<lbrakk>structure\<rbrakk> \<Longrightarrow> (sub K :: 'a group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"
    ("pt0 (P::'a pt0) \<lbrakk>structure\<rbrakk> \<Longrightarrow> " ^
     "Instance_Test.group (group.sub \<S> K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True");
(*the same without a mark on e*)
val _ =
  reads_like ctxt "candidates of two concepts, a type written on e: the instance of group"
    "pt0 P \<lbrakk>structure\<rbrakk> \<Longrightarrow> (sub K :: 'a group)"
    "pt0 P \<lbrakk>structure\<rbrakk> \<Longrightarrow> Instance_Test.group (group.sub \<S> K)";
val _ =
  reads_like ctxt "candidates of two concepts, a type written on e: the instance of pt0"
    "pt0 P \<lbrakk>structure\<rbrakk> \<Longrightarrow> (sub K :: 'a pt0)"
    "pt0 P \<lbrakk>structure\<rbrakk> \<Longrightarrow> pt0 (pt0.sub P K)";
\<close>
end

ML \<open>
val _ = check "the type of the structure not known, owners of two concepts: the proposition by type"
  (Syntax.read_prop \<^context> "sub\<^bsub>U\<^esub> K \<Longrightarrow> (U::'a group) = U" aconv
    Syntax.read_prop \<^context> "group (group.sub U K) \<Longrightarrow> (U::'a group) = U");
val _ = check "the type of the structure not known, owners of two concepts: no concept fact"
  (case Exn.result (Syntax.read_prop \<^context>) "sub\<^bsub>U\<^esub> K \<lbrakk>structure\<rbrakk> \<Longrightarrow> True" of
    Exn.Exn exn =>
      Protocol_Message.clean_output (Runtime.exn_message exn) =
        "The term \"sub\<^bsub>U\<^esub> K\" marked as an implicit structure must be a concept fact"
  | Exn.Res _ => false);
\<close>

section \<open>A right-hand side that is entirely a mark after a proposition (5.10)\<close>

text \<open>A statement's abbrevs right-hand side is checked on its own: there such a mark is refused, as
  at the top of a term that is no proposition; written with its concept, it reads
  (fable/whole_mark_rhs.md).\<close>

ML \<open>
fun in_group rhs =
  complaint \<^theory> ("context group begin lemma fixes K :: \"'a set\" abbrevs ?h = \"" ^ rhs ^
    "\" assumes \"?h\" shows True oops end");
val _ = check "a whole 5.10 mark as a right-hand side is refused on its own"
  (String.isPrefix "The term \"sub K\" marked as an implicit structure must be a concept fact"
    (in_group "sub K \<lbrakk>structure\<rbrakk>"));
val _ = check "written with its concept, it reads"
  (in_group "Instance_Test.group (sub K) \<lbrakk>structure\<rbrakk>" = "no error");
\<close>

context group begin
lemma fixes K :: "'a set"
  abbrevs ?h = "Instance_Test.group (sub K) \<lbrakk>structure\<rbrakk>"
  assumes "?h"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun reads s e = Syntax.read_term ctxt s aconv Syntax.read_term ctxt e;
    val _ = check "the assumption, as written out"
      (eq_list (op aconv) (map Thm.prop_of (Proof_Context.get_thms ctxt "assms"),
        [Syntax.read_prop ctxt "Instance_Test.group (group.sub \<S> K)"]));
    (*the right-hand side checked on its own is written once more after the statement, under
      the mark that its use gave (design D 14.102)*)
    val _ = check "the binding: its text read after the statement"
      (reads "?h" "Instance_Test.group (group.sub (group.sub \<S> K) K)" andalso
       reads "?h" "Instance_Test.group (sub K)");
  \<close>
  show ?thesis by (rule TrueI)
qed

lemma fixes K :: "'a set"
  abbrevs ?h = "Instance_Test.group (sub K) \<lbrakk>structure\<rbrakk>"
  assumes "?h"
  shows "?h"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "a binding used twice: the first use is the mark's, the later one under it"
      (eq_list (op aconv) (map Thm.prop_of (Proof_Context.get_thms ctxt "assms"),
        [Syntax.read_prop ctxt "Instance_Test.group (group.sub \<S> K)"]) andalso
       Syntax.read_prop ctxt "?thesis" aconv
         Syntax.read_prop ctxt "Instance_Test.group (group.sub (group.sub \<S> K) K)" andalso
       HOLogic.mk_Trueprop (Syntax.read_term ctxt "?h") aconv Syntax.read_prop ctxt "?thesis");
  \<close>
  oops

lemma fixes K :: "'a set"
  abbrevs ?h = "Instance_Test.group (sub\<^bsub>\<S>\<^esub> K) \<lbrakk>structure\<rbrakk>"
  assumes "?h"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "the key written with its structure: the binding is the assumption"
      (eq_list (op aconv) (map Thm.prop_of (Proof_Context.get_thms ctxt "assms"),
        [HOLogic.mk_Trueprop (Syntax.read_term ctxt "?h")]));
  \<close>
  show ?thesis by (rule TrueI)
qed

lemma fixes K :: "'a set"
  abbrevs ?S = "sub K"
  assumes "Instance_Test.group ?S \<lbrakk>structure\<rbrakk>"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "no mark in the right-hand side: the same"
      (eq_list (op aconv) (map Thm.prop_of (Proof_Context.get_thms ctxt "assms"),
        [Syntax.read_prop ctxt "Instance_Test.group (group.sub \<S> K)"]) andalso
       Syntax.read_term ctxt "?S" aconv Syntax.read_term ctxt "group.sub (group.sub \<S> K) K");
  \<close>
  show ?thesis by (rule TrueI)
qed

lemma fixes K :: "'a set" and P :: "'a group \<Rightarrow> bool"
  structure "sub K" :: "'a group" (is ?S)
  assumes "P ?S"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = check "structure (is ?S) binds the mark's structure; a later ?S is its text under the mark"
      (Syntax.read_term ctxt "?S" aconv Syntax.read_term ctxt "group.sub \<S> K" andalso
       eq_list (op aconv) (map Thm.prop_of (Proof_Context.get_thms ctxt "assms"),
         [Syntax.read_prop ctxt "P (group.sub (group.sub \<S> K) K)"]));
  \<close>
  show ?thesis by (rule TrueI)
qed
end

section \<open>A refinement's type written on e (5.10)\<close>

text \<open>The type written on e only constrains, the concept is the instance's: what a refinement's
  type gives after a mark, with the long name, and without a mark.  A structure whose type is not
  declared takes the type written on the name.\<close>

concept 'a cgroup = "'a group" + assumes cgroup_triv: "True"

ML \<open>
val ([_], ctxt) =
  Proof_Context.add_fixes [(\<^binding>\<open>G\<close>, SOME \<^typ>\<open>'a group\<close>, NoSyn)]
    (Variable.set_body true \<^context>);
val _ =
  reads_like ctxt "a refinement's type on e, a mark after it: a mark of group"
    "group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (sub K :: 'a cgroup) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"
    "group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> group (group.sub G K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True";
val _ =
  reads_like ctxt "the same with the long name"
    "(group.sub G K :: 'a cgroup) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True"
    "group (group.sub G K) \<lbrakk>structure\<rbrakk> \<Longrightarrow> True";
val _ =
  reads_like ctxt "a refinement's type on e, no mark after it: the instance of group"
    "group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (sub K :: 'a cgroup)"
    "group G \<Longrightarrow> group (group.sub G K)";
(*a structure without a declared type takes the type written on the name*)
val _ =
  reads_like \<^context> "a type on the name, the structure's type not declared"
    "group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> (sub :: 'b set \<Rightarrow> 'b group) K"
    "group (G :: 'b group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> group (group.sub G K)";
\<close>

section \<open>The parts of a written structure that the candidates take (5.7)\<close>

text \<open>The step that inserts the views of major parents (7.2) reads each part in the structure
  only, and the candidate takes the part with the views inserted there.\<close>

concept 'a egroup = "'a group" + extra :: 'a

context group.sub
begin
notation "carrier \<inter> H" (\<open>\<natural>\<close>)
definition inter :: "'a monoid \<Rightarrow> 'a set" where "inter M = H \<inter> monoid.carrier M"
end

concept_instance pgrp: "'a set group"
  where carrier = "{{}}" (transparent)  mult = "\<lambda>x y. {}" (transparent)  one = "{}" (transparent)
    inv = "\<lambda>x. {}" (transparent)
  by auto

ML \<open>
val off = Config.put Subtyping.coercion_enabled false \<^context>;
val on = Config.put Subtyping.coercion_enabled true \<^context>;
fun both_read_like name s t =
 (reads_like off (name ^ ", without coercions") s t;
  reads_like on (name ^ ", with coercions") s t);

(*the view is found only by the type of id L or fst P alone*)
val _ = both_read_like "a view below a binder in a part"
  "hset\<^bsub>group.sub (G::nat group) {x. x \<in> monoid.carrier (id (L::nat group))}\<^esub> = B"
  "group.sub.hset {x. x \<in> monoid.carrier (group.monoid (id (L::nat group)))} = B";
val _ = both_read_like "the same with fst"
  "hset\<^bsub>group.sub (G::nat group) {x. x \<in> monoid.carrier (fst (P :: nat group \<times> bool))}\<^esub> = B"
  "group.sub.hset {x. x \<in> monoid.carrier (group.monoid (fst (P :: nat group \<times> bool)))} = B";
val _ = both_read_like "a view on a part: on the whole part"
  ("egroup (C::nat egroup) \<Longrightarrow> " ^
    "twice\<^bsub>group.sub (if b then C else C) (H::nat set)\<^esub> (x::nat) = y")
  ("egroup (C::nat egroup) \<Longrightarrow> " ^
    "group.sub.twice (egroup.group (if b then C else C)) (H::nat set) (x::nat) = y");
val _ = both_read_like "a view on an operand, after the parts"
  "inter\<^bsub>group.sub (G::nat group) K\<^esub> (L::nat group) = B"
  "group.sub.inter K (group.monoid (L::nat group)) = B";

(*a type error in the structure is found there, where the user wrote it*)
val part_type =
  the_default "(none)" (message (fn () =>
    Syntax.read_prop off "K = (A::int set) \<and> hset\<^bsub>group.sub (G::nat group) K\<^esub> = B"));
val _ = check ("a part of another type: the error at the structure, got:\n" ^ part_type)
  (String.isPrefix "Type unification failed" part_type andalso
   String.isSubstring "Operator:  sub\<^bsub>G\<^esub> :: nat set \<Rightarrow> nat group" part_type andalso
   String.isSubstring "Operand:   K :: int set" part_type);

(*A mark in a part stands in the structure and in the part, and once in the term read.  Pure gives
  the marks their positions by number (Syntax_Phases.check_terms_marks), so here none.*)
val in_part =
  Syntax.implode_input (Input.source true
    ("group (N::'a group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> " ^
      "hset\<^bsub>group.sub (G::'a group) {x. group (M::'a group) \<lbrakk>structure\<rbrakk>}\<^esub> = A")
    (Position.put_id "0" Position.start, Position.none));
val marks = #2 (Syntax.check_terms_marks off [Syntax.parse_prop off in_part]);
val _ = check "a mark in a part: each mark once, without a position"
  (map (fn (t, pos) => (Term.add_free_names t [], pos)) marks =
    [(["N"], Position.none), (["M"], Position.none)]);
\<close>

text \<open>A part is the largest proper subterm of the structure that a candidate holds: below a view
  that the subscript adds to the marked structure, or an argument of an instance.\<close>

ML \<open>
(*the arguments of the first occurrence in s that stage ~200 leaves open, constraints aside*)
fun arguments ctxt s =
  let
    fun args_of t =
      (case strip_comb t of
        (Var (("_concept_placeholder", _), _), ts) => SOME ts
      | (Abs (_, _, b), ts) => get_first args_of (b :: ts)
      | (_, ts) => get_first args_of ts);
    val seen = Synchronized.var "arguments" (NONE: term list option);
    fun observe _ ts =
      (Synchronized.change seen
        (fn NONE => get_first (args_of o Type.strip_constraints) ts | found => found); ts);
    val _ =
      Syntax.read_prop (Context.proof_map (Syntax_Phases.term_check ~199 "observe" observe) ctxt) s;
  in these (Synchronized.value seen) end;

fun arguments_are ctxt name s us =
  let val ts = arguments ctxt s in
    check (name ^ ", the arguments: " ^ commas (map (Syntax.string_of_term ctxt) ts))
      (eq_list Term.aconv_untyped (ts, map (Syntax.read_term ctxt) us))
  end;

(*s reads like t, and its occurrence has the arguments us*)
fun parts_read_like name s t us =
  (both_read_like name s t; List.app (fn ctxt => arguments_are ctxt name s us) [off, on]);

val _ = parts_read_like "a view added to the marked structure"
  "group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> inv\<^bsub>group.monoid G\<^esub> (x::'a) = y"
  "group G \<Longrightarrow> group.inv G (x::'a) = y"
  ["group.monoid G", "G", "x"];
val _ = parts_read_like "the same with the type written on the structure"
  "group (G::'a group) \<lbrakk>structure\<rbrakk> \<Longrightarrow> inv\<^bsub>group.monoid G\<^esub> x = y"
  "group (G::'a group) \<Longrightarrow> group.inv G x = y"
  ["group.monoid G", "G", "x"];
val _ =
  let
    val declared = Variable.declare_term \<^term>\<open>G::'a group\<close> off;
    val s = "group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> inv\<^bsub>group.monoid G\<^esub> x = y";
  in
    reads_like declared "the same with the structure declared" s "group G \<Longrightarrow> group.inv G x = y";
    arguments_are declared "the same with the structure declared: no part" s ["group.monoid G", "x"]
  end;
val _ = parts_read_like "an application as the marked structure: one part"
  "group (f a) \<lbrakk>structure\<rbrakk> \<Longrightarrow> inv\<^bsub>group.monoid (f a)\<^esub> (x::'a) = y"
  "group (f a) \<Longrightarrow> group.inv (f a) (x::'a) = y"
  ["group.monoid (f a)", "f a", "x"];
val _ = parts_read_like "two views added, an entry between them"
  "egroup C \<lbrakk>structure\<rbrakk> \<Longrightarrow> inv\<^bsub>group.monoid (egroup.group C)\<^esub> (x::'a) = y"
  "egroup C \<Longrightarrow> group.inv (egroup.group C) (x::'a) = y"
  ["group.monoid (egroup.group C)", "egroup.group C", "x"];
val _ = parts_read_like "two views added, an entry below them"
  "egroup C \<lbrakk>structure\<rbrakk> \<Longrightarrow> extra\<^bsub>group.monoid (egroup.group C)\<^esub> = (z::'a)"
  "egroup C \<Longrightarrow> egroup.extra C = (z::'a)"
  ["group.monoid (egroup.group C)", "C"];
\<close>

ML \<open>
val _ = parts_read_like "the structure and a parameter in one entry"
  "\<natural>\<^bsub>group.sub (G::'a group) K\<^esub> = (A::'a set)"
  "monoid.carrier (group.monoid (group.sub (G::'a group) K)) \<inter> K = (A::'a set)"
  ["group.sub G K", "K"];
\<close>

ML \<open>
val _ = parts_read_like "a view inserted over the part"
  ("egroup (C::'a egroup) \<Longrightarrow> Instance_Test.group C \<lbrakk>structure\<rbrakk> \<Longrightarrow> " ^
    "inv\<^bsub>group.monoid C\<^esub> (x::'a) = y")
  ("egroup (C::'a egroup) \<Longrightarrow> Instance_Test.group (egroup.group C) \<Longrightarrow> " ^
    "group.inv (egroup.group C) (x::'a) = y")
  ["group.monoid (egroup.group C)", "egroup.group C", "x"];
\<close>

text \<open>The inference parameters of a mark (5.5).  A mark on an undeclared variable is read at a new
  instance of its types each time, so none of them ties an argument to the rest of the statement
  where the views are inserted (7.2).  A linked mark keeps its parameters.\<close>

ML \<open>
val _ = both_read_like "a mark on an undeclared variable, read before and inside an argument of id"
  ("group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> one \<in> carrier \<Longrightarrow> " ^
    "z \<in> monoid.carrier (id (group.sub G (carrier\<^bsub>G\<^esub>)))")
  ("group G \<Longrightarrow> monoid.one (group.monoid G) \<in> monoid.carrier (group.monoid G) \<Longrightarrow> " ^
    "z \<in> monoid.carrier (group.monoid (id (group.sub G (monoid.carrier (group.monoid G)))))");
val _ = both_read_like "the same inside an argument of fst"
  ("group G \<lbrakk>structure\<rbrakk> \<Longrightarrow> one \<in> carrier \<Longrightarrow> " ^
    "z \<in> monoid.carrier (fst (group.sub G (carrier\<^bsub>G\<^esub>), b))")
  ("group G \<Longrightarrow> monoid.one (group.monoid G) \<in> monoid.carrier (group.monoid G) \<Longrightarrow> " ^
    "z \<in> monoid.carrier (group.monoid (fst (group.sub G (monoid.carrier (group.monoid G)), b)))");

(*a type known only in part is printed without an inference parameter*)
val _ = [off, on] |> List.app (fn ctxt =>
  let
    val msg =
      the_default "(none)" (message (fn () =>
        Syntax.read_term ctxt "inv\<^bsub>(M :: _ monoid)\<^esub> x"));
  in
    check ("a structure of a type written in part, got:\n" ^ msg)
      (msg = "The name \"inv\<^bsub>M::_ monoid\<^esub>\" cannot be resolved: " ^
        "no concept with the type \"?'a monoid\" of \"M::_ monoid\" provides \"inv\"")
  end);
\<close>

ML \<open>
val _ =
  let val P = "(pgrp :: 'a set group)" in
    both_read_like "a linked mark, read before and inside an argument of id: one type throughout"
      ("group pgrp \<lbrakk>structure\<rbrakk> \<Longrightarrow> one \<in> carrier \<Longrightarrow> " ^
        "z \<in> monoid.carrier (id (group.sub pgrp (carrier\<^bsub>pgrp\<^esub>)))")
      ("group " ^ P ^ " \<Longrightarrow> " ^
        "monoid.one (group.monoid " ^ P ^ ") \<in> monoid.carrier (group.monoid " ^ P ^ ") \<Longrightarrow> " ^
        "z \<in> monoid.carrier (group.monoid (id (group.sub " ^ P ^
          " (monoid.carrier (group.monoid " ^ P ^ ")))))")
  end;
\<close>

section \<open>Without the bundle of names with a structure (last: its syntax declarations are global)\<close>

context
begin

unbundle no concept_name_subscript_syntax

ML \<open>
val _ = prints \<^context> "pset.sq X" pset_sq;
\<close>

end

end
