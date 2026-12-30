theory Print_Concept_Test
  imports Concept.Concept
begin

text \<open>The command print_concept (zone A's design 7.12, CONCEPT_PRINT_CONCEPT_PLAN.md): what it
  prints of a concept, word for word, wherever it is asked, and the data its parts come from.  The
  failed checks are gathered; the last command fails the build with all of them.\<close>

ML_file "../thread_messages.ML"

ML \<open>
val failures = Unsynchronized.ref ([]: string list);
fun check name b = if b then () else failures := ! failures @ [name];
fun clean f = Protocol_Message.clean_output (Print_Mode.setmp [] f ());
(*a text without the breaks of the margin: the lines are compared, not the layout of a term*)
val string_of = Pretty.string_of_ops (Pretty.output_ops (SOME 1000));
(*the full name of a concept of this theory*)
fun full name = Sign.full_bname \<^theory> name;
(*what print_concept prints of the concept name*)
fun printed thy name =
  clean (fn () => string_of (Concept_Print.pretty (Concept_Print.print_of thy name)));
fun prints thy name lines =
  let val text = printed thy name
  in check ("print_concept " ^ name ^ " prints:\n" ^ text) (text = cat_lines lines) end;
(*the commands of a text run on a theory: the error, and the texts written meanwhile*)
fun run thy text =
  let
    val (result, written) =
      Thread_Messages.writelns (fn () =>
        Exn.result (fn () =>
          fold Toplevel.command_exception
            (Outer_Syntax.parse_text thy (K {skip_theory = false, theory = thy}) Position.none text)
            (Toplevel.make_state (SOME (Context.Theory thy)))) ());
  in
    ((case result of
        Exn.Res _ => NONE
      | Exn.Exn exn => SOME (Protocol_Message.clean_output (Runtime.exn_message exn))),
     written)
  end;
\<close>


section \<open>Fields with their symbols, and the assumptions\<close>

text \<open>A concept without a major parent.  Two propositions under one name are two lines, each
  with the name.\<close>

concept 'a pm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>*\<close> 70)
  + one :: 'a (\<open>\<one>\<close>)
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> x * y \<in> carrier"
    and unit: "\<one> \<in> carrier" "x \<in> carrier \<Longrightarrow> \<one> * x = x"

ML \<open>
val pm_lines =
  ["concept 'a pm",
   "  carrier :: \"'a set\"",
   "  mult :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \"*\<^bsub>\<S>\<^esub>\" 70)",
   "  one :: \"'a\" (\"\<one>\<^bsub>\<S>\<^esub>\")",
   "assumes",
   "  closed: \<lbrakk>x \<in> carrier; y \<in> carrier\<rbrakk> \<Longrightarrow> x * y \<in> carrier",
   "  unit: \<one> \<in> carrier",
   "  unit: x \<in> carrier \<Longrightarrow> \<one> * x = x"];
val _ = prints \<^theory> (full "pm") pm_lines;
\<close>

text \<open>A major parent: its fields first, with their symbols; one assumption on the line of the
  keyword.\<close>

concept 'a pg = "'a pm" + inv :: "'a \<Rightarrow> 'a" (\<open>_\<dagger>\<close> [1000] 999)
  + assumes inv_closed: "x \<in> carrier \<Longrightarrow> x\<dagger> \<in> carrier"

ML \<open>
val pg_components =
  ["  carrier :: \"'a set\"",
   "  mult :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\" (infixl \"*\<^bsub>\<S>\<^esub>\" 70)",
   "  one :: \"'a\" (\"\<one>\<^bsub>\<S>\<^esub>\")",
   "  inv :: \"'a \<Rightarrow> 'a\" (\"_\<dagger>\<^bsub>\<S>\<^esub>\" [1000] 999)"];
val _ =
  prints \<^theory> (full "pg")
    (["concept 'a pg = \"'a pm\""] @ pg_components @
     ["assumes inv_closed: x \<in> carrier \<Longrightarrow> x\<dagger> \<in> carrier"]);
\<close>

text \<open>Fields whose type is a concept, in the order of the header among the others: one where
  clause on the line, several below it, as stored, the structure written.\<close>

concept 'a prel = rel :: "'a \<Rightarrow> 'a \<Rightarrow> bool" + dom :: "'a set"

concept 'a pog = "'a pg" + lo :: 'a + ord: "'a prel" where dom = carrier
  + norm :: "'a \<Rightarrow> nat"
  + both: "'a prel" where dom = carrier  rel = "\<lambda>x y. x * y = y"

ML \<open>
val pog_components =
  pg_components @
  ["  lo :: \"'a\"",
   "  ord :: \"'a prel\" where dom = carrier\<^bsub>\<S>\<^esub>",
   "  norm :: \"'a \<Rightarrow> nat\"",
   "  both :: \"'a prel\" where",
   "    rel = \<lambda>x y. x *\<^bsub>\<S>\<^esub> y = y",
   "    dom = carrier\<^bsub>\<S>\<^esub>"];
val _ = prints \<^theory> (full "pog") (["concept 'a pog = \"'a pg\""] @ pog_components);
\<close>


section \<open>The head\<close>

text \<open>A refinement; a concept that owns its type only by the option no_type_reuse; type
  parameters with a sort and two of them.\<close>

concept 'a pcm = "'a pm" + assumes comm: "mult x y = mult y x"
concept (no_type_reuse) 'a pnm = "'a pm"
concept ('a::order) psort = top_el :: 'a
concept ('a, 'b) ptwo = f :: "'a \<Rightarrow> 'b"

ML \<open>
val pm_components = take 3 pg_components;
val _ =
  prints \<^theory> (full "pcm")
    (["concept 'a pcm = \"'a pm\""] @ pm_components @ ["assumes comm: x * y = y * x"]);
val _ =
  prints \<^theory> (full "pnm")
    (["concept (no_type_reuse) 'a pnm = \"'a pm\""] @ pm_components);
val _ = prints \<^theory> (full "psort") ["concept ('a::order) psort", "  top_el :: \"'a\""];
val _ = prints \<^theory> (full "ptwo") ["concept ('a, 'b) ptwo", "  f :: \"'a \<Rightarrow> 'b\""];
val _ = check "no_type_reuse"
  (map (Concept_Type.no_type_reuse \<^theory>)
      [(full "pm"), (full "pg"), (full "pcm"), (full "pnm")] =
    [false, false, false, true]);
\<close>


section \<open>Inherited at other type arguments\<close>

text \<open>Another name of the type variable, and a type in its place: the types, the values of the
  where clauses and the symbols are those of the concept printed.  A field whose type is a
  refinement prints the refinement; the symbols of its fields stand for no line.\<close>

concept 'b pob = "'b pog"
concept pnat = "nat pm" + assumes nat_triv: "True"
concept 'a pfr = cm: "'a pcm"

ML \<open>
val _ =
  prints \<^theory> (full "pob")
    ["concept 'b pob = \"'b pog\"",
     "  carrier :: \"'b set\"",
     "  mult :: \"'b \<Rightarrow> 'b \<Rightarrow> 'b\" (infixl \"*\<^bsub>\<S>\<^esub>\" 70)",
     "  one :: \"'b\" (\"\<one>\<^bsub>\<S>\<^esub>\")",
     "  inv :: \"'b \<Rightarrow> 'b\" (\"_\<dagger>\<^bsub>\<S>\<^esub>\" [1000] 999)",
     "  lo :: \"'b\"",
     "  ord :: \"'b prel\" where dom = carrier\<^bsub>\<S>\<^esub>",
     "  norm :: \"'b \<Rightarrow> nat\"",
     "  both :: \"'b prel\" where",
     "    rel = \<lambda>x y. x *\<^bsub>\<S>\<^esub> y = y",
     "    dom = carrier\<^bsub>\<S>\<^esub>"];
val _ =
  prints \<^theory> (full "pnat")
    ["concept pnat = \"nat pm\"",
     "  carrier :: \"nat set\"",
     "  mult :: \"nat \<Rightarrow> nat \<Rightarrow> nat\" (infixl \"*\<^bsub>\<S>\<^esub>\" 70)",
     "  one :: \"nat\" (\"\<one>\<^bsub>\<S>\<^esub>\")",
     "assumes nat_triv: True"];
val _ =
  prints \<^theory> (full "pfr")
    ["concept 'a pfr",
     "  cm :: \"'a pcm\"",
     "other symbols",
     "  infixl \<open>*\<close> 70    'a \<Rightarrow> 'a \<Rightarrow> 'a  \<leadsto>  pm.mult (pfr.cm \<S>)",
     "  \<open>\<one>\<close>    'a  \<leadsto>  pm.one (pfr.cm \<S>)"];
\<close>


section \<open>Nested instances\<close>

text \<open>In alphabetical order, whatever the order of declaration.  One given field by field; one
  given as a whole by a term recognised at its own node, on a concept without a major parent,
  on one with a major parent, and on one with views with a qualifier: = t alone.  One given as
  a whole by a term, with a condition; one by a term of a concept below pm, which prints as
  zone D prints a term, the views of major parents inside it left out.  One with conditions and
  a for, its propositions as written, with their \<And>; one with a structure clause, whose
  concept, a refinement, is printed as written; one whose condition writes a subscript on a
  structure parameter, printed as written, with a for variable of a type variable that the host
  lacks.\<close>

concept_instance (in pm) whole: pm
  where carrier = "pm.carrier \<S>"  mult = "pm.mult \<S>"  one = "pm.one \<S>"
  apply (simp_all add: closed unit)?
  done

concept_instance (in pm) same: pm = "\<S>"
  done

concept_instance (in pg) gsame: pg = "\<S>"
  done

concept_instance (in pog) osame: pog = "\<S>"
  done

concept_instance (in pm) nm: pm = "pm.whole \<S>"
  if w: "pm.whole \<S>"
  done

concept_instance (in pm) psub: pm
  where carrier = "H"  mult = "pm.mult \<S>"  one = "pm.one \<S>"
  if h_closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> x * y \<in> H"
    and h_one: "\<one> \<in> H"
    and h_unit: "\<And>x. x \<in> H \<Longrightarrow> \<one> * x = x"
  for H :: "'a set"
  apply (simp_all add: h_closed h_one h_unit)?
  done

concept_instance (in pm) kc: pm = "K"
  if K: "'a pcm"
  done

concept_instance (in pm) gv: pm = "pog.pg G"
  if a: "pog.pg G" and b: "pg.pm (pog.pg G)"
  for G :: "'a pog"
  done

concept_instance (in pm) kg: pm = "\<S>"
  if K: "'a pg"
    and k_sub: "carrier\<^bsub>K\<^esub> \<subseteq> carrier"
    and z_refl: "z = z"
  for z :: 'b
  done

ML \<open>
(*w, w': how the instance whole prints, with the structure written and in the block*)
fun pm_instances (w, w') =
  ["instances",
   "- gv: \"'a pm\" = pg.pm G",
   "  if",
   "    a: pg G",
   "    b: pm G",
   "  for G :: \"'a pog\"",
   "- kc: \"'a pm\" = K",
   "  if K: \"'a pcm\"",
   "- kg: \"'a pm\" = \<S>",
   "  if",
   "    K: \"'a pg\"",
   "    k_sub: carrier\<^bsub>K\<^esub> \<subseteq> carrier",
   "    z_refl: z = z",
   "  for z :: \"'b\"",
   "- nm: \"'a pm\" = " ^ w,
   "  if w: pm " ^ w',
   "- psub: \"'a pm\" where",
   "    carrier = H",
   "    mult = (*\<^bsub>\<S>\<^esub>)",
   "    one = \<one>\<^bsub>\<S>\<^esub>",
   "  if",
   "    h_closed: \<And>x y. \<lbrakk>x \<in> H; y \<in> H\<rbrakk> \<Longrightarrow> x * y \<in> H",
   "    h_one: \<one> \<in> H",
   "    h_unit: \<And>x. x \<in> H \<Longrightarrow> \<one> * x = x",
   "  for H :: \"'a set\"",
   "- same: \"'a pm\" = \<S>",
   "- whole: \"'a pm\" where",
   "    carrier = carrier\<^bsub>\<S>\<^esub>",
   "    mult = (*\<^bsub>\<S>\<^esub>)",
   "    one = \<one>\<^bsub>\<S>\<^esub>"];
val _ =
  prints \<^theory> (full "pm")
    (pm_lines @ pm_instances ("whole\<^bsub>\<S>\<^esub>", "whole"));
val _ =
  prints \<^theory> (full "pg")
    (["concept 'a pg = \"'a pm\""] @ pg_components @
     ["assumes inv_closed: x \<in> carrier \<Longrightarrow> x\<dagger> \<in> carrier",
      "instances",
      "- gsame: \"'a pg\" = \<S>"]);
val _ =
  prints \<^theory> (full "pog")
    (["concept 'a pog = \"'a pg\""] @ pog_components @
     ["instances",
      "- osame: \"'a pog\" = \<S>"]);
val _ =
  check "gv's second condition as read"
    (case
      find_first (fn {name, ...} => name = \<^const_name>\<open>pm.gv\<close>)
        (Concept_Instance.declared_instances \<^theory>)
     of
      SOME {if_ = [_, (_, Concept_Instance.Proposition_Clause t)], ...} =>
        t aconv \<^prop>\<open>pm (pg.pm (pog.pg (G :: 'a pog)))\<close>
    | _ => false);
val _ = check "the instances of the type layer"
  (Concept_Type.instance_where_clauses \<^theory> \<^const_name>\<open>pm.same\<close> =
    Concept_Type.Where_Whole (Free ("\<S>", \<^typ>\<open>'a pm\<close>)) andalso
   (case Concept_Type.instance_where_clauses \<^theory> \<^const_name>\<open>pm.nm\<close> of
     Concept_Type.Where_Whole _ => true
   | _ => false));
\<close>

text \<open>Two clauses that give nodes as a whole and share a leaf, carrier, written in both orders:
  both are printed, in the order written, then the leaves that neither holds.\<close>

concept_instance (in pog) twoa: pog
  where pg = "pog.pg \<S>"  ord = "pog.ord \<S>"  lo = "pog.lo \<S>"  norm = "pog.norm \<S>"
  done

concept_instance (in pog) twob: pog
  where ord = "pog.ord \<S>"  pg = "pog.pg \<S>"  lo = "pog.lo \<S>"  norm = "pog.norm \<S>"
  done

ML \<open>
fun instance_lines name =
  printed \<^theory> (full "pog") |> split_lines
  |> drop_prefix (fn l => not (String.isPrefix ("- " ^ name ^ ":") l))
  |> (fn l :: ls => l :: take_prefix (String.isPrefix "    ") ls | [] => []);
val _ =
  check ("twoa: " ^ cat_lines (instance_lines "twoa"))
    (instance_lines "twoa" =
      ["- twoa: \"'a pog\" where",
       "    pg = pog.pg \<S>",
       "    ord = ord\<^bsub>\<S>\<^esub>",
       "    lo = lo\<^bsub>\<S>\<^esub>",
       "    norm = norm\<^bsub>\<S>\<^esub>"]);
val _ =
  check ("twob: " ^ cat_lines (instance_lines "twob"))
    (instance_lines "twob" =
      ["- twob: \"'a pog\" where",
       "    ord = ord\<^bsub>\<S>\<^esub>",
       "    pg = pog.pg \<S>",
       "    lo = lo\<^bsub>\<S>\<^esub>",
       "    norm = norm\<^bsub>\<S>\<^esub>"]);
fun paths name =
  (case Concept_Type.instance_where_clauses \<^theory> name of
    Concept_Type.Where_Clauses clauses => map #1 clauses
  | _ => []);
val _ =
  check "the paths of twoa and twob"
    (paths \<^const_name>\<open>pog.twoa\<close> = [["pg"], ["ord"], ["lo"], ["norm"]] andalso
     paths \<^const_name>\<open>pog.twob\<close> = [["ord"], ["pg"], ["lo"], ["norm"]]);
\<close>

text \<open>A view given as a whole whose concept has a node equation: the source that the node
  equation makes of it is not printed.\<close>

concept 'a pq = A: "'a pm" + g: "'a pg" where pm = A

concept_instance (in pq) qi: pq
  where g = "pq.g \<S>"
  done

ML \<open>
val {const = qi, params = qi_params, sources = qi_sources, ...} =
  the (Concept_Type.get_instance \<^theory> \<^const_name>\<open>pq.qi\<close>);
(*where they come from: the clause by the position of its name, on the line after the name of
  the instance; the made one by the view g, whose header gives the node equation that made it.
  So say the rewrites at the two views of qi, and that of the node equation, at the term of the
  made source, which is pm of the clause's term pq.g \<S>*)
val _ =
  let
    val thy = \<^theory>;
    val instance_line =
      Position.line_of (Name_Space.the_entry_pos (Sign.const_space thy) \<^const_name>\<open>pq.qi\<close>);
    fun comes_from t = Option.map #2 (Concept_Type.rewrite_at_head \<^context> t);
    fun at path = comes_from (Concept_Type.apply_views thy path (list_comb (qi, qi_params)));
    val by_header = SOME (Concept_Type.Comes_From_Concept \<^type_name>\<open>pq\<close>);
  in
    check "qi: the clause and the made source"
      (case qi_sources of
        [{origin = Concept_Type.From_Clause pos, path = written, ...},
         {origin = Concept_Type.Made c, path = made, term, ...}] =>
          Position.line_of pos = Option.map (fn l => l + 1) instance_line andalso
          c = \<^const_name>\<open>pq.g\<close> andalso
          at written = SOME (Concept_Type.Comes_From_Clause (\<^const_name>\<open>pq.qi\<close>, pos)) andalso
          at made = by_header andalso comes_from term = by_header
      | _ => false)
  end;
val _ =
  check "qi: the clause written alone"
    (Concept_Type.instance_where_clauses \<^theory> \<^const_name>\<open>pq.qi\<close> =
      Concept_Type.Where_Clauses
        [(["g"], Const (\<^const_name>\<open>pq.g\<close>, \<^typ>\<open>'a pq \<Rightarrow> 'a pg\<close>) $
          Free ("\<S>", \<^typ>\<open>'a pq\<close>))]);
val _ =
  prints \<^theory> (full "pq")
    ["concept 'a pq",
     "  A :: \"'a pm\"",
     "  g :: \"'a pg\" where pm = A\<^bsub>\<S>\<^esub>",
     "instances",
     "- qi: \"'a pq\" where g = g\<^bsub>\<S>\<^esub>",
     "other symbols",
     "  infixl \<open>*\<close> 70    'a \<Rightarrow> 'a \<Rightarrow> 'a  \<leadsto>  pm.mult (pq.A \<S>)",
     "  \<open>_\<dagger>\<close> [1000] 999    'a \<Rightarrow> 'a  \<leadsto>  pg.inv (pq.g \<S>)",
     "  \<open>\<one>\<close>    'a  \<leadsto>  pm.one (pq.A \<S>)"];
\<close>


section \<open>Other symbols\<close>

text \<open>A symbol that stands for no component, as the list of zone D has it: of a definition in
  the block; of an instance.  The list of pr has no reading of * and \<one> through add: the
  symbols of the major parent are read.  A key whose only candidate left is what the type has of
  its own is not listed: * in pg.\<close>

concept 'a pr = "'a pg" + add: "'a pm"

context pg
begin
definition sq :: "'a \<Rightarrow> 'a" (\<open>_\<sharp>\<close> [1000] 999) where "x\<sharp> = x * x"
end

ML \<open>
val _ =
  prints \<^theory> (full "pr")
    (["concept 'a pr = \"'a pg\""] @ pg_components @
     ["  add :: \"'a pm\"",
      "other symbols",
      "  \<open>_\<sharp>\<close> [1000] 999    'a \<Rightarrow> 'a  \<leadsto>  pg.sq \<S>"]);
\<close>

context pm
begin
notation whole (\<open>\<W>\<close>)
end

ML \<open>
val _ =
  prints \<^theory> (full "pm")
    (pm_lines @ pm_instances ("\<W>\<^bsub>\<S>\<^esub>", "\<W>") @
     ["other symbols",
      "  \<open>\<W>\<close>    'a pm  \<leadsto>  pm.whole \<S>"]);
\<close>


section \<open>The same wherever it is asked\<close>

text \<open>The command at the theory, in the block of another concept, and in a proof in a
  block.\<close>

ML \<open>
val thy = \<^theory>;
val expected = printed thy (full "pg");
(*the last text written: context C begin writes the target first*)
fun command_prints label text =
  check ("print_concept " ^ label)
    (case run thy text of (NONE, written as _ :: _) => List.last written = expected | _ => false);
val _ = command_prints "at the theory" "print_concept pg";
val _ = command_prints "by its long name" "print_concept Print_Concept_Test.pg";
val _ = command_prints "in another block" "context pm begin print_concept pg end";
val _ =
  command_prints "in a proof"
    "context pog begin lemma \"x = x\" print_concept pg by simp end";
\<close>


section \<open>Names that name no concept\<close>

ML \<open>
fun refused label text =
  check ("refused: " ^ label)
    (#1 (run thy text) =
      SOME ("Undefined concept: \"" ^ label ^ "\"\nAt command \"print_concept\""));
val _ = refused "foo" "print_concept foo";
val _ = refused "pm.whole" "print_concept pm.whole";
val _ = refused "semigroup" "print_concept semigroup";
\<close>


section \<open>Term bindings\<close>

text \<open>The terms of the block fold its term bindings, and the last lines give each: the
  concept's own and the inherited ones, each name once, as the block reads it; not a binding of a
  clause's where, whose proposition prints with its term.  The same where the option is off or a
  proof binds the name again.\<close>

concept 'a pb = carrier :: "'a set" + zero :: 'a
  + abbrevs ?C = carrier and ?N = "{x \<in> carrier. x \<noteq> zero}"
  + assumes zin: "zero \<in> ?C" and nz: "x \<in> ?N \<Longrightarrow> x \<noteq> zero"
  + assumes local: "?u \<in> carrier" where ?u = "zero"

concept 'a pbc = "'a pb" + unit :: 'a + abbrevs ?C = "carrier - {unit}"
  + assumes u: "unit \<in> ?N" and s: "x \<in> ?N \<Longrightarrow> x \<in> ?C"

ML \<open>
val _ =
  prints \<^theory> (full "pb")
    ["concept 'a pb",
     "  carrier :: \"'a set\"",
     "  zero :: \"'a\"",
     "assumes",
     "  zin: zero \<in> ?C",
     "  nz: x \<in> ?N \<Longrightarrow> x \<noteq> zero",
     "  local: zero \<in> ?C",
     "abbrevs ?C = carrier",
     "        ?N = {x \<in> carrier. x \<noteq> zero}"];
val pbc_lines =
  ["concept 'a pbc = \"'a pb\"",
   "  carrier :: \"'a set\"",
   "  zero :: \"'a\"",
   "  unit :: \"'a\"",
   "assumes",
   "  u: unit \<in> ?N",
   "  s: x \<in> ?N \<Longrightarrow> x \<in> ?C",
   "abbrevs ?C = carrier - {unit}",
   "        ?N = {x \<in> carrier. x \<noteq> zero}"];
val _ = prints \<^theory> (full "pbc") pbc_lines;
fun pbc_prints label text =
  check ("print_concept pbc " ^ label)
    (case run \<^theory> text of
      (NONE, written as _ :: _) => List.last written = cat_lines pbc_lines
    | _ => false);
val _ = pbc_prints "with the option off" "declare [[show_term_bindings = false]] print_concept pbc";
val _ =
  pbc_prints "where a proof binds ?C"
    ("context pb begin lemma \"x = x\" proof - let ?C = \"{zero}\" print_concept pbc " ^
      "show ?thesis by simp qed end");
\<close>


section \<open>The parts as data\<close>

text \<open>Each component's constant, the concept declaring it, and its symbols, apart (for TAT).\<close>

ML \<open>
val {components, ...} = Concept_Print.print_of thy (full "pg");
val _ = check "constants"
  (map #const components =
    [\<^const_name>\<open>pm.carrier\<close>, \<^const_name>\<open>pm.mult\<close>, \<^const_name>\<open>pm.one\<close>,
     \<^const_name>\<open>pg.inv\<close>]);
val _ = check "concepts"
  (map #concept components =
    [(full "pm"), (full "pm"), (full "pm"), (full "pg")]);
val _ = check "symbols"
  (map (map (fn p => clean (fn () => string_of p)) o #symbols) components =
    [[], ["(infixl \"*\<^bsub>\<S>\<^esub>\" 70)"], ["(\"\<one>\<^bsub>\<S>\<^esub>\")"],
     ["(\"_\<dagger>\<^bsub>\<S>\<^esub>\" [1000] 999)"]]);
val _ = check "the components of the type layer"
  (map (fn {name, parent, where_, ...} => (name, parent, length where_))
      (Concept_Type.components thy (full "pog")) =
    [("carrier", NONE, 0), ("mult", NONE, 0), ("one", NONE, 0), ("inv", NONE, 0),
     ("lo", NONE, 0), ("ord", SOME ([\<^typ>\<open>'a\<close>], (full "prel")), 1),
     ("norm", NONE, 0), ("both", SOME ([\<^typ>\<open>'a\<close>], (full "prel")), 2)]);
\<close>

ML \<open>
val _ =
  if null (! failures) then ()
  else error (cat_lines ("Print_Concept_Test: failed:" :: ! failures));
\<close>

end
