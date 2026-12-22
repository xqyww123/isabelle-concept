(*what the command concept says of headers that are wrong, compared with a recorded report*)
theory Command_Errors_Test
  imports Command_Test
begin

text \<open>the report that the last command of this theory compares its own with\<close>
external_file \<open>command_errors.expected\<close>

text \<open>a concept without a type of its own has no rule equality: the name is free for an
  assumption that the user writes\<close>
concept 'a cge = "'a comm_group" + assumes equality: "x \<in> carrier \<Longrightarrow> x = x"

text \<open>concepts of this theory, for the names that a block of the declaring theory may not
  declare again\<close>
concept 'a m2 = c2 :: "'a set" + assumes closed2: "x \<in> c2 \<Longrightarrow> x \<in> c2"
concept 'a g2 = "'a m2" + i2 :: "'a \<Rightarrow> 'a"
concept 'a og5 = "'a g2" + ord: "'a order" where carrier = c2 + b5 :: 'a
concept 'a cg2 = "'a g2" + assumes comm2: "x \<in> c2 \<Longrightarrow> i2 x \<in> c2"
concept 'a cog5 = "'a og5" + assumes cg: "cg2 (og5.g2 \<S>)"

ML \<open>
  val thy = \<^theory>;
  val lines = Unsynchronized.ref ([]: string list);
  fun say s = lines := s :: ! lines;
  (*the file of a position by its base name, wherever the session lies*)
  fun base_file_names s =
    (case first_field " of \"" s of
      NONE => s
    | SOME (front, back) =>
        (case first_field "\"" back of
          NONE => s
        | SOME (path, rest) =>
            front ^ " of \"" ^ List.last (String.fields (fn c => c = #"/") path) ^ "\"" ^
              base_file_names rest));
  (*a text as a user writes it, in this theory (run_in): its warnings, then its errors or
    "no error"*)
  fun outcome text =
    let val (result, seen) = with_warnings (fn () => run_in thy text) in
      maps (fn w => split_lines (base_file_names ("warning: " ^ w))) seen @
        split_lines (base_file_names result)
    end;
  fun show text result = say ("  " ^ text ^ "\n    " ^ space_implode "\n    " result);
  fun try_command text = show text (outcome ("concept " ^ text));
  fun try_text text = show text (outcome text);
  val _ = say "== errors";
  val _ = List.app try_command
   ["'a e1 = \"'a group\" + assumes a: \"x = x\" and b: \"y = y\" and a: \"z = z\"",
    "'a e2 = \"'a ordered_group\" + assumes ordered_group: \"x = (x :: 'a)\"",
    "'a e3 = \"'a group\" + o: \"'a order\" where carrier = carrier + assumes o: \"x = (x :: 'a)\"",
    "'a e4 = \"'a group\" + f :: 'a + assumes equality: \"x = (x :: 'a)\"",
    "'a e5 = \"'a group\" + assumes a: \"e5 \<S>\"",
    "'a e6 = \"'a group\" + assumes fin: \"finite UNIV\"",
    "'a e7 = \"'a group\" + assumes a: \"\<forall>f :: 'b \<Rightarrow> 'b. f = f\"",
    "'a e8 = \"'a group\" + assumes a: \"PROP P\"",
    "'a e9 = \"'a group\" + assumes a: \"x = x\" (is \"?P\")",
    "'a e10 = \"('a, 'm) group_scheme\"",
    "'a e11 = \"'a set\"",
    "'a e12 = \"'a group\" + x :: 'a where a = b",
    "'a e13 = \"'a group\" + o: \"'a order\" (infixl \"+\" 65) where carrier = carrier",
    "'a e13s = \"'a group\" + w :: 'a (structure)",
    "'a e14 = \"'a group\" + assumes a: \"?x = (?x :: 'a)\"",
    "'a e15 = \"'a group\" + assumes a: \"mult _ one = one\"",
    "'a e16 = \"'a group\" + assumes a: \"\<forall>x. mult x one = x\"",
    "'a e17 = \"'a group\" + assumes a: \"\<S> = x\"",
    "'a e18 = \"'a group\" + assumes a: \"x = x\" and \"y = y\"",
    "'a e19 = \"'a group\" + assumes a: \"x = x\" and [simp]: \"y = y\"",
    "'a e20 = \"'a group\" + assumes a: \"x = x\" and",
    "'a e21 = \"'a group\" + assumes \"x = x\"",
    "'a e22",
    "'a e23 = assumes a: \"x = x\"",
    "'a e24 = \"'a group\" + assumes a: \"x = x\" + x :: nat",
    "'a e25 = \"'a group\" + \"'a order\"",
    "'a e26 = \"'a group\" where carrier = carrier",
    "'a e27 = \"'a group\" + x.y :: nat",
    "'a e28 = \"'a group\" + o: \"'a order\" where a = b c",
    "'a e33 = \"'a group\" + group: \"'a group\" where carrier = carrier",
    "'a e34 = \"'a group\" + group :: 'a",
    "'a e35 = \"'a group\" + equality: \"'a group\" where carrier = carrier",
    "'a e36 = \"'a group\" + equality :: 'a",
    "'a e37 = equality: \"'a group\"",
    "'a e38 = \"'a group\" + equality: \"'a order\" where carrier = carrier le = \"(=)\"",
    "'a e39 = \"'a group\" + o: \"'a order\" where foo = carrier",
    (*item_rules, reserved: refused for an assumption and for a parent with a qualifier, with or
      without a type of its own (e51, like e38), not for a field*)
    "'a e47 = \"'a group\" + assumes item_rules: \"x = (x :: 'a)\"",
    "'a e48 = \"'a group\" + assumes item_rules: \"comm_group \<S>\"",
    "'a e49 = \"'a group\" + item_rules: \"'a order\" where carrier = carrier",
    "'a e50 = \"'a group\" + item_rules :: 'a",
    "'a e51 = \"'a group\" + item_rules: \"'a order\" where carrier = carrier le = \"(=)\"",
    (*the option no_type_reuse misspelt, and another word in its place: no keyword*)
    "(no_type_reus) 'a e52 = \"'a group\"",
    "(overloaded) 'a e53 = \"'a group\"",
    (*the naming rules R1 to R4, each marked where the name is written*)
    "'a e54 = \"'a group\" + e54 :: 'a",
    "'a mult = \"'a group\"",
    "'a others = \"'a group\"",
    "'a monoid = \"'a group\""];
  (*across lines, so that the line of a mark tells where it falls: Bad syntax marks the first
    token of the smallest construct that cannot be read, or the first token that nothing can
    follow.  e42: no + before assumes; e43: an assumption without a name, marked at its
    proposition; e44: a right-hand side of two tokens, marked at the second; e45: a clause
    without its value, marked at its path, not at the + after it; e46: an assumption of two
    propositions whose name comes again*)
  val _ = List.app try_command
   ["'a e29 = \"'a group\" + assumes a: \"x = x\"\n and b: \"y = y\"\n and a: \"z = z\"",
    "'a e30 = \"'a group\" + assumes a: \"x = x\"\n and \"y = y\"",
    "'a e31 = \"'a group\" + assumes a: \"x = (x :: 'a)\" begin end",
    "'a e32 = \"'a group\" + assumes a: \"x = (x :: 'a)\" where carrier = carrier",
    "'a e40 = \"'a group\"\n + group: \"'a group\" where carrier = carrier",
    "'a e41 = \"'a group\"\n + equality: \"'a group\" where carrier = carrier",
    "'a e42 = \"'a group\"\n assumes a: \"x = x\"",
    "'a e43 = \"'a group\" + assumes\n \"x = x\"\n and b: \"y = y\"",
    "'a e44 = \"'a group\" + o: \"'a order\" where carrier = carrier\n carrier\n + f :: nat",
    "'a e45 = \"'a group\" + o: \"'a order\" where carrier = carrier le\n + f :: nat",
    "'a e46 = \"'a group\" + assumes a: \"x = x\" \"y = y\"\n and a: \"z = z\""];
  (*the for at the end of an assumes clause (ai-artifacts/CONCEPT_DESIGN_A_DECLARATION.md 1.4,
    1.6 and 12.1; numbered as in design.md 6.2 and 8 in
    ai-artifacts/concept_A_header_for_design_2026-12-12), across lines where a
    mark falls.  f1a: the x of a has no type without the for that f1b gives it.  Bad syntax:
    f2, f3, a for before any assumption; f4, an assumption after the for, marked at the colon
    after its name, which is read as a variable; f5, a clause without +; f6, an item after a
    clause, marked at the item; f6b, a for after an item.  Isabelle's own texts: f7a, f7b, the
    list of variables; f8a, f8b, a variable twice.  f9: a type variable written in the for; f10:
    a type that the for leaves open, as without it; f12: a name again in another clause;
    f13a to f13d: (structure) on a variable of the for, in f13d of the type of a refinement,
    an abbreviation of a concept type; f15: the name of the concept as a variable of the for,
    which e5 refuses without it; f16: (is ...)*)
  val _ = say "\n== the for of an assumes clause";
  val _ = List.app try_command
   ["'a f1a = \"'a group\" + assumes a: \"x = x\" and b: \"x + (1::nat) = 2\"",
    "'a f1b = \"'a group\" + assumes a: \"x = x\" and b: \"x + (1::nat) = 2\" for x",
    "'a f2 = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes\n for x a: \"0 \<le> norm x\"",
    "'a f3 = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes\n for x",
    "'a f4 = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm x\" for x\n and b\n : \"norm x = norm x\"",
    "'a f5 = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm x\" for x\n assumes b: \"norm x = norm x\"",
    "'a f6 = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm x\"\n +\n y :: nat",
    "'a f6b = \"'a group\" + norm :: \"'a \<Rightarrow> nat\"\n for x",
    "'a f7a = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm x\" for\n begin end",
    "'a f7b = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm x\" for x ::\n begin end",
    "'a f8a = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm x\" for x and x",
    "'a f8b = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm x\" for x x",
    "'a f9 = \"'a group\" + assumes a: \"x = x\" for x :: 'b",
    "'a f10 = \"'a group\" + assumes a: \"length xs = 0\" for xs",
    "'a f12 = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm x\"\n + assumes a: \"norm x = norm x\" for x",
    "'a f13a = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm x\" for G :: \"'a group\"\n (structure)",
    "'a f13b = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm x\" for H :: \"'a set\"\n (structure)",
    "'a f13c = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm x\" for G\n (structure)",
    "'a f13d = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm x\" for G :: \"'a comm_group\"\n (structure)",
    "'a f15 = \"'a group\" + assumes a: \"f15 \<S>\" for f15",
    "'a f16 = \"'a group\" + assumes a: \"x = x\" (is \"?P\") for x :: 'a",
    (*the where of an assumes clause: before the for; without a binding*)
    "'a w1 = \"'a group\" + assumes a: \"?y = x\" where ?y = x\n for x :: 'a",
    "'a w2 = \"'a group\" + assumes a: \"x = x\" for x :: 'a where\n begin end"];
  (*concept facts inside a conjunction in an assumption (CONCEPT_DESIGN_D_NOTATION.md 3.2,
    12.3): a warning, an error in strict mode.  One fact beside a free variable, which closing
    would put under a quantifier; two facts*)
  val _ = say "\n== concept facts inside a conjunction";
  val _ = List.app try_command
   ["'a cj1 = \"'a group\" + assumes c: \"comm_group \<S> \<and> x = (x :: 'a)\"",
    "'a cj2 = \"'a group\" + assumes c: \"comm_group \<S> \<and> group \<S>\""];
  val _ = List.app try_text
   ["declare [[concept_strict_mode]] concept 'a cj3 = \"'a group\" + assumes c: \"comm_group \<S> \<and> x = (x :: 'a)\"",
    "declare [[concept_strict_mode]] concept 'a cj4 = \"'a group\" + assumes c: \"comm_group \<S> \<and> group \<S>\""];
  (*a name that the concept has by its declaration, declared again in a block of the theory
    that declares the concept: a lemma, on a line of its own, with the name of the rule of a
    parent or of equality, or of an assumption; a constant with the name of the view of the
    major parent where the concept has one, and where it has none.  The reserved name
    item_rules, for a lemma and for an instance in the concept; the name of C.q.concept, which
    a user cannot write*)
  val _ = say "\n== names declared again in a block";
  val _ = List.app try_text
   ["context og5 begin\nlemma g2: \"og5 \<S>\" by (rule og5_axiom) end",
    "context og5 begin\nlemma ord: \"og5 \<S>\" by (rule og5_axiom) end",
    "context m2 begin\nlemma equality: \"m2 \<S>\" by (rule m2_axiom) end",
    "context cg2 begin\nlemma equality: \"cg2 \<S>\" by (rule cg2_axiom) end",
    "context m2 begin\nlemma closed2: \"m2 \<S>\" by (rule m2_axiom) end",
    "context cge begin\nlemma equality: \"cge \<S>\" by (rule cge_axiom) end",
    "context cog5 begin\nlemma cg: \"cog5 \<S>\" by (rule cog5_axiom) end",
    "context og5 begin definition g2 :: nat where \"g2 = 0\" end",
    "context og5 begin abbreviation g2 :: nat where \"g2 \<equiv> 0\" end",
    "context g2 begin definition m2 :: nat where \"m2 = 0\" end",
    "context cg2 begin definition g2 :: nat where \"g2 = 0\" end",
    "context m2 begin definition truncate :: nat where \"truncate = 0\" end",
    "context m2 begin\nlemma item_rules: \"m2 \<S>\" by (rule m2_axiom) end",
    "concept_instance (in m2) item_rules: m2 where c2 = A if s: \"A \<subseteq> m2.c2 \<S>\" for A :: \"'a set\" sorry",
    "context og5 begin\nlemma ord.concept: \"og5 \<S>\" by (rule og5_axiom) end"];
  (*in a block of another theory the facts have other full names: a lemma with the name of a
    fact of the declaration hides it, a warning; an error in strict mode.  No warning for a
    lemma of an earlier block, for a lemma without a name, nor where the concept has no such
    fact.  The constant of the view and the name item_rules are refused there too*)
  val _ = say "\n== names declared again in a block of another theory";
  val _ = List.app try_text
   ["context ordered_group begin\nlemma group: \"ordered_group \<S>\" by (rule ordered_group_axiom) end",
    "context ordered_group begin\nlemma ord: \"ordered_group \<S>\" by (rule ordered_group_axiom) end",
    "context monoid begin\nlemma equality: \"monoid \<S>\" by (rule monoid_axiom) end",
    "context comm_group begin\nlemma equality: \"comm_group \<S>\" by (rule comm_group_axiom) end",
    "context monoid begin\nlemma closed: \"monoid \<S>\" by (rule monoid_axiom) end",
    "context monoid begin\nlemma unit: \"monoid \<S>\" by (rule monoid_axiom) end",
    "context cog begin\nlemma cg: \"cog \<S>\" by (rule cog_axiom) end",
    "context pointed begin\nlemma short_names: \"pointed \<S>\" by (rule pointed_axiom) end",
    "context monoid begin\nlemma \"monoid \<S>\" by fact end",
    "declare [[concept_strict_mode]] context ordered_group begin\nlemma group: \"ordered_group \<S>\" by (rule ordered_group_axiom) end",
    "context ordered_group begin definition group :: nat where \"group = 0\" end",
    "context ordered_group begin abbreviation group :: nat where \"group \<equiv> 0\" end",
    "context group begin definition monoid :: nat where \"monoid = 0\" end",
    "context comm_group begin definition group :: nat where \"group = 0\" end",
    "context monoid begin definition truncate :: nat where \"truncate = 0\" end",
    "context monoid begin\nlemma item_rules: \"monoid \<S>\" by (rule monoid_axiom) end"];
  (*what a block refuses, and how the block is shown*)
  val _ = say "\n== commands that a block refuses";
  val _ = List.app try_text
   ["context m2 begin global_interpretation semigroup \"(+) :: nat \<Rightarrow> nat \<Rightarrow> nat\" by unfold_locales (rule add.assoc) end",
    "context m2 begin sublocale semigroup \"(+) :: nat \<Rightarrow> nat \<Rightarrow> nat\" by unfold_locales (rule add.assoc) end"];
  val _ = say "\n== the block as it is shown";
  val _ =
    say (Protocol_Message.clean_output
      (Pretty.string_of (Pretty.chunks (Local_Theory.pretty (Named_Target.init_cmd [] ("og5", Position.none) thy)))));
  (*the name of an instance that is no member of a family, at line 2: never that of a concept,
    of this theory or another; that of a locale is free*)
  val _ = say "\n== the name of an instance";
  val _ =
    ["monoid", "og5", "semigroup", "x"] |> List.app (fn x =>
      show x
        [(Concept_Package.check_instance_name (Binding.make (x, Position.line 2)) \<^context>;
          "no error")
         handle ERROR msg => Protocol_Message.clean_output msg]);
  (*the name of a family: the same test*)
  val _ = say "\n== the name of a family";
  val _ =
    ["monoid", "z"] |> List.app (fn x =>
      show x
        [(Concept_Package.check_family_name (Binding.make (x, Position.line 2)) \<^context>;
          "no error")
         handle ERROR msg => Protocol_Message.clean_output msg]);
  val report = cat_lines (rev (! lines)) ^ "\n";
  fun file name = Path.append (Resources.master_directory thy) (Path.basic name);
  val _ = File.write (file "command_errors.out") report;
  (*the report is the expected one, line by line*)
  val expected = File.read (file "command_errors.expected");
  val _ =
    if report = expected then ()
    else
      error ("command_errors.out differs from command_errors.expected; the first lines that differ:\n" ^
        (case find_first (op <>) (ListPair.zip (split_lines expected, split_lines report)) of
          SOME (e, r) => "  expected: " ^ e ^ "\n  got:      " ^ r
        | NONE => "  the number of lines"));
\<close>

text \<open>a lemma of a block that hides a fact of the declaration: a warning in a visible context, none
  in one that is not visible\<close>
ML \<open>
  fun hiding visible =
    let
      val lthy =
        Named_Target.init_cmd [] ("ordered_group", Position.none) \<^theory>
        |> Context_Position.set_visible visible;
    in
      length (#2 (with_warnings (fn () =>
        Local_Theory.note ((Binding.name "group", []), @{thms refl}) lthy)))
    end;
  val _ = \<^assert> (hiding true = 1);
  val _ = \<^assert> (hiding false = 0);
\<close>

end
