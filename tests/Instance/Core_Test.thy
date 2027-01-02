(*tests of the first increment of the core of the command concept_instance*)
theory Core_Test
  imports Concept.Concept
begin

ML_file "../thread_messages.ML"

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
    and assoc: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> z \<in> carrier \<Longrightarrow> mult (mult x y) z = mult x (mult y z)"
    and unit [simp]: "one \<in> carrier" "x \<in> carrier \<Longrightarrow> mult one x = x" "x \<in> carrier \<Longrightarrow> mult x one = x"
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
  + assumes inv_closed: "x \<in> carrier \<Longrightarrow> inv x \<in> carrier"
    and l_inv: "x \<in> carrier \<Longrightarrow> mult (inv x) x = one"

ML \<open>
  (*what the two stages of concept_instance leave: the number of subgoals, and how many of them
    say that a concept holds of a structure*)
  fun left (n, k) ctxt st =
    let
      val thy = Proof_Context.theory_of ctxt;
      val goals = Thm.prems_of st;
      fun concept_goal goal =
        (case try (HOLogic.dest_Trueprop o Logic.strip_assums_concl) goal of
          SOME (Const (c, _) $ _) =>
            c = Concept_Type.base_name thy orelse is_some (Concept_Package.get_concept thy c)
        | _ => false);
    in
      (*a method is run once on a dummy goal when its text is read*)
      if Thm.prop_of st aconv Thm.prop_of (Goal.protect 0 Drule.dummy_thm) then all_tac st
      else if length goals = n andalso length (filter concept_goal goals) = k then all_tac st
      else
        error ("Unexpected subgoals (" ^ string_of_int (length goals) ^ ", of them " ^
          string_of_int (length (filter concept_goal goals)) ^ " on concepts):\n" ^
          cat_lines (map (Protocol_Message.clean_output o Syntax.string_of_term ctxt) goals) ^
          "\nstate: " ^ Protocol_Message.clean_output (Syntax.string_of_term ctxt (Thm.prop_of st)))
    end;
  (*the subgoals are stated on the given values: none mentions the constant*)
  fun without c st =
    if exists (Term.exists_Const (fn (c', _) => c' = c)) (Thm.prems_of st)
    then error ("A subgoal mentions " ^ c) else all_tac st;
  (*no subgoal has the premise True*)
  fun no_true_premise st =
    if exists (exists (fn p => p aconv \<^prop>\<open>True\<close>) o Logic.strip_assums_hyp) (Thm.prems_of st)
    then error "A subgoal has the premise True" else all_tac st;
  fun const_type thy c = Logic.unvarifyT_global (Sign.the_const_type thy c);

  (*a text as a test compares it: each position mark as the plans write it; with the places
    that the marks name, in their order: a line of the text of a command, or a line of a file*)
  fun marks s =
    (case first_field " (line " s of
      SOME (front, rest) =>
        (case first_field ")" rest of
          SOME (place, back) =>
            let val (text, places) = marks back
            in (front ^ "\226\140\130" ^ text, place :: places) end
        | NONE => (s, []))
    | NONE => (s, []));
  val places_of = #2 o marks;
  (*the place where a constant is defined*)
  fun defined_at thy c =
    places_of (Protocol_Message.clean_output
      (Position.here (Name_Space.the_entry_pos (Sign.const_space thy) c)));
  val shown_text = Protocol_Message.clean_output;
  (*the errors of the commands of a text, which are run from the theory, with their positions*)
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
  (*the state that the commands of a text leave, which are run from the theory*)
  fun state_after thy text =
    fold Toplevel.command_exception
      (Outer_Syntax.parse_text thy (fn () => {skip_theory = false, theory = thy})
        Position.start text)
      (Toplevel.make_state (SOME (Context.Theory thy)));
  (*the subgoals that the commands of a text leave: of a declaration, what it hands to the
    user*)
  fun goals_of thy text =
    let val {context = ctxt, goal, ...} = Proof.goal (Toplevel.proof_of (state_after thy text))
    in map (shown_text o Syntax.string_of_term ctxt) (Thm.prems_of goal) end;
  (*the one subgoal of a declaration, the text after concept_instance*)
  fun the_goal thy s =
    (case goals_of thy ("concept_instance " ^ s) of
      [goal] => goal
    | goals => error ("Unexpected subgoals:\n" ^ cat_lines goals));
  (*what f does, with the warnings and the lines written meanwhile that begin so*)
  fun capturing prefix f x =
    let
      val ((result, warnings), writelns) =
        Thread_Messages.writelns (fn () => Thread_Messages.warnings (fn () => f x));
    in (result, filter (String.isPrefix prefix) (warnings @ writelns)) end;
  fun destruction_names thy c = map #1 (#destructions (the (Concept_Package.instance_facts thy c)));
  fun sources thy c = #sources (the (Concept_Type.get_instance thy c));
  (*the terms of the sources of c at a path*)
  fun sources_at thy c path =
    map_filter (fn {path = path', term, ...} => if path' = path then SOME term else NONE)
      (sources thy c);
\<close>


section \<open>A global instance without parameters\<close>

text \<open>The type argument of the concept is not written: the where clauses determine it.  The
  user gets the axioms of a monoid but the two that say an element is in UNIV, which become True,
  and nothing on the predicate concept.  The premises that an element is in UNIV are gone too.\<close>

concept_instance zint: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  apply (tactic \<open>without "Core_Test.zint"\<close>)
  apply (tactic \<open>no_true_premise\<close>)
  by (auto simp: algebra_simps)

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>zint\<close> = \<^typ>\<open>int monoid\<close>);
  val _ = \<^assert> (null (destruction_names thy \<^const_name>\<open>zint\<close>));
\<close>

text \<open>the fact is on the name of the instance and is a safe introduction rule\<close>
lemma "monoid zint" by (rule zint)
lemma "monoid zint" by safe
lemma "concept zint \<Longrightarrow> monoid zint" by (rule zint.of_concept)
lemma "monoid.mult zint = (+)" by simp
lemma "monoid.carrier zint = UNIV" by simp

text \<open>An axiom whose premise becomes False, as x \<notin> UNIV does, is not left to the user.\<close>

concept 'a outm = "'a monoid" + osh :: "'a \<Rightarrow> 'a"
  + assumes osh_out: "x \<notin> carrier \<Longrightarrow> osh x = x"

concept_instance zo: outm
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  osh = "\<lambda>x. x + 1" (transparent)
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  apply (tactic \<open>no_true_premise\<close>)
  by (auto simp: algebra_simps)


section \<open>An instance of a concept with a major parent, from scratch\<close>

text \<open>The part of the major parent is taken apart too: the axioms of a monoid and of a group,
  read on the given values, but the three that say an element is in UNIV.\<close>

concept_instance zg: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  apply (tactic \<open>left (4, 0) \<^context>\<close>)
  apply (tactic \<open>without "Core_Test.zg"\<close>)
  by (auto simp: algebra_simps)

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>zg\<close> = \<^typ>\<open>int group\<close>);
\<close>

lemma "group zg" by (rule zg)
lemma "concept zg \<Longrightarrow> group zg" by (rule zg.of_concept)
lemma "monoid.carrier (group.monoid zg) = UNIV" by simp
lemma "group.inv zg = uminus" by simp

text \<open>The trigger offers Sledgehammer the equation of a field by its name x.f, where the
  instance has one (6.4).  A selector equation by a name that is read back, written on the rule
  of a view, which the trigger does not print, is read back too.\<close>

ML \<open>
  val _ =
    \<^assert> (Sledgehammer_MePo.mepo_suggested_facts_with_origin \<^context>
        (Sledgehammer_Commands.default_params \<^theory> []) 20 NONE []
        \<^prop>\<open>group.inv zg x = - x\<close> []
      |> exists (fn (((name, _), _), origin) =>
        origin = Sledgehammer_MePo.From_Trigger andalso name = "zg.inv"));
\<close>

lemma "group.inv zg x = - x" by (metis [[concept_selector "group.inv zg"]])
lemma "monoid.carrier (group.monoid zg) = UNIV"
  by (metis group.monoid[OF zg, concept_selector monoid.carrier])


section \<open>A global instance with a for variable and a condition\<close>

concept_instance capped: monoid
  where carrier = "{0..n}" (transparent)  mult = "max" (transparent)  one = "0" (transparent)
  if nonneg: "0 \<le> n"
  for n :: int
  using nonneg by (auto simp: max_def)

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>capped\<close> = \<^typ>\<open>int \<Rightarrow> int monoid\<close>);
  val _ = \<^assert> (destruction_names thy \<^const_name>\<open>capped\<close> = ["nonneg"]);
\<close>

text \<open>on the name of the instance is the equivalence with the condition; the rule from the
  condition has no name and is an introduction rule that is not safe\<close>
lemma "monoid (capped n) \<longleftrightarrow> 0 \<le> n" by (rule capped)
lemma "concept (capped n) \<Longrightarrow> 0 \<le> n" by (rule capped.nonneg)
lemma "concept (capped n) \<Longrightarrow> monoid (capped n)" by (rule capped.of_concept)
lemma "0 \<le> n \<Longrightarrow> monoid (capped n)" by blast
ML \<open>
  (*safe steps do not use it: for an instance without a condition they do, see zint*)
  val _ =
    \<^assert> (not (can (Goal.prove \<^context> ["n"] [] \<^prop>\<open>0 \<le> n \<Longrightarrow> monoid (capped n)\<close>)
      (fn {context, ...} => safe_tac context)));
\<close>
lemma "monoid.carrier (capped n) = {0..n}" by simp

text \<open>The trigger offers the equation of a field by its name also where the goal names the
  parameter otherwise: concept_selector gives the same theorem up to the names of its schematic
  variables.\<close>

ML \<open>
  val _ =
    \<^assert> (Sledgehammer_MePo.mepo_suggested_facts_with_origin \<^context>
        (Sledgehammer_Commands.default_params \<^theory> []) 20 NONE []
        \<^prop>\<open>\<forall>k. x \<in> monoid.carrier (capped k) \<longrightarrow> x \<le> k\<close> []
      |> exists (fn (((name, _), _), origin) =>
        origin = Sledgehammer_MePo.From_Trigger andalso name = "capped.carrier"));
\<close>


section \<open>A condition that is a structure of a concept type\<close>

text \<open>The clause K: "'a monoid" stands for the parameter K and the condition monoid K.  The
  parameter comes before the for variable.\<close>

concept_instance opp: monoid
  where carrier = "monoid.carrier K" (transparent)  mult = "\<lambda>x y. monoid.mult K y x" (transparent)  one = "monoid.one K" (transparent)
  if K: "'a monoid"
  for tag :: nat
  using K by (auto simp: monoid.closed monoid.assoc)

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (const_type thy \<^const_name>\<open>opp\<close> = \<^typ>\<open>'a monoid \<Rightarrow> nat \<Rightarrow> 'a monoid\<close>);
  val _ = \<^assert> (destruction_names thy \<^const_name>\<open>opp\<close> = ["K"]);
\<close>

lemma "monoid (opp M t) \<longleftrightarrow> monoid M" by (rule opp)
lemma "concept (opp M t) \<Longrightarrow> monoid M" by (rule opp.K)
lemma "concept (opp M t) \<Longrightarrow> monoid (opp M t)" by (rule opp.of_concept)
lemma "monoid M \<Longrightarrow> monoid (opp M t)" by blast
lemma "monoid.mult (opp M t) x y = monoid.mult M y x" by simp


section \<open>An instance in a concept\<close>

text \<open>With the target written at the command.  The values are written on the structure of the
  host: the short names of its fields are not read in a where clause yet.\<close>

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
  apply (tactic \<open>left (7, 0) \<^context>\<close>)
  by (simp_all add: closed one_in inv_in subsetD[OF subset]
    monoid.assoc[OF group.monoid[OF group_axiom]] group.monoid[OF group_axiom]
    group.l_inv[OF group_axiom])

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert> (const_type thy \<^const_name>\<open>group.sub\<close> =
      \<^typ>\<open>'a group \<Rightarrow> 'a set \<Rightarrow> 'a group\<close>);
  val _ =
    \<^assert> (destruction_names thy \<^const_name>\<open>group.sub\<close> =
      ["ambient", "closed", "one_in", "inv_in", "subset"]);
\<close>

text \<open>the destruction lemmas, the predicate of the host first; the equivalence on the name of
  the instance, the predicate of the host in front\<close>
lemma "concept (group.sub G H) \<Longrightarrow> group G" by (rule group.sub.ambient)
lemma "concept (group.sub G H) \<Longrightarrow> x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult (group.monoid G) x y \<in> H"
  by (rule group.sub.closed)
lemma "concept (group.sub G H) \<Longrightarrow> monoid.one (group.monoid G) \<in> H" by (rule group.sub.one_in)
lemma "concept (group.sub G H) \<Longrightarrow> H \<subseteq> monoid.carrier (group.monoid G)"
  by (rule group.sub.subset)
lemma "concept (group.sub G H) \<Longrightarrow> group (group.sub G H)" by (rule group.sub.of_concept)
lemma "group (group.sub G H) \<longleftrightarrow>
    group G \<and> (\<forall>x y. x \<in> H \<longrightarrow> y \<in> H \<longrightarrow> monoid.mult (group.monoid G) x y \<in> H) \<and>
    monoid.one (group.monoid G) \<in> H \<and> (\<forall>x. x \<in> H \<longrightarrow> group.inv G x \<in> H) \<and>
    H \<subseteq> monoid.carrier (group.monoid G)"
  by (rule group.sub)
lemma
  assumes "group G" and "\<forall>x y. x \<in> H \<longrightarrow> y \<in> H \<longrightarrow> monoid.mult (group.monoid G) x y \<in> H"
    and "monoid.one (group.monoid G) \<in> H" and "\<forall>x. x \<in> H \<longrightarrow> group.inv G x \<in> H"
    and "H \<subseteq> monoid.carrier (group.monoid G)"
  shows "group (group.sub G H)"
  using assms by blast
lemma "monoid.carrier (group.monoid (group.sub G H)) = H" by simp
lemma "group.inv (group.sub G H) = group.inv G" by simp

text \<open>In the block of the concept, the part of the major parent taken from the host.  The
  instance has no condition: its rule from the predicate of the host is safe.

  The equation of the part with its source has the conditions concept (group.same \<S>) and
  concept \<S>: the first is a fact of the context of the obligation, the second comes of the
  assumption of the block.  So the part is said of the host, which the second stage proves by
  the rule of the view, and the two axioms of a group are left.\<close>

context group begin
concept_instance same: "'a group"
  where monoid = "\<S>" (transparent)  inv = "group.inv \<S>" (transparent)
  apply (tactic \<open>left (2, 0) \<^context>\<close>)
  by (simp_all add: group.inv_closed group.l_inv group_axiom)

text \<open>what the instance declares holds in the rest of the block too: its rule as a safe
  introduction rule, and in the intro table\<close>
lemma "group (group.same \<S>)" by safe
lemma "group (group.same \<S>)" by concept_fact
end

text \<open>Written whole from the host: the goal at the top is closed from group \<S>, and nothing is
  left; same, whose field inv is written apart, leaves two.\<close>

concept_instance (in group) same': group = "\<S>" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

lemma "group (group.same G) \<longleftrightarrow> group G" by (rule group.same)
lemma "group G \<Longrightarrow> group (group.same G)" by safe
lemma "concept (group.same G) \<Longrightarrow> group G" by (rule group.same.ambient)

text \<open>the instance holds only where its host does: the type layer has that implication for
  the source of the instance\<close>
ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (exists (is_some o #forward) (sources thy \<^const_name>\<open>group.same\<close>));
  val _ = \<^assert> (destruction_names thy \<^const_name>\<open>group.same\<close> = ["ambient"]);
\<close>


section \<open>A part taken from an instance\<close>

text \<open>The part of the major parent is rewritten to its source.  What is said of the source,
  here monoid zint, has a rule, the fact of zint: it is left to the second stage, which proves
  it.  The user gets the axioms of the group alone, the one on UNIV gone.\<close>

concept_instance zg2: "int group"
  where monoid = zint (transparent)  inv = "uminus" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by simp_all

lemma "group zg2" by (rule zg2)
lemma "group.monoid zg2 = zint" by simp
lemma "monoid.carrier (group.monoid zg2) = UNIV" by simp

text \<open>The type argument of the concept is not written: the clause on the monoid part
  determines it.\<close>

concept_instance zg6: group
  where monoid = zint (transparent)  inv = "uminus" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by simp_all

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>zg6\<close> = \<^typ>\<open>int group\<close>);
\<close>


section \<open>Equal subgoals\<close>

text \<open>Two views give the same axiom on the same values: the user gets it once.\<close>

concept 'a order = carrier :: "'a set" + le :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes refl: "x \<in> carrier \<Longrightarrow> le x x"
concept 'a two_orders = carrier :: "'a set" + rel :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + a: "'a order" where carrier = carrier  le = rel
  + b: "'a order" where carrier = carrier  le = rel

concept_instance natle: two_orders
  where carrier = "UNIV :: nat set" (transparent)  rel = "(\<le>)" (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by simp

lemma "two_orders natle" by (rule natle)
lemma "order.le (two_orders.b natle) = (\<le>)" by simp


section \<open>The complaints\<close>

type_synonym 'a cg = "'a group"
concept_family fam

ML \<open>
  val thy = \<^theory>;
  fun check actual expected =
    let val (text, _) = marks actual in
      if text = expected then ()
      else error ("Expected:\n" ^ expected ^ "\nUnexpected text:\n" ^ text)
    end;
  (*the complaint of a declaration: of the command on this text*)
  fun error_of s = complaint thy ("concept_instance " ^ s);
  val fields = " where carrier = \"UNIV :: int set\"  mult = \"(+)\"  one = \"0\"";

  (*an if clause that is a type, but not that of a concept as it is written*)
  val _ = check (error_of ("e: monoid" ^ fields ^ " if x: \"nat set\""))
    ("x: \"nat set\"⌂ is not a valid assumption. If you meant to declare a variable, write: " ^
      "for x :: \"nat set\"");
  val _ = check (error_of ("e: monoid" ^ fields ^ " if K: \"'a cg\""))
    ("K: \"'a cg\"⌂ seems to refer to a concept, but no concept is named \"cg\". Please write the " ^
      "type name of the concept you mean, such as \"'a group\"");

  (*a name of an if clause that comes again*)
  val _ = check (error_of ("e: monoid" ^ fields ^ " if G: \"'a group\" and G: \"True\""))
    "The name \"G\"⌂ is already used by another assumption⌂: \"group G\"";
  val _ = check (error_of ("e: monoid" ^ fields ^ " if c: \"0 < (1::nat)\" and c: \"True\""))
    "The name \"c\"⌂ is already used by another assumption⌂: \"0 < (1::nat)\"";

  (*the names that an instance binds by itself*)
  val _ = check (error_of ("e: monoid" ^ fields ^ " if ambient: \"True\""))
    "The name \"ambient\" is reserved and cannot be used as the name of an assumption";
  val _ = check (error_of ("e: monoid" ^ fields ^ " if of_concept: \"True\""))
    "The name \"of_concept\" is reserved and cannot be used as the name of an assumption";

  (*what names no concept*)
  val _ = check (error_of ("e: nat" ^ fields)) "Unknown concept \"nat\"⌂";
  val _ = check (error_of ("e: \"nat set\"" ^ fields)) "Unknown concept \"nat set\"⌂";
  (*a name that is no type has the error of Isabelle; the user's own abbreviation of the type
    of a concept has the text of an if clause*)
  val _ = check (error_of ("e: grup" ^ fields)) "Undefined type name: \"grup\"⌂";
  val _ = check (error_of ("e: \"int cg\"" ^ fields))
    ("e: \"int cg\"⌂ seems to refer to a concept, but no concept is named \"cg\". Please write the " ^
      "type name of the concept you mean, such as \"int group\"");
  val _ = check (error_of ("e: cg" ^ fields))
    ("e: \"cg\"⌂ seems to refer to a concept, but no concept is named \"cg\". Please write the " ^
      "type name of the concept you mean, such as \"group\"");
  val _ = check (complaint thy "print_instances_of_concept grup") "Undefined type name: \"grup\"⌂";
  val _ = check (complaint thy "print_instances_of_concept nat") "Unknown concept \"nat\"⌂";
  val _ = check (complaint thy "print_instances_of_concept cg") "Unknown concept \"cg\"⌂";
  (*this command takes the name of a type: a type with arguments is no name of a type*)
  val _ = check (complaint thy "print_instances_of_concept \"nat set\"")
    "Undefined type name: \"nat set\"⌂";

  (*the names that an instance binds by itself: rewrites, for an assumption and for an
    equation*)
  val _ = check (error_of ("e: monoid" ^ fields ^ " if \"rewrites\": \"True\""))
    "The name \"rewrites\" is reserved and cannot be used as the name of an assumption";
  val _ = check (error_of ("e: monoid" ^ fields ^ " rewrites \"rewrites\": \"True\""))
    "The name \"rewrites\" is reserved and cannot be used as the name of a rewrite equation";

  (*the syntax of the four commands: the approved texts, at the token that does not fit*)
  val instance_syntax = cat_lines
      ["Bad syntax⌂. The correct syntax of concept_instance is:",
       "  concept_instance int: group where carrier = \"UNIV\"  mult = \"(+)\"  one = \"0\"  inv = \"uminus\"",
       "  concept_instance (in group) sub: group",
       "    where carrier = H (transparent)",
       "          mult = mult (transparent)",
       "          one = one (transparent)",
       "          inv = inv (transparent)",
       "    if closed: \"\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> x * y \<in> H\" and one_in: \"\<one> \<in> H\"",
       "    for H :: \"'a set\"",
       "Every if clause has a name"];
  val _ = check (complaint thy "concept_instance e monoid") instance_syntax;
  (*after an if clause only (structure) is syntax: (is ...), other text in parentheses and
    (structure) left open get the approved text at the parenthesis, on the second line; after
    (structure), at (structure)*)
  val _ =
    ["(is ?P)", "(foo)", "(structure", "(structure)\n(is ?P)"] |> List.app (fn after =>
      let val msg = complaint thy ("concept_instance e: monoid" ^ fields ^ " if c: \"True\"\n" ^ after)
      in check msg instance_syntax; \<^assert> (places_of msg = ["2"]) end);
  (*(structure) as the last token of the command*)
  val _ =
    check
      (complaint thy ("concept_instance e: monoid" ^ fields ^ " if K: \"'b monoid\" (structure)"))
      "no error";
  val _ = check (complaint thy "concept_family a b") (cat_lines
      ["Bad syntax⌂. The correct syntax of concept_family is:",
       "  concept_family int"]);
  val _ = check (complaint thy "print_instances_of_concept a b") (cat_lines
      ["Bad syntax⌂. The correct syntax of print_instances_of_concept is:",
       "  print_instances_of_concept group"]);
  val _ = check (complaint thy "print_instances_of_family a b") (cat_lines
      ["Bad syntax⌂. The correct syntax of print_instances_of_family is:",
       "  print_instances_of_family int"]);
  val _ = check (complaint thy "print_instances_of_family nofam") "Unknown family \"nofam\"⌂";

  (*a family by the name of an instance of this theory; a name that is a family already, and
    one that only a constant of HOL has*)
  val _ = check (complaint thy "concept_family zint") (cat_lines
      ["Cannot declare the family \"zint\"⌂ because \"zint\"⌂ is already an instance of \"monoid\"",
       "Please declare the family before that instance, and the instance will be named \"zint.monoid\". Or use another name for the family"]);
  (*the first mark is at the name of the family, the second where the instance is defined*)
  val _ =
    \<^assert> (places_of (complaint thy "concept_family zint") =
      ["1"] @ defined_at thy \<^const_name>\<open>zint\<close>);
  val _ = check (complaint thy "concept_family fam") "no error";
  val _ = check (complaint thy "concept_family int") "no error";
\<close>


section \<open>What a finished declaration prints\<close>

text \<open>The predicates monoid and group are printed with the name of the theory: Main has
  constants of these names.\<close>

ML \<open>
  val thy = \<^theory>;
  (*what the command prints at the end of the declaration of a text, which has no complaint*)
  fun shown text =
    let
      val (msg, lines) =
        capturing "Defined" (complaint thy) ("declare [[show_results]]\n" ^ text);
      val _ = check msg "no error";
    in lines end;
  val _ =
    check
      (cat_lines (shown
        ("concept_instance zint2: monoid where carrier = \"UNIV :: int set\" (transparent)\n" ^
         "  mult = \"(+)\" (transparent)  one = \"0\" (transparent)\n" ^
         "  by (auto simp: algebra_simps)")))
      (cat_lines
        ["Defined the new constant", "  zint2 :: \"int monoid\"", "Proved the concept fact",
         "  zint2: Core_Test.monoid zint2"]);
  val _ =
    check
      (cat_lines (shown
        ("concept_instance capm: monoid where carrier = \"{0..n}\" (transparent)\n" ^
         "  mult = \"max\" (transparent)  one = \"0\" (transparent)\n" ^
         "  if nonneg: \"0 \<le> n\" for n :: int\n  using nonneg by (auto simp: max_def)")))
      (cat_lines
        ["Defined the new constant", "  capm :: \"int \<Rightarrow> int monoid\"",
         "Proved the concept fact", "  capm: Core_Test.monoid (capm ?n) = (0 \<le> ?n)"]);
\<close>


section \<open>Attributes on if clauses\<close>

text \<open>An if clause takes attributes, as an assumption of a concept does: they belong to its
  destruction lemma.  Those that change a theorem act on the condition as the obligation assumes
  it; the declarations act on the lemma stored.  The proof of the command has the condition
  without them, and the package keeps the lemma as it was before them
  (CONCEPT_DESIGN_C_INSTANCE.md 7.5).\<close>

ML \<open>
  (*the name stays mandatory*)
  val _ =
    check (complaint \<^theory> ("concept_instance e: monoid" ^ fields ^ " if [simp]: \"True\""))
      instance_syntax;
  (*in the proof the condition has no attributes: auto fails as it does without them*)
  fun capped_by atts =
    complaint \<^theory>
      ("concept_instance e: monoid where carrier = \"{0..n}\" (transparent)\n" ^
       "  mult = \"max\" (transparent)  one = \"0\" (transparent)\n" ^
       "  if nonneg" ^ atts ^ ": \"0 \<le> n\" for n :: int\n  by (auto simp: max_def)");
  val _ = \<^assert> (String.isSubstring "Failed to finish proof" (capped_by ""));
  val _ = \<^assert> (capped_by " [simp]" = capped_by "");
\<close>

concept_instance capa: monoid where carrier = "{0..n}" (transparent)
    mult = "max" (transparent)  one = "0" (transparent)
  if nonneg [simp]: "0 \<le> n" and shift [symmetric]: "n + 0 = n" for n :: int
  using nonneg by (auto simp: max_def)

text \<open>simp has the lemma; the name binds what symmetric leaves\<close>
lemma "concept (capa n) \<Longrightarrow> 0 \<le> n" by simp
lemma "concept (capa n) \<Longrightarrow> n = n + 0" by (rule capa.shift)

text \<open>the equivalence and the package's own lemmas keep the conditions as written; the
  package's lemma has the name hint of the fact\<close>
ML \<open>
  val ctxt = \<^context>;
  val shown_prop = shown_text o Syntax.string_of_term ctxt o Thm.prop_of;
  val _ =
    check (shown_prop @{thm capa})
      "Core_Test.monoid (capa ?n) = (0 \<le> ?n \<and> ?n + 0 = ?n)";
  val {destructions, ...} =
    the (Concept_Package.instance_facts \<^theory> \<^const_name>\<open>capa\<close>);
  val _ = \<^assert> (map #1 destructions = ["nonneg", "shift"]);
  val _ = check (shown_prop (#2 (nth destructions 1))) "concept (capa ?n) \<Longrightarrow> ?n + 0 = ?n";
  val _ =
    \<^assert> (#1 (Thm.get_name_hint (#2 (nth destructions 1))) = "Core_Test.capa.shift");
  (*where the attributes leave the lemma as it was, the package has the fact itself*)
  val _ =
    \<^assert>
      (#1 (Thm.derivation_name (#2 (nth destructions 0))) = "Core_Test.capa.nonneg");
\<close>

text \<open>An attribute that records the name of each theorem it declares, without hyps: the lemma
  as stored, at the theory and at every level of a block\<close>

ML \<open>
  val declared_names = Synchronized.var "declared_names" ([] : string list);
\<close>

attribute_setup name_seen =
  \<open>Scan.succeed (Thm.declaration_attribute (fn th => fn context =>
    (if null (Thm.hyps_of th) then
       Synchronized.change declared_names
         (cons (if Thm.has_name_hint th then #1 (Thm.get_name_hint th) else ""))
     else ();
     context)))\<close>

text \<open>In a block the declaration holds in the rest of the block, and at the theory\<close>

context group begin

concept_instance sub_s: group
  where carrier = "H" (transparent)
    mult = "monoid.mult (group.monoid \<S>)" (transparent)
    one = "monoid.one (group.monoid \<S>)" (transparent)
    inv = "group.inv \<S>" (transparent)
  if closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult (group.monoid \<S>) x y \<in> H"
    and one_in [simp, name_seen]: "monoid.one (group.monoid \<S>) \<in> H"
    and inv_in: "\<And>x. x \<in> H \<Longrightarrow> group.inv \<S> x \<in> H"
    and subset: "H \<subseteq> monoid.carrier (group.monoid \<S>)"
  for H :: "'a set"
  by (simp_all add: closed one_in inv_in subsetD[OF subset]
    monoid.assoc[OF group.monoid[OF group_axiom]] group.monoid[OF group_axiom]
    group.l_inv[OF group_axiom])

lemma "concept (sub_s H) \<Longrightarrow> monoid.one (group.monoid \<S>) \<in> H" by simp

end

lemma "concept (group.sub_s G H) \<Longrightarrow> monoid.one (group.monoid G) \<in> H" by simp

ML \<open>
  val names = Synchronized.value declared_names;
  val _ = \<^assert> (length names >= 2);
  val _ = \<^assert> (forall (fn a => a = "Core_Test.group.sub_s.one_in") names);
  (*a condition without attributes: the package has the fact itself*)
  val {destructions, ...} =
    the (Concept_Package.instance_facts \<^theory> \<^const_name>\<open>group.sub_s\<close>);
  val _ =
    \<^assert>
      (map (#1 o Thm.derivation_name o #2) (take 2 destructions) =
        ["Core_Test.group.sub_s.ambient", "Core_Test.group.sub_s.closed"]);
\<close>

section \<open>Type arguments that do not meet the sorts of the concept\<close>

text \<open>The type of the instance as written is read as in an if clause: written type arguments that
  do not meet the sorts of the concept's type parameters get Isabelle's type error, not a raw
  exception\<close>

class elt = fixes elt0 :: 'a

concept ('a::elt, 'b::elt, 'c::elt) pairing =
  pair :: "'a \<Rightarrow> 'b \<Rightarrow> 'c" + left :: "'c \<Rightarrow> 'a" + right :: "'c \<Rightarrow> 'b"
  + assumes left: "left (pair x y) = x" and right: "right (pair x y) = y"

class elt2 = elt + fixes elt1 :: 'a

concept ('a::elt2, 'b::elt, 'c::elt) spairing = "('a, 'b, 'c) pairing"
  + assumes sp: "left (pair x y) = left (pair x y)"

ML \<open>
  val at_concept =
    complaint \<^theory>
      ("concept_instance std_pairing: \"('a::elt, 'b::elt, 'a \<times> 'b) pairing\"\n" ^
       "  where pair = Pair  left = fst  right = snd  by auto");
  val _ =
    \<^assert> (String.isPrefix "Type unification failed: No type arity prod :: elt" at_concept);
  (*the same text as in an if clause*)
  val _ =
    \<^assert>
      (complaint \<^theory>
        ("concept_instance e: monoid" ^ fields ^
         " if S: \"('a::elt, 'b::elt, 'a \<times> 'b) pairing\"  by auto") = at_concept);
  (*a refinement whose type parameter has a stronger sort*)
  val _ =
    \<^assert>
      (String.isPrefix "Type unification failed"
        (complaint \<^theory>
          ("concept_instance sp: \"('a::elt, 'b::elt, 'c::elt) spairing\"\n" ^
           "  where pair = undefined  left = undefined  right = undefined  by auto")));
\<close>

section \<open>Type arguments that are not written\<close>

text \<open>A \<open>_\<close> among the written type arguments leaves them to type inference with the where
  clauses, as the name alone does; what is written constrains them.  So does a \<open>_\<close> in the type
  of a for variable and in that of an if clause (CONCEPT_DESIGN_C_INSTANCE.md 2, 4)\<close>

instance nat :: elt ..
instance prod :: (elt, elt) elt ..

concept 'a uw = g :: "'a \<Rightarrow> 'a" + assumes gx: "g x = g x"

concept_instance uw_nat: "_ uw" where g = "id :: nat \<Rightarrow> nat"
  .

concept_instance uw_alone: uw where g = "id :: nat \<Rightarrow> nat"
  .

concept_instance uw_list: "(_ list) uw" where g = "rev :: nat list \<Rightarrow> nat list"
  .

concept_instance u_pair: "(_, 'b::elt, _) pairing" where pair = Pair  left = fst  right = snd
  by auto

concept_instance uw_for: "nat uw" where g = "\<lambda>y. hd x" for x :: "_ list"
  .

concept_instance uw_if: "nat uw" where g = "uw.g K" if K: "_ uw"
  .

text \<open>A written sort, in D and in an if clause together\<close>

concept_instance uw_sort: "(_::linorder) uw" where g = "\<lambda>x. x"
  .

concept_instance uw_both: "_ uw" where g = "uw.g K" if K: "(_::linorder) uw"
  .

text \<open>A family member, and a nested instance\<close>

concept_family fu

concept_instance fu: "(_, _, _ \<times> _) pairing" where pair = Pair  left = fst  right = snd
  by auto

concept_instance (in uw) un: "_ uw" where g = g
  .

text \<open>A nested instance records its if clauses with the type arguments as read, a
  refinement's too\<close>

concept ('b::elt, 'a::elt2, 'c::elt) swp = "('a, 'b, 'c) pairing"
  + assumes sw: "left (pair x y) = left (pair x y)"

concept_instance (in uw) un2: "nat uw" where g = id
  if P: "(nat, _, 'c::elt) swp" and Q: "_ uw" for z :: "_ list"
  .

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (const_type thy \<^const_name>\<open>uw_nat\<close> = \<^typ>\<open>nat uw\<close>);
  val _ =
    \<^assert> (const_type thy \<^const_name>\<open>uw_alone\<close> = const_type thy \<^const_name>\<open>uw_nat\<close>);
  val _ = \<^assert> (const_type thy \<^const_name>\<open>uw_list\<close> = \<^typ>\<open>nat list uw\<close>);
  val _ =
    \<^assert>
      (const_type thy \<^const_name>\<open>u_pair\<close> = \<^typ>\<open>('a::elt, 'b::elt, 'a \<times> 'b) pairing\<close>);
  val _ = \<^assert> (const_type thy \<^const_name>\<open>uw_for\<close> = \<^typ>\<open>nat list \<Rightarrow> nat uw\<close>);
  val _ = \<^assert> (const_type thy \<^const_name>\<open>uw_if\<close> = \<^typ>\<open>nat uw \<Rightarrow> nat uw\<close>);
  val _ = \<^assert> (const_type thy \<^const_name>\<open>uw_sort\<close> = \<^typ>\<open>'a::linorder uw\<close>);
  val _ =
    \<^assert>
      (const_type thy \<^const_name>\<open>uw_both\<close> = \<^typ>\<open>'a::linorder uw \<Rightarrow> 'a::linorder uw\<close>);
  val _ =
    \<^assert>
      (const_type thy \<^const_name>\<open>fu.pairing\<close> = \<^typ>\<open>('a::elt, 'b::elt, 'a \<times> 'b) pairing\<close>);
  val _ = \<^assert> (const_type thy \<^const_name>\<open>uw.un\<close> = \<^typ>\<open>'a uw \<Rightarrow> 'a uw\<close>);
  val _ =
    (case find_first (fn {name, ...} => name = \<^const_name>\<open>uw.un2\<close>)
        (Concept_Instance.declared_instances thy) of
      SOME {if_ = [("P", Concept_Instance.Structure_Clause (Ps, "Core_Test.swp")),
          ("Q", Concept_Instance.Structure_Clause (Qs, "Core_Test.uw"))], ...} =>
        \<^assert>
          (Ps = [\<^typ>\<open>nat\<close>, TFree ("'b", \<^sort>\<open>elt2\<close>), TFree ("'c", \<^sort>\<open>elt\<close>)] andalso
            not (exists Concept_Type.has_dummy (Ps @ Qs)) andalso length Qs = 1)
    | _ => error "uw.un2 is not recorded as expected");
  (*the type of an instance whose obligation is left open: its constant exists in the proof*)
  fun type_in_proof text c =
    const_type (Proof.theory_of (Toplevel.proof_of (state_after thy text))) c;
  (*a _ that nothing determines takes the sort of the type parameter; a refinement as D*)
  val _ =
    \<^assert>
      (type_in_proof
        ("concept_instance u_open: \"('a::elt, _, 'c::elt) pairing\"\n" ^
         "  where pair = undefined  left = undefined  right = undefined")
        "Core_Test.u_open" = \<^typ>\<open>('a::elt, 'b::elt, 'c::elt) pairing\<close>);
  val _ =
    \<^assert>
      (Term.dest_Type_args
        (type_in_proof
          ("concept_instance u_ref: \"('a::elt2, _, 'c::elt) spairing\"\n" ^
           "  where pair = \"\<lambda>x (y::nat). undefined\"  left = undefined  right = undefined")
          "Core_Test.u_ref") =
        [TFree ("'a", \<^sort>\<open>elt2\<close>), \<^typ>\<open>nat\<close>, TFree ("'c", \<^sort>\<open>elt\<close>)]);
\<close>


section \<open>A condition about the host under a quantifier\<close>

text \<open>The conditions give the host, here under a binder: the theorem that says so has schematic
  variables applied to bound ones, and is instantiated at the declaration as it is written.\<close>

concept_instance (in group) cut_all: group = "\<S>" if all: "\<forall>i::nat. sub (H i)" for H :: "nat \<Rightarrow> 'a set"
  .

concept_instance (in group) cut_meta: group = "\<S>" if all: "\<And>i::nat. sub (H i)" for H :: "nat \<Rightarrow> 'a set"
  .

ML \<open>
  val thy = \<^theory>;
  val _ =
    \<^assert>
      (const_type thy \<^const_name>\<open>group.cut_all\<close> =
        \<^typ>\<open>'a group \<Rightarrow> (nat \<Rightarrow> 'a set) \<Rightarrow> 'a group\<close>);
  val _ =
    \<^assert>
      (const_type thy \<^const_name>\<open>group.cut_meta\<close> =
        \<^typ>\<open>'a group \<Rightarrow> (nat \<Rightarrow> 'a set) \<Rightarrow> 'a group\<close>);
\<close>


section \<open>A condition with variables of its own, and its attributes\<close>

text \<open>The attributes of an if clause get the condition as the obligation assumes it: its own
  variables schematic and its own premises premises, as on an assumption of a concept.  There
  template without a pattern takes the fact of the instance as the trigger premise, whatever
  premises the condition has (CONCEPT_DESIGN_C_INSTANCE.md 7.5).\<close>

concept 'a opc = car :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + big :: "'a set"

concept_instance od: opc where car = H op = "f" big = B
  if cn [dest]: "\<And>x. x \<in> H \<Longrightarrow> x \<in> B" for H B and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  .

lemma "concept (od H B f) \<Longrightarrow> x \<in> H \<Longrightarrow> x \<in> B" by fast

concept_instance oi: opc where car = H op = "f" big = B
  if cn [intro]: "\<And>x. x \<in> H \<Longrightarrow> x \<in> B" for H B and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  .

lemma "x \<in> H \<Longrightarrow> x \<in> B" if "concept (oi H B f)" using that by fast

concept_instance oo: opc where car = H op = "f" big = B
  if cn [of 5]: "\<And>k::nat. k < card H + 9" for H B and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  .

concept_instance os: opc where car = H op = "f" big = B
  if cn [symmetric]: "\<And>x. x \<in> H \<Longrightarrow> f x x = x" for H B and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  .

ML \<open>
  val ctxt = \<^context>;
  val shown_prop = shown_text o Syntax.string_of_term ctxt o Thm.prop_of;
  val _ = check (shown_prop @{thm oo.cn}) "concept (oo ?H ?B ?f) \<Longrightarrow> 5 < card ?H + 9";
  val _ =
    check (shown_prop @{thm os.cn}) "\<lbrakk>concept (os ?H ?B ?f); ?t \<in> ?H\<rbrakk> \<Longrightarrow> ?t = ?f ?t ?t";
\<close>

text \<open>template without a pattern on conditions with premises of their own, with and without
  their own variables, also in a concept\<close>

declare [[auto_apply_templates, auto_apply_templates_at_context]]

concept_instance ot: opc where car = H op = "f" big = B
  if cn [template [simp]]: "\<And>x. x \<in> H \<Longrightarrow> x \<in> B"
    and ne [template [simp]]: "H \<noteq> {} \<Longrightarrow> B \<noteq> {}"
    and tr [template [intro, simp]]: "\<And>x. x \<in> B \<Longrightarrow> f x x \<in> H"
  for H B and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  .

lemma "x \<in> H \<Longrightarrow> x \<in> B" if T: "concept (ot H B f)" using T by simp
lemma "B \<noteq> {}" if T: "concept (ot H B f)" and "H \<noteq> {}" using that by simp
lemma "x \<in> B \<Longrightarrow> f x x \<in> H" if T: "concept (ot H B f)" using T by fast

context opc begin

concept_instance otn: opc where car = H op = "opc.op \<S>" big = "opc.big \<S>"
  if cn [template [simp]]: "\<And>x. x \<in> H \<Longrightarrow> x \<in> opc.big \<S>" for H
  .

lemma "x \<in> H \<Longrightarrow> x \<in> opc.big \<S>" if T: "concept (otn H)" using T by simp

end

declare [[auto_apply_templates = false, auto_apply_templates_at_context = false]]

text \<open>a pattern may name a premise of the condition itself\<close>

concept_instance opn: opc where car = H op = "f" big = B
  if cn [template on "_ \<in> H" [simp]]: "\<And>x. x \<in> H \<Longrightarrow> x \<in> B"
  for H B and f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  .

text \<open>a premise of the condition about a template parameter: the trigger premise must be written\<close>

definition mkp :: "'a set \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> bool"
  where [template_parameter]: "mkp H g \<longleftrightarrow> (\<forall>x\<in>H. g x \<in> H)"

ML \<open>
  val _ =
    \<^assert>
      (String.isSubstring "several of its premises are template parameters"
        (complaint \<^theory>
          ("concept_instance om: opc where car = H op = \"f\" big = B\n" ^
           "  if cn [template [simp]]: \"\<And>g. mkp H g \<Longrightarrow> g ` H \<subseteq> B\"\n" ^
           "  for H B and f :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\"\n  .")));
\<close>

end
