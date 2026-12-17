theory Reading_Test
  imports Step_Bound_Test
begin

text \<open>What the selector simproc reads of a structure, in every kind of case: the right-hand
  sides are as users write them.\<close>

ML \<open>
structure A =
struct
  (*a constant that no user is to see: the constructor of a type, the accessor of an anonymous
    leaf (both have the segment representation in their names), Abs or Rep*)
  fun internal (c, _) =
    member (op =) (Long_Name.explode c) "representation" orelse
      exists (fn prefix => String.isPrefix prefix (Long_Name.base_name c)) ["Abs_", "Rep_"];
  val shows_internal = Term.exists_Const internal;
  fun rewritten ctxt t =
    Thm.term_of (Thm.rhs_of (Concept_Type.selector_conv ctxt (Thm.cterm_of ctxt t)));
end
\<close>


section \<open>what is read\<close>

text \<open>the right-hand sides are as users write them: no constructor, no accessor of an anonymous
  leaf.  A leaf of an instance, under the views of major parents; a leaf through a view with a
  qualifier, named and anonymous, of an instance and of a variable; a leaf of an instance with
  parameters; a leaf under views that have a source; a leaf through a node that the header
  gives as a whole\<close>
ML \<open>
  val ctxt = \<^context>;
  val cases =
   [("monoid.mult (group.monoid (ordered_group.group int.og))", "(+)"),
    ("order.le (ordered_group.ord int.og)", "(\<le>)"),
    ("order.carrier (ordered_group.ord int.og)", "UNIV"),
    ("order.le (ordered_group.ord G)", "order.le (ordered_group.ord G)"),
    ("order.carrier (ordered_group.ord G)",
      "monoid.carrier (group.monoid (ordered_group.group G))"),
    ("monoid.carrier (group.monoid (group.sub G H))", "H"),
    ("group.inv (group.sub G H)", "group.inv G"),
    ("order.le (ordered_group.ord (og.triv G H))", "\<lambda>x y. x = y"),
    ("group.inv (ordered_group.group (og.triv G H))", "group.inv G"),
    ("monoid.mult (group.monoid (grp.copy G H))",
      "monoid.mult (group.monoid (ordered_group.group G))"),
    ("monoid.one (group.monoid (ordered_group.group z.og))", "0"),
    ("monoid.carrier (group.monoid (group_hom.GA h))",
      "monoid.carrier (monoid_hom.MA (group_hom.monoid_hom h))"),
    ("group.inv (group_hom.GA h)", "group.inv (group_hom.GA h)"),
    ("monoid.carrier (monoid_hom.MA (group_hom.monoid_hom (gh.of G H)))",
      "monoid.carrier (group.monoid G)")];
  val _ = cases |> List.app (fn (s, expected) =>
    let
      (*read together, so that the types of the two agree*)
      val (t0, u) =
        HOLogic.dest_eq (Syntax.read_term ctxt ("(" ^ s ^ ") = (" ^ expected ^ ")"));
      val t = A.rewritten ctxt t0;
    in
      if A.shows_internal t then error ("an internal constant in the value of " ^ quote s)
      else if Envir.eta_contract t aconv Envir.eta_contract u then ()
      else
        error ("the value of " ^ quote s ^ " is " ^ quote (Syntax.string_of_term ctxt t) ^
          ", expected " ^ quote expected)
    end);
\<close>


section \<open>what the selector Simpset may rewrite\<close>

definition w :: "int \<Rightarrow> int" where "w x = x + 1"

ML \<open>
structure M =
struct
  fun changed ctxt t = not (A.rewritten ctxt t aconv t);
  fun may ctxt = Concept_Type.may_rewrite ctxt o Syntax.read_term ctxt;
  (*may_rewrite is as expected of each term, and holds of every term that is changed*)
  fun check ctxt expected =
    let
      val found = map (fn (s, _) => (s, may ctxt s)) expected;
      val unsound =
        filter (fn (s, b) => not b andalso changed ctxt (Syntax.read_term ctxt s)) found;
      fun show (s, b) = "  " ^ s ^ ": " ^ Value.print_bool b;
    in
      if found = expected andalso null unsound then ()
      else error (cat_lines ("may_rewrite:" :: map show found @ "changed all the same:" ::
        map show unsound))
    end;
  fun add th = Context.proof_map (Concept_Type.map_selector_simpset (Simplifier.add_simp th));
end
\<close>

text \<open>a constant of the term heads the left side of a selector simproc: a selector, a view; or
  every constant of another left side of the selector Simpset is in the term: the predicate
  concept on the view of the major parent of a concept with a type of its own (the left side is
  concept (C.P ?S), so concept alone does not count), the implication (its congruence rule
  assumes the left side while the right side is rewritten), a membership in UNIV (a fixed rule).
  Other terms the selector Simpset leaves as they are; among them an equation of integers, though
  equality heads a left side at other types, and a membership in a set A\<close>
ML \<open>
  val ctxt = \<^context>;
  val _ = M.check ctxt
   [("monoid.mult int.monoid", true),
    ("monoid.mult (G :: int monoid)", true),
    ("ordered_group.ord (G :: int ordered_group)", true),
    ("group.monoid (G :: int group)", true),
    ("concept (group.monoid (G :: int group))", true),
    ("concept (G :: int group)", false),
    ("concept (G :: int monoid)", false),
    ("(x::int) = y \<longrightarrow> y = x", true),
    ("(x::int) \<in> UNIV", true),
    (*the constant that counts is below the head of the term, and under an abstraction*)
    ("w (monoid.mult int.monoid 1 2)", true),
    ("\<lambda>x::int. monoid.mult int.monoid x x", true),
    ("G :: int monoid", false),
    ("concept (G :: int order)", false),
    ("int.og", false),
    ("(x::int) + y = z", false),
    ("(x::int) \<in> A", false),
    ("\<lambda>x::int. x", false),
    ("w 3", false)];
  val _ = @{assert} (forall (M.changed ctxt o Syntax.read_term ctxt)
    ["monoid.mult int.monoid", "(x::int) = y \<longrightarrow> y = x", "w (monoid.mult int.monoid 1 2)",
     "concept (group.monoid (G :: int group))", "(x::int) \<in> UNIV",
     "\<lambda>x::int. monoid.mult int.monoid x x"]);
\<close>

text \<open>a rule added to the selector Simpset counts from then on, in the context that has it\<close>
ML \<open>
  val ctxt = \<^context>;
  val ctxt' = M.add @{thm w_def} ctxt;
  val _ = M.check ctxt' [("w 3", true), ("G :: int monoid", false)];
  val _ = @{assert} (M.changed ctxt' (Syntax.read_term ctxt' "w 3"));
  val _ = M.check ctxt [("w 3", false)];
\<close>

text \<open>a rule whose left side has no constant at its head: every term counts\<close>
ML \<open>
  val ctxt = \<^context>;
  val (_, ctxt0) =
    Proof_Context.add_fixes [(Binding.name "g", SOME \<^typ>\<open>nat \<Rightarrow> nat\<close>, NoSyn)] ctxt;
  val ([th], ctxt1) =
    Assumption.add_assumes [Thm.cterm_of ctxt0 (Syntax.read_prop ctxt0 "g 0 = 1")] ctxt0;
  val ctxt2 = M.add th ctxt1;
  val _ = M.check ctxt1 [("g 0 + 2", false)];
  val _ = M.check ctxt2 [("g 0 + 2", true), ("G :: int monoid", true)];
  val _ = @{assert} (M.changed ctxt2 (Syntax.read_term ctxt2 "g 0 + 2"));
\<close>

text \<open>a congruence procedure of the selector Simpset: its left side counts\<close>
ML \<open>
  val ctxt = \<^context>;
  val proc =
    Simplifier.make_simproc ctxt
      {name = "w_cong", kind = Simplifier.Congproc false, lhss = [\<^term>\<open>w x\<close>],
       proc = K (K (K NONE)), identifier = []};
  val ctxt' =
    Context.proof_map (Concept_Type.map_selector_simpset (Simplifier.add_proc proc)) ctxt;
  val _ = M.check ctxt' [("w 3", true), ("G :: int monoid", false)];
\<close>

text \<open>two theories that each add a rule to the selector Simpset are joined: the left sides of
  both count\<close>
definition v :: "int \<Rightarrow> int" where "v x = x + 2"
ML \<open>
  val thy = \<^theory>;
  fun added th =
    Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simp th));
  val joined = Context.join_thys [added @{thm w_def} thy, added @{thm v_def} thy];
  val _ = M.check (Proof_Context.init_global joined)
    [("w 3", true), ("v 3", true), ("G :: int monoid", false)];
  val _ = M.check \<^context> [("w 3", false), ("v 3", false)];
\<close>


section \<open>a view at the head of a term\<close>

text \<open>dest_view gives the structure of a view applied to it, of a major parent or with a
  qualifier; it looks at the head of the term only, and at nothing but a view constant\<close>
ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  (*the term s, with the subterm of it that is to come out*)
  fun parts s inner =
    (case Syntax.read_term ctxt ("(" ^ s ^ ", " ^ inner ^ ")") of
      Const (\<^const_name>\<open>Pair\<close>, _) $ t $ u => (t, u));
  fun view s = Concept_Type.dest_view thy (Syntax.read_term ctxt s);
  fun view_is s inner =
    let val (t, u) = parts s inner
    in (case Concept_Type.dest_view thy t of SOME u' => u' aconv u | NONE => false) end;

  val _ = @{assert} (view_is "ordered_group.ord G" "G");
  val _ = @{assert} (view_is "ordered_group.ord int.og" "int.og");
  val _ = @{assert} (view_is "ordered_group.group G" "G");
  val _ = @{assert} (view_is "group.monoid (group.sub G H)" "group.sub G H");
  (*one view only*)
  val _ = @{assert} (view_is "group.monoid (ordered_group.group G)" "ordered_group.group G");
  (*the view alone; an instance; a selector, also of a view; a variable*)
  val _ = @{assert} (is_none (view "ordered_group.ord"));
  val _ = @{assert} (is_none (view "group.sub G H"));
  val _ = @{assert} (is_none (view "int.og"));
  val _ = @{assert} (is_none (view "monoid.carrier G"));
  val _ = @{assert} (is_none (view "order.le (ordered_group.ord G)"));
  val _ = @{assert} (is_none (view "G :: 'a ordered_group"));
\<close>

text \<open>The selector Simpset has the solvers of HOL_basic_ss, not those of the theory: a fact of
  linear arithmetic, which the simpset of the theory proves by its solver, is left as it is\<close>

ML \<open>
  val ctxt = \<^context>;
  val goal = Goal.init \<^cprop>\<open>(x::nat) < y \<Longrightarrow> x \<le> y\<close>;
  fun solved tac = exists (fn st => Thm.nprems_of st = 0) (Seq.list_of (tac goal));
  val _ = \<^assert> (solved (asm_full_simp_tac ctxt 1));
  val _ = \<^assert> (not (solved (Concept_Type.selector_simp_tac ctxt [] 1)));
\<close>


text \<open>selector_full_conv rewrites the premises of a proposition too and assumes none of them;
  selector_conv leaves a premise as it is.\<close>

ML \<open>
  val ctxt = \<^context>;
  val read = Syntax.read_prop ctxt;
  val prop =
    read "order.le (ordered_group.ord int.og) = R \<Longrightarrow> order.le (ordered_group.ord int.og) = R";
  fun by conv = Thm.term_of (Thm.rhs_of (conv ctxt (Thm.cterm_of ctxt prop)));
  val _ =
    \<^assert> (by Concept_Type.selector_full_conv aconv
      read "(\<le>) = (R :: int \<Rightarrow> int \<Rightarrow> bool) \<Longrightarrow> (\<le>) = R");
  val _ =
    \<^assert> (by Concept_Type.selector_conv aconv
      read "order.le (ordered_group.ord int.og) = R \<Longrightarrow> (\<le>) = (R :: int \<Rightarrow> int \<Rightarrow> bool)");
\<close>

end
