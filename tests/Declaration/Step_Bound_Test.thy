theory Step_Bound_Test
  imports Node_Test
begin

ML_file "../thread_messages.ML"

text \<open>The equalities left to prove where one field of an instance has several values; the
  bound on the simplifier steps in each unit of work of the type layer; where a rewrite of the
  selector simproc comes from.\<close>

ML \<open>
structure B =
struct
  (*clause i is written at line i*)
  val clauses =
    map_index (fn (i, (path, rhs)) =>
      (map (rpair (Position.line (i + 1))) (space_explode "." path), rhs));
  (*step one of an instance q.n of a concept at int, in the family q or outside any family; f
    changes the context that the definition is made in; each clause with whether it is
    transparent*)
  fun step_one_in f family define (q, n) c wh thy =
    Concept_Type.define_instance (f (Proof_Context.init_global thy))
      {family = if family then SOME q else NONE, name = I.qb q n, define = define,
       concept = ([I.intT], c), params = [],
       where_ = map #1 wh ~~ clauses (map #2 wh), premises = [], conditions = NONE} thy;
  (*the instance*)
  fun def_marks_in f family define qn c wh thy =
    step_one_in f family define qn c wh thy |> I.no_equalities thy;
  (*the same, every clause transparent*)
  fun def_in f family define qn c wh = def_marks_in f family define qn c (map (pair true) wh);
  fun def family = def_in I family true;
  fun def_marks family = def_marks_in I family true;
  (*rewriting it by the selector Simpset never ends: the equation left of the implication is
    assumed while its right side is rewritten, and makes f a ever larger, never the same term
    again; its right side is no instance of its left, so simp keeps its orientation*)
  val endless = "\<forall>a f h. (\<forall>y. f y = h (f (Suc y))) \<longrightarrow> f a < x";
  val endless_set = "{x. " ^ endless ^ "}";
  val endless_le = "\<lambda>x y. " ^ endless;
  val group = [("mult", "(+)"), ("one", "0"), ("inv", "uminus")];
  val norm = ("norm", "\<lambda>x. 0");
  (*the texts are the expected ones; else they are all shown*)
  fun expect msgs expected =
    if msgs = expected then () else error (cat_lines ("Unexpected texts:" :: msgs));
  (*the equalities that f gives to prove, one per line*)
  fun equalities f thy = cat_lines (I.equalities_of f thy);
  val monoid = \<^type_name>\<open>monoid\<close> and group_c = \<^type_name>\<open>group\<close>
  and order = \<^type_name>\<open>order\<close> and og = \<^type_name>\<open>ordered_group\<close>;
end
\<close>


section \<open>several values of one field\<close>

setup \<open>
  (B.def true ("sbf", "group") B.group_c (("carrier", "UNIV") :: B.group) #> snd) #>
  (B.def true ("sbz", "order") B.order [("carrier", "{0}"), ("le", "(\<le>)")] #> snd) #>
  (B.def true ("sbl", "order") B.order [("carrier", "UNIV"), ("le", "(<)")] #> snd) #>
  (B.def true ("sbq", "monoid") B.monoid
    [("carrier", B.endless_set), ("mult", "(+)"), ("one", "0")] #> snd)\<close>

text \<open>a field whose value the family has: the equality of that value with the one given is left
  to prove, by whichever path the given one comes\<close>
ML \<open>
  val thy = \<^theory>;
  val eqs =
   [(*through the mapping of a header: the clause gives a node; a leaf by another path*)
    B.equalities (B.def true ("sbf", "og") B.og [("ord", "sbz.order"), B.norm]) thy,
    B.equalities (B.def true ("sbf", "og") B.og
      [("ord.le", "(\<le>)"), ("ord.carrier", "{0}"), B.norm]) thy,
    (*by another path without a mapping; at the path of the field*)
    B.equalities (B.def true ("sbf", "og") B.og
      [("ord", "int.order"), ("group.carrier", "{0}"), B.norm]) thy,
    B.equalities (B.def true ("sbf", "og") B.og
      [("ord", "int.order"), B.norm, ("carrier", "{0}")]) thy,
    (*a value that its clause wrote is shown as compared*)
    B.equalities (B.def true ("sbf", "og") B.og
      [("ord", "int.order"), B.norm, ("carrier", "order.carrier sbz.order")]) thy];
  val _ = B.expect eqs (replicate 5 "UNIV = {0}");
\<close>

text \<open>a path that passes the mappings of two headers: ee maps the field x of its view w, of
  concept dd, to its field y; dd maps the fields a and b of its view v to x\<close>
setup \<open>fn thy =>
  let
    val A = \<^typ>\<open>'a\<close>;
    val (_, thy1) =
      Concept_Type.declare {no_type_reuse = false, name = Binding.name "pair", args = [a], parent = NONE,
        items = [field "a" A, field "b" A]} thy;
    val (_, thy2) =
      Concept_Type.declare {no_type_reuse = false, name = Binding.name "dd", args = [a], parent = NONE,
        items = [field "x" A, view "v" ([A], Sign.full_name thy1 (Binding.name "pair")) [("a", "x"), ("b", "x")]]}
        thy1;
    val (_, thy3) =
      Concept_Type.declare {no_type_reuse = false, name = Binding.name "ee", args = [a], parent = NONE,
        items = [field "y" A, view "w" ([A], Sign.full_name thy2 (Binding.name "dd")) [("x", "y")]]} thy2;
  in
    thy3
    |> (B.def true ("sbp", "pair") (Sign.full_name thy3 (Binding.name "pair")) [("a", "5"), ("b", "5")] #> snd)
    |> (B.def true ("sbe", "ee") (Sign.full_name thy3 (Binding.name "ee")) [("y", "1")] #> snd)
  end\<close>
ML \<open>
  val thy = \<^theory>;
  (*the member of the family is given again, without a constant of its own*)
  val _ =
    B.expect
     [B.equalities (B.def_in I true false ("sbe", "ee") (Sign.full_name thy (Binding.name "ee"))
        [("w.v", "sbp.pair")]) thy]
     ["1 = 5"];
\<close>

text \<open>a field whose values all come from the clauses: the value stored = each value not found
  the same, in the order of the clauses\<close>
consts eta_ord :: "int set \<Rightarrow> int order"
ML \<open>
  val thy = \<^theory>;
  fun og n wh = B.def false (n, "og") B.og (wh @ B.group @ [B.norm]);
  val eqs =
   [B.equalities (og "sbw1" [("carrier", "{x. True}"), ("ord", "int.order")]) thy,
    (*three values, one of them the same as the one stored: no equality for it*)
    B.equalities (og "sbw2"
      [("ord", "int.order"), ("carrier", "UNIV"), ("ord.carrier", "{0}"),
       ("group.carrier", "{1}")]) thy,
    (*the value stored is one that its clause wrote: shown as compared*)
    B.equalities (og "sbw3" [("carrier", "order.carrier sbz.order"), ("ord", "int.order")]) thy,
    (*a value read from a node that the selector Simpset changes only by beta-eta: shown as it
      stands, not with Collect ((\<le>) 0)*)
    B.equalities (og "sbw4" [("carrier", "{x. True}"), ("ord", "eta_ord {x. 0 \<le> x}")]) thy];
  val _ =
    B.expect eqs
     ["{x. True} = UNIV",
      "UNIV = {0}\nUNIV = {1}",
      "{0} = UNIV",
      "{x. True} = order.carrier (eta_ord {x. 0 \<le> x})"];
\<close>

text \<open>two values that the steps do not suffice to compare: their equality is left to prove, both
  as they stand\<close>
ML \<open>
  val thy = \<^theory>;
  val eqs =
   [B.equalities (og "sbu1" [("carrier", B.endless_set), ("ord.carrier", "UNIV"), ("ord.le", "(\<le>)")]) thy,
    (*three values*)
    B.equalities (og "sbu2"
      [("carrier", B.endless_set), ("ord.carrier", "UNIV"), ("group.carrier", "{0}"),
       ("ord.le", "(\<le>)")]) thy,
    (*a value of the family*)
    B.equalities (B.def true ("sbq", "group") B.group_c [("carrier", "UNIV"), ("inv", "uminus")]) thy,
    (*one value differs, another cannot be compared: an equality for each*)
    B.equalities (og "sbu3"
      [("carrier", "UNIV"), ("ord.carrier", B.endless_set), ("group.carrier", "{0}"),
       ("ord.le", "(\<le>)")]) thy,
    (*one field cannot be compared, another has two values*)
    B.equalities (og "sbu4"
      [("carrier", B.endless_set), ("ord.carrier", "UNIV"), ("ord.le", "(\<le>)"),
       ("ord.le", "(<)")]) thy,
    (*a value read from a view, as it stands*)
    B.equalities (og "sbu5" [("carrier", B.endless_set), ("ord", "int.order")]) thy,
    (*so is the value stored, read from a node*)
    B.equalities (og "sbu6" [("ord", "int.order"), ("ord.le", B.endless_le)]) thy];
  val endless_set = "{x. \<forall>a f h. (\<forall>y. f y = h (f (Suc y))) \<longrightarrow> f a < x}";
  val endless_le = "\<lambda>x y. \<forall>a f h. (\<forall>y. f y = h (f (Suc y))) \<longrightarrow> f a < x";
  val _ =
    B.expect eqs
     [endless_set ^ " = UNIV",
      endless_set ^ " = UNIV\n" ^ endless_set ^ " = {0}",
      endless_set ^ " = UNIV",
      "UNIV = " ^ endless_set ^ "\nUNIV = {0}",
      endless_set ^ " = UNIV\n(\<le>) = (<)",
      endless_set ^ " = order.carrier int.order",
      "order.le int.order = (" ^ endless_le ^ ")"];
\<close>


section \<open>the entries of the selector Simpset\<close>

definition tagged :: "nat \<Rightarrow> nat" where "tagged n = n"
definition guarded :: "bool \<Rightarrow> nat \<Rightarrow> nat" where "guarded P n = n"
lemma guarded_cond: "P \<Longrightarrow> guarded P n = n" by (simp add: guarded_def)
definition grow :: "nat \<Rightarrow> nat" where "grow n = 0"
lemma grow_step: "grow n = grow (Suc n)" by (simp add: grow_def)
definition turn :: "nat \<Rightarrow> nat" where "turn n = n"
definition spin :: "nat \<Rightarrow> nat" where "spin n = n"
lemma turn_spin: "turn n = spin n" by (simp add: turn_def spin_def)
lemma spin_turn: "spin n = turn n" by (simp add: turn_def spin_def)

ML \<open>
  val ctxt = \<^context>;
  val cterm = Thm.cterm_of ctxt o Syntax.read_term ctxt;
  val endless = cterm ("g (" ^ B.endless ^ ") :: bool");
  val ending = cterm "monoid.mult (group.monoid int.group) 2 3";

  (*a term rewritten; one that needs more steps than the bound*)
  val SOME th = Concept_Type.selector_rewrite ctxt ending;
  val _ = @{assert} (Thm.term_of (Thm.rhs_of th) aconv Syntax.read_term ctxt "2 + 3 :: int");
  val _ = @{assert} (Thm.eq_thm_prop (th, Concept_Type.selector_conv ctxt ending));
  val _ = @{assert} (is_none (Concept_Type.selector_rewrite ctxt endless));
  val _ = @{assert} (Thm.is_reflexive (Concept_Type.selector_conv ctxt endless));
  (*a counter of steps is open in the contexts that a call of an entry gives its procedures,
    and nowhere else: a simproc records it, called by the selector Simpset and by the simpset
    of ctxt*)
  val _ = @{assert} (is_none (Simp_Steps.count ctxt));
  val marks = Unsynchronized.ref ([]: bool list);
  val recorder =
    Simplifier.make_simproc ctxt
     {name = "recorder", kind = Simplifier.Simproc, lhss = [Syntax.read_term ctxt "tagged n"],
      proc = fn _ => fn ctxt' => fn _ =>
        (marks := is_some (Simp_Steps.count ctxt') :: ! marks; NONE),
      identifier = []};
  val tagged = cterm "tagged n";
  val _ =
    Concept_Type.selector_conv
      (Context.proof_map (Concept_Type.map_selector_simpset (Simplifier.add_proc recorder)) ctxt)
      tagged;
  val _ = Simplifier.rewrite (Simplifier.add_proc recorder ctxt) tagged;
  val _ = @{assert} (! marks = [false, true]);

  (*the subgoals that the tactic leaves of the goal s, or none where it fails*)
  fun left tac s =
    Seq.pull (tac (Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt s))))
    |> Option.map
      (map (Protocol_Message.clean_output o Syntax.string_of_term ctxt) o Thm.prems_of o #1);
  fun simp rules = Concept_Type.selector_simp_tac ctxt rules 1;
  val _ = List.app (fn (rules, s, expected) =>
      let val actual = left (simp rules) s in
        if actual = expected then ()
        else error ("selector_simp_tac on " ^ quote s ^ ": " ^ @{make_string} actual)
      end)
   [(*the premise of the subgoal is rewritten, then rewrites the conclusion*)
    ([], "x = monoid.one (group.monoid int.group) \<Longrightarrow> P (monoid.mult (group.monoid int.group) x y) (x::int)",
      SOME ["x = 0 \<Longrightarrow> P (0 + y) 0"]),
    (*the solver closes a subgoal*)
    ([], "monoid.one (group.monoid int.group) = (0::int)", SOME []),
    (*the rules are added for this call*)
    (@{thms tagged_def}, "P (tagged n)", SOME ["P n"]),
    ([], "P (tagged n)", SOME ["P (tagged n)"]),
    (*the steps do not suffice: the subgoal stays, the tactic does not fail*)
    ([], "g (" ^ B.endless ^ ")", SOME ["g (\<forall>a f h. (\<forall>y. f y = h (f (Suc y))) \<longrightarrow> f a < x)"])];
  (*no such subgoal: the tactic fails*)
  val _ = @{assert} (is_none (left (Concept_Type.selector_simp_tac ctxt [] 2) "P (tagged n)"));

  (*a theorem simplified, its premises assumed without making rewrite rules of them: the
    proposition of the result, or none where the steps do not suffice*)
  fun added rules =
    Context.proof_map (Concept_Type.map_selector_simpset (Simplifier.add_simps rules)) ctxt;
  val cond = added @{thms guarded_cond};
  fun simplified ctxt s =
    Concept_Type.selector_simplify ctxt
      (Skip_Proof.make_thm \<^theory> (Syntax.read_prop ctxt s))
    |> Option.map (Protocol_Message.clean_output o Syntax.string_of_term ctxt o Thm.prop_of);
  val _ = List.app (fn (ctxt, s, expected) =>
      let val actual = simplified ctxt s in
        if actual = expected then ()
        else error ("selector_simplify on " ^ quote s ^ ": " ^ @{make_string} actual)
      end)
   [(*the premise is rewritten; it does not rewrite the conclusion, where x stays*)
    (ctxt, "x = monoid.one (group.monoid int.group) \<Longrightarrow> P (monoid.mult (group.monoid int.group) x y) (x::int)",
      SOME "x = 0 \<Longrightarrow> P (x + y) x"),
    (*it solves the condition of guarded_cond; so does a conjunct of it, which the handler of
      the conjunction hands over*)
    (cond, "Q \<Longrightarrow> R (guarded Q n)", SOME "Q \<Longrightarrow> R n"),
    (cond, "Q \<and> B \<Longrightarrow> R (guarded Q n)", SOME "Q \<and> B \<Longrightarrow> R n"),
    (cond, "B \<Longrightarrow> R (guarded Q n)", SOME "B \<Longrightarrow> R (guarded Q n)"),
    (*what is assumed makes no rules: the equation does not make the term grow*)
    (ctxt, "g (" ^ B.endless ^ ")", SOME "g (\<forall>a f h. (\<forall>y. f y = h (f (Suc y))) \<longrightarrow> f a < x)"),
    (*a rule of the selector Simpset that makes the term ever larger: the steps do not suffice*)
    (added @{thms grow_step}, "R (grow 0)", NONE),
    (*rules added to the selector Simpset (concept_import_simp of zone E): they rewrite the
      premises and the conclusion*)
    (added @{thms Pow_iff}, "x \<in> Pow A \<Longrightarrow> f x \<in> Pow A",
      SOME "x \<subseteq> A \<Longrightarrow> f x \<subseteq> A"),
    (ctxt, "x \<in> Pow A \<Longrightarrow> f x \<in> Pow A", SOME "x \<in> Pow A \<Longrightarrow> f x \<in> Pow A")];

  (*two rules added to the selector Simpset that rewrite in a cycle at one position: each entry
    leaves the least term of the cycle, spin n, and rewrites the rest of what it is given,
    whatever the option simp_loop_detection says in the context of the caller; none raises LOOP.
    An entry warns once a call where that context is visible, else not at all*)
  val _ =
    let
      val cycle = added @{thms turn_spin spin_turn};
      val one = "(monoid.one (group.monoid int.group))";
      val pair = cterm ("(turn n, " ^ one ^ ")");
      val prop = "turn n = m \<Longrightarrow> P (turn n) " ^ one;
      val prop_ct = Thm.cterm_of ctxt (Syntax.read_prop ctxt prop);
      val goal = "P (turn n) " ^ one;
      fun rhs th =
        Protocol_Message.clean_output (Syntax.string_of_term ctxt (Thm.term_of (Thm.rhs_of th)));
      (*each entry, what it makes of its input on the context c, and what it is to make*)
      val rows =
       [("selector_rewrite", fn c => Option.map rhs (Concept_Type.selector_rewrite c pair),
          SOME "(spin n, 0)"),
        ("selector_conv", fn c => SOME (rhs (Concept_Type.selector_conv c pair)),
          SOME "(spin n, 0)"),
        ("selector_full_conv", fn c => SOME (rhs (Concept_Type.selector_full_conv c prop_ct)),
          SOME "spin n = m \<Longrightarrow> P (spin n) 0"),
        ("selector_simp_tac",
          fn c => Option.map commas (left (Concept_Type.selector_simp_tac c [] 1) goal),
          SOME "P (spin n) 0"),
        ("selector_simplify", fn c => simplified c prop,
          SOME "spin n = m \<Longrightarrow> P (spin n) 0")];
      val runs =
        ["none", "skip", "error"] |> maps (fn option => [true, false] |> map (fn visible =>
          let
            val c =
              cycle
              |> Config.put Raw_Simplifier.simp_loop_detection option
              |> Context_Position.set_visible visible;
            val results =
              rows |> map (fn (_, f, _) =>
                Thread_Messages.warnings (fn () => f c handle Raw_Simplifier.LOOP => SOME "LOOP")
                ||> length);
          in ((option, visible), results) end));
      fun wrong ((_, visible), results) =
        results <> map (fn (_, _, expected) => (expected, if visible then 1 else 0)) rows;
      fun report ((option, visible), results) =
        (option ^ (if visible then ", visible:" else ", not visible:")) ::
        map2 (fn (name, _, _) => fn (a, warnings) =>
          "  " ^ name ^ ": " ^ the_default "none" a ^ ", warnings: " ^ string_of_int warnings)
          rows results;
    in
      (case filter wrong runs of
        [] => ()
      | bad => error (cat_lines (maps report bad)))
    end;
\<close>


section \<open>the bound in the units of work\<close>

text \<open>what a selector reads of a structure is made by the fixed rules of the package, apart from
  the counters around the call, and kept: a bound around a call counts the same whether the
  equation was made at that call or found stored.  What it counts is the one step of the
  simplifier that uses the equation\<close>
setup \<open>B.def true ("sbc", "monoid") B.monoid [("carrier", "UNIV"), ("mult", "(+)"), ("one", "0")]
  #> snd\<close>
ML \<open>
  val ctxt = \<^context>;
  (*the steps that rewriting s counts on a bound around the call*)
  fun steps s =
    the (Simp_Steps.limited 100000 (fn ctxt' =>
      (Concept_Type.selector_conv ctxt' (Thm.cterm_of ctxt' (Syntax.read_term ctxt' s));
       the (Simp_Steps.count ctxt'))) ctxt);
  fun twice s = (steps s, steps s);
  (*the instance is new: its value is made at the first call and found stored at the second*)
  val fixed = twice "monoid.mult sbc.monoid";
  (*through the views of an instance to its source, then the leaf of the source*)
  val through = twice "monoid.mult (group.monoid (ordered_group.group z.og))";
  val _ =
    if fixed = (1, 1) andalso #1 through = #2 through then ()
    else error ("steps: " ^ @{make_string} (fixed, through));
\<close>


section \<open>what a unit that reaches its bound says under concept_fact_trace\<close>

text \<open>the unit that gives none for want of steps says so once, with what it was simplifying: a
  term, a proposition, or the equation of the two terms it was to make the same.  Nothing without
  the option, and nothing from a unit that ends within its bound\<close>
ML \<open>
  (*what this thread traces while f runs*)
  fun traced f = #2 (Thread_Messages.tracing f);
  fun stopped s =
    "the selector Simpset stopped: it reached its bound of 150 simplifier steps\n" ^
    "  simplifying: " ^ s;
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val on = Config.put Concept_Type.trace true;
  val cterm = Thm.cterm_of ctxt o Syntax.read_term ctxt;
  val endless = "g (\<forall>a f h. (\<forall>y. f y = h (f (Suc y))) \<longrightarrow> f a < x)";
  val endless_ct = cterm (endless ^ " :: bool");
  (*a goal state with two subgoals, the second with a premise*)
  val two =
    Logic.mk_conjunction (apply2 (Syntax.read_prop ctxt) ("P (tagged n)", "Q \<Longrightarrow> " ^ endless))
    |> Thm.cterm_of ctxt |> Goal.init |> Goal.conjunction_tac 1 |> Seq.hd;
  val growing =
    Context.proof_map (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms grow_step}))
      ctxt;
  val results =
   [("a term", [stopped endless], fn () => ignore (Concept_Type.selector_rewrite (on ctxt) endless_ct)),
    ("the same by selector_conv", [stopped endless],
      fn () => ignore (Concept_Type.selector_conv (on ctxt) endless_ct)),
    ("the same by selector_full_conv", [stopped endless],
      fn () => ignore (Concept_Type.selector_full_conv (on ctxt) endless_ct)),
    ("without the option", [], fn () => ignore (Concept_Type.selector_rewrite ctxt endless_ct)),
    ("within the bound", [],
      fn () =>
        ignore (Concept_Type.selector_rewrite (on ctxt)
          (cterm "monoid.mult (group.monoid int.group) 2 3"))),
    ("the subgoal of the tactic", [stopped ("Q \<Longrightarrow> " ^ endless)],
      fn () => ignore (Seq.pull (Concept_Type.selector_simp_tac (on ctxt) [] 2 two))),
    ("no such subgoal", [],
      fn () => ignore (Seq.pull (Concept_Type.selector_simp_tac (on ctxt) [] 3 two))),
    ("a theorem", [stopped "B \<Longrightarrow> R (grow 0)"],
      fn () => ignore (Concept_Type.selector_simplify (on growing)
        (Skip_Proof.make_thm thy (Syntax.read_prop ctxt "B \<Longrightarrow> R (grow 0)")))),
    (*the comparison is the unit, not the conversions of the two values within it; the values
      are not found the same, so step one gives an equality to prove*)
    ("two values of a field", [stopped "{x. \<forall>a f h. (\<forall>y. f y = h (f (Suc y))) \<longrightarrow> f a < x} = UNIV"],
      fn () =>
        \<^assert> (not (null (#equalities (B.step_one_in on false true ("sbt", "og") B.og
          (map (pair true)
            ([("carrier", B.endless_set), ("ord.carrier", "UNIV"), ("ord.le", "(\<le>)")] @
              B.group @ [B.norm])) thy)))))]
    |> map (fn (name, expected, f) => (name, expected, traced f));
  val _ =
    (case filter (fn (_, expected, actual) => actual <> expected) results of
      [] => ()
    | bad =>
        error (cat_lines (maps (fn (name, _, actual) =>
          (name ^ ": " ^ string_of_int (length actual) ^ " traced") :: actual) bad)));
\<close>


section \<open>where a rewrite of the selector simproc comes from\<close>

text \<open>gg holds a leaf of its view u anonymously and maps its view t to it; jj maps that leaf of
  gg to a field, and gives a leaf of its view h a value\<close>
setup \<open>fn thy =>
  let
    val A = \<^typ>\<open>'a\<close>;
    fun full thy n = Sign.full_name thy (Binding.name n);
    fun declare n items thy =
      #2 (Concept_Type.declare {no_type_reuse = false, name = Binding.name n, args = [a],
        parent = NONE, items = items} thy);
    val pair = ([A], full thy "pair");
  in
    thy
    |> declare "gg"
      [field "z" A, view "u" pair [("b", "z")], view "t" pair [("a", "pair.a u")]]
    |> (fn thy' => thy' |> declare "jj"
      [field "y" A, view "g" ([A], full thy' "gg") [("u.a", "y")],
       view "h" pair [("a", "undefined")]])
    |> (fn thy' => thy' |> B.def false ("sbg", "gg") (full thy' "gg")
      [("z", "7"), ("u.a", "9"), ("t.b", "11")] |> snd)
    |> (B.def false ("sbo", "monoid") B.monoid [("carrier", "UNIV"), ("others", "sbc.monoid")]
      #> snd)
    |> (B.def false ("sbs", "group") B.group_c [("monoid", "sbc.monoid"), ("inv", "uminus")]
      #> snd)
  end\<close>

text \<open>a term, what the selector simproc makes of it in one step at its head, and where that
  comes from\<close>
ML \<open>
  val _ =
    let
      val ctxt = \<^context>;
      fun clause c i = Concept_Type.Comes_From_Clause (c, Position.line i);
      val member = Concept_Type.Comes_From_Instance;
      val header = Concept_Type.Comes_From_Concept;
      val rows =
       [(*a value of an instance: the clause that gives it; others = t's clause*)
        ("pair.b sbp.pair", SOME ("5 :: int", clause \<^const_name>\<open>sbp.pair\<close> 2)),
        ("monoid.carrier sbo.monoid", SOME ("UNIV :: int set", clause \<^const_name>\<open>sbo.monoid\<close> 1)),
        ("monoid.mult sbo.monoid i j",
          SOME ("monoid.mult sbc.monoid", clause \<^const_name>\<open>sbo.monoid\<close> 2)),
        (*one taken over from the member that the instance continues: that member*)
        ("monoid.carrier (group.monoid z.group)",
          SOME ("UNIV :: int set", member \<^const_name>\<open>z.monoid\<close>)),
        (*a source: likewise*)
        ("group.monoid sbs.group", SOME ("sbc.monoid", clause \<^const_name>\<open>sbs.group\<close> 1)),
        ("group.monoid z.group", SOME ("z.monoid", member \<^const_name>\<open>z.monoid\<close>)),
        (*a leaf that a header maps, on an instance too, or gives: the concept; the first such
          header on the way*)
        ("order.carrier (ordered_group.ord z.og)",
          SOME ("monoid.carrier (group.monoid (ordered_group.group z.og))",
            header \<^type_name>\<open>ordered_group\<close>)),
        ("pair.a (dd.v (ee.w sbe.ee))", SOME ("dd.x (ee.w sbe.ee)", header \<^type_name>\<open>dd\<close>)),
        ("pair.a (dd.v (ee.w (S :: int ee)))",
          SOME ("dd.x (ee.w (S :: int ee))", header \<^type_name>\<open>dd\<close>)),
        ("pair.a (gg.t sbg.gg)", SOME ("9 :: int", header \<^type_name>\<open>gg\<close>)),
        ("pair.a (jj.h (S :: int jj))", SOME ("undefined :: int", header \<^type_name>\<open>jj\<close>)),
        (*a view that only holds the leaf gives nothing: the instance, the header that maps the leaf
          farther on, or no rewrite at all*)
        ("pair.a (gg.u sbg.gg)", SOME ("9 :: int", clause \<^const_name>\<open>sbg.gg\<close> 2)),
        ("pair.a (gg.u (jj.g (S :: int jj)))",
          SOME ("jj.y (S :: int jj)", header \<^type_name>\<open>jj\<close>)),
        ("pair.a (gg.u (S :: int gg))", NONE),
        (*nothing to read*)
        ("monoid.carrier (S :: int monoid)", NONE)];
      fun right_side th = #2 (Logic.dest_equals (Logic.strip_imp_concl (Thm.prop_of th)));
    in
      rows |> List.app (fn (s, expected) =>
        let
          val actual =
            Concept_Type.rewrite_at_head ctxt (Syntax.read_term ctxt s)
            |> Option.map (apfst right_side);
        in
          if actual = Option.map (apfst (Syntax.read_term ctxt)) expected then ()
          else error ("rewrite_at_head at " ^ quote s ^ ": " ^ \<^make_string> actual)
        end)
    end;
\<close>


section \<open>clauses that are not transparent\<close>

text \<open>sbh is sbg with no transparent clause: no leaf of it unfolds.  A header still maps a
  leaf of it to another read of it, where the leaf stays.  Under a request for sbh, or for all
  instances, its values are read\<close>

setup \<open>fn thy =>
  B.def_marks false ("sbh", "gg") (Sign.full_name thy (Binding.name "gg"))
    [(false, ("z", "7")), (false, ("u.a", "9")), (false, ("t.b", "11"))] thy
  |> snd\<close>

ML \<open>
  val ctxt = \<^context>;
  val gg = Concept_Type.Comes_From_Concept \<^type_name>\<open>gg\<close>;
  val _ =
    U.expect_at_head ctxt "pair.a (gg.t sbh.gg)" (SOME ("pair.a (gg.u sbh.gg) :: int", gg));
  val _ = U.expect_at_head ctxt "pair.b (gg.u sbh.gg)" (SOME ("gg.z sbh.gg :: int", gg));
  val _ = U.expect_at_head ctxt "pair.a (gg.u sbh.gg)" NONE;
  val _ = U.expect_at_head ctxt "pair.b (gg.t sbh.gg)" NONE;
  val _ = U.expect_at_head ctxt "gg.z sbh.gg" NONE;
  val _ = U.becomes_in ctxt "pair.a (gg.t sbh.gg)" "pair.a (gg.u sbh.gg) :: int";
  val _ = U.becomes_in ctxt "pair.b (gg.u sbh.gg)" "gg.z sbh.gg :: int";
  val _ = U.becomes_in (U.request [\<^const_name>\<open>sbh.gg\<close>] ctxt) "pair.a (gg.t sbh.gg)" "9 :: int";
  val _ =
    U.becomes_in (Concept_Type.request_values Concept_Type.All_Instances ctxt)
      "pair.b (gg.u sbh.gg)" "7 :: int";
  val _ = U.becomes_in (U.request [\<^const_name>\<open>sbg.gg\<close>] ctxt) "gg.z sbh.gg" "gg.z sbh.gg";
\<close>

text \<open>A leaf of sbg and a leaf of sbh under the same selectors, in one run of the selector
  Simpset and in either order: what the cache keeps for the one is not given for the other.  The
  cache is keyed by the selector on the skeleton of the structure, which keeps the instance
  constants; where a leaf does not unfold the key has a variable in place of the instance\<close>

ML \<open>
  val ctxt = \<^context>;
  val _ =
    U.becomes_in ctxt
      "[pair.a (gg.t sbh.gg), pair.a (gg.t sbg.gg), pair.a (gg.u sbg.gg), pair.a (gg.u sbh.gg)]"
      "[pair.a (gg.u sbh.gg), 9, 9, pair.a (gg.u sbh.gg)] :: int list";
  val _ =
    U.becomes_in ctxt "[gg.z sbg.gg, gg.z sbh.gg, pair.b (gg.u sbh.gg), pair.b (gg.u sbg.gg)]"
      "[7, gg.z sbh.gg, gg.z sbh.gg, 7] :: int list";
\<close>

text \<open>The comparison of two values reads the values of every instance: a clause of sbk that gives
  sbh's leaf by its read is the same value as one that writes it\<close>

setup \<open>fn thy =>
  B.def_marks false ("sbk", "gg") (Sign.full_name thy (Binding.name "gg"))
    (map (pair false)
      [("z", "gg.z sbh.gg"), ("u.a", "9"), ("u.a", "pair.a (gg.t sbh.gg)"), ("t.b", "11")]) thy
  |> snd\<close>

ML \<open>
  val thy = \<^theory>;
  (*z of sbh as the comparison reads it, which differs from 8*)
  val _ =
    B.expect
     [B.equalities (B.def_marks false ("sbm", "gg") (Sign.full_name thy (Binding.name "gg"))
        [(false, ("z", "gg.z sbh.gg")), (false, ("z", "8")), (false, ("u.a", "9")),
         (false, ("t.b", "11"))]) thy]
     ["7 = 8"];
\<close>

end
