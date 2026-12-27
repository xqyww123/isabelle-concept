theory Pattern_Values_Test
  imports Instance_Test
begin

text \<open>A field value that begins with a pattern (ai-artifacts/CONCEPT_C_INSTANCE_PLAN.md 5.2):
  simp does not get it as it is, so that the field at variables stays as it is written; where
  the arguments are explicit tuples, the selector simproc gives the value reduced at its head.
  The value is walked at as many distinct variables as the field takes arguments: it begins
  with a pattern where its head ends stuck at a case of a datatype with one constructor, or a
  let of such a case, on one of those variables.\<close>

setup \<open>fn thy =>
  let
    fun def T (q, n) mult one =
      #2 o I.def_global (q, n) ([T], \<^type_name>\<open>monoid\<close>)
        [("carrier", "UNIV"), ("mult", mult), ("one", one)];
    val pv = def \<^typ>\<open>int \<times> int\<close>;
    fun pv' n mult = pv ("pv", n) mult "(0, 0)";
  in
    thy
    |> pv' "p1" "\<lambda>(a, b) (c, d). (a + c, b + d)"
    |> pv' "p2" "\<lambda>x y. case x of (a, b) \<Rightarrow> case y of (c, d) \<Rightarrow> (a + c, b + d)"
    |> pv' "p3" "\<lambda>x y. case (x, y) of ((a, b), (c, d)) \<Rightarrow> (a + c, b + d)"
    |> pv' "p5"
      ("\<lambda>x y. case x of (a, b) \<Rightarrow> case y of (c, d) \<Rightarrow> " ^
        "case prod.swap (a + c, b + d) of (s, t) \<Rightarrow> (t, s)")
    |> pv' "p5'" "\<lambda>(a, b) (c, d). case prod.swap (a + c, b + d) of (s, t) \<Rightarrow> (t, s)"
    |> pv' "p6" "\<lambda>x y. let (a, b) = x; (c, d) = y in (a + c, b + d)"
    |> pv' "p7" "\<lambda>(a, b). case prod.swap (a, b) of (s, t) \<Rightarrow> \<lambda>(c, d). (t + c, s + d)"
    |> pv' "p8" "\<lambda>(a, b) (c, d). let s = a + c in (s, s + b + d)"
    |> pv' "n1" "\<lambda>x y. case (x, y) of (a, b) \<Rightarrow> (fst a + fst b, snd a + snd b)"
    |> pv' "n2" "\<lambda>x y. case prod.swap (fst y, fst x) of (a, b) \<Rightarrow> (a + b, snd x + snd y)"
    |> def \<^typ>\<open>(int \<times> int) \<times> int\<close> ("pn", "nested")
      "\<lambda>((a, b), n) ((c, d), m). ((a + c, b + d), n + m)" "((0, 0), 0)"
    |> def \<^typ>\<open>int \<times> int \<Rightarrow> int\<close> ("pf", "f1")
      "\<lambda>f g p. case p of (a, b) \<Rightarrow> f p + g p" "\<lambda>_. 0"
    |> def \<^typ>\<open>int \<times> int \<Rightarrow> int\<close> ("pf", "f2")
      "\<lambda>f g (a, b). f (a, b) + g (b, a)" "\<lambda>_. 0"
    |> def \<^typ>\<open>int option\<close> ("po", "opt")
      "\<lambda>x y. case (x, y) of (Some a, Some b) \<Rightarrow> Some (a + b) | _ \<Rightarrow> None" "Some 0"
  end\<close>

text \<open>instances of a monoid on pairs with one parameter\<close>

setup \<open>fn thy =>
  let
    val T = \<^typ>\<open>int \<times> int\<close>;
    fun def n (x, U) mult thy =
      let
        val ([x'], ctxt) =
          Proof_Context.add_fixes [(Binding.name x, SOME U, NoSyn)]
            (Proof_Context.init_global thy);
      in
        Concept_Type.define_instance ctxt
          {family = NONE, name = I.qb "pz" n, define = true,
           concept = ([T], \<^type_name>\<open>monoid\<close>), params = [Free (x', U)],
           where_ =
            map (pair true o apfst I.path)
             [("carrier", "UNIV"), ("mult", mult), ("one", "(0, 0)")],
           premises = [], conditions = NONE} thy
        |> I.no_equalities thy
        |> #2
      end;
  in
    thy
    |> def "shift" ("z", T)
      "\<lambda>(a, b) (c, d). case z of (u, v) \<Rightarrow> (a + c + u, b + d + v)"
    |> def "via" ("h", T --> T)
      "\<lambda>x y. case (x, y) of (a, b) \<Rightarrow> case h a of (c, d) \<Rightarrow> (c + fst b, d + snd b)"
    |> def "direct" ("h", T --> T)
      "\<lambda>x y. case h x of (a, b) \<Rightarrow> case y of (c, d) \<Rightarrow> (a + c, b + d)"
  end\<close>

ML \<open>
structure P =
struct
  val ctxt = \<^context>;
  fun show t = Protocol_Message.clean_output (Syntax.string_of_term ctxt t);
  fun simp t = Thm.term_of (Thm.rhs_of (Simplifier.rewrite ctxt (Thm.cterm_of ctxt t)));
  (*simp rewrites s to expected, the two read together*)
  fun gives s expected =
    let
      val [t, e] = Syntax.read_terms ctxt [s, expected];
      val u = simp t;
    in
      if u aconv e then ()
      else error ("simp rewrote " ^ quote s ^ " to " ^ quote (show u) ^ ", not " ^ quote expected)
    end;
  fun stays s = gives s s;
  (*simp rewrites s, and no monoid.mult is left*)
  fun rewritten s =
    let
      val t = Syntax.read_term ctxt s;
      val u = simp t;
    in
      if not (u aconv t) andalso
        not (Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>monoid.mult\<close>) u)
      then ()
      else error ("simp rewrote " ^ quote s ^ " to " ^ quote (show u))
    end;
  fun mult n args = "monoid.mult pv." ^ n ^ " " ^ args;
  (*six spellings of one value that begins with a pattern*)
  val patterns = ["p1", "p2", "p3", "p5", "p5'", "p6"];
  (*the field on pairs, with no case left*)
  val sums =
    "(\<lambda>x y. (fst x + fst y, snd x + snd y)) :: " ^
      "int \<times> int \<Rightarrow> int \<times> int \<Rightarrow> int \<times> int";
end
\<close>


section \<open>values that begin with a pattern, at variables\<close>

text \<open>the field stays: a pattern abstraction, a case on each parameter, a case on the tuple of
  the parameters, such cases followed by a case on a computed term, a let of the parameters\<close>
ML \<open>
  val _ = List.app (fn n => P.stays (P.mult n "x y")) P.patterns;
\<close>

text \<open>a nested pattern stays at variables, and where a part of an explicit tuple that the
  pattern takes apart is a variable\<close>
ML \<open>
  val _ = P.stays "monoid.mult pn.nested x y";
  val _ = P.stays "monoid.mult pn.nested (p, n) ((c, d), m)";
\<close>


section \<open>values that compute the same and begin with no pattern\<close>

text \<open>a case on the tuple of the parameters that takes no part of it apart, and a case on a
  computed term: simp gets the value, and no case on a variable is left\<close>
ML \<open>
  val _ = P.gives "monoid.mult pv.n1" P.sums;
  val _ = P.gives "monoid.mult pv.n2" P.sums;
  val _ = P.gives "monoid.mult pv.n1 (a, b) (c, d)" "(a + c, b + d)";
  val _ = P.gives "monoid.mult pv.n2 (a, b) (c, d)" "(a + c, b + d)";
\<close>


section \<open>values that begin with a pattern, at explicit tuples\<close>

text \<open>an explicit tuple for the first argument only: the field stays\<close>
ML \<open>
  val _ = List.app (fn n => P.stays (P.mult n "(a, b) y")) P.patterns;
\<close>

text \<open>explicit tuples for both arguments: the value reduced, also where a case on a computed
  term follows the pattern\<close>
ML \<open>
  val _ = List.app (fn n => P.gives (P.mult n "(a, b) (c, d)") "(a + c, b + d)") P.patterns;
\<close>

text \<open>the field applied to itself at variables stays: the case meets an argument that is not a
  variable\<close>
ML \<open>
  val _ =
    List.app (fn n => P.stays (P.mult n ("(" ^ P.mult n "x y" ^ ") z")))
      ["p1", "p2", "p3", "p5", "p6"];
\<close>

text \<open>a nested pattern at explicit tuples\<close>
ML \<open>
  val _ = P.gives "monoid.mult pn.nested ((a, b), n) ((c, d), m)" "((a + c, b + d), n + m)";
\<close>

text \<open>a plain let after the pattern ends the reduction: the let stays as simp keeps it\<close>
ML \<open>
  val _ = P.gives "monoid.mult pv.p8 (a, b) (c, d)" "let s = a + c in (s, s + b + d)";
\<close>

text \<open>the rewrite at the head is that of the field with its arguments, and comes from the clause
  of the instance; at variables there is none\<close>
ML \<open>
  fun comes_from s =
    Option.map #2 (Concept_Type.rewrite_at_head P.ctxt (Syntax.read_term P.ctxt s));
  val _ =
    \<^assert> (comes_from (P.mult "p1" "(a, b) (c, d)") =
      SOME (Concept_Type.Comes_From_Clause (\<^const_name>\<open>pv.p1\<close>, Position.none)));
  val _ = \<^assert> (is_none (comes_from (P.mult "p1" "x y")));
\<close>


section \<open>other values\<close>

text \<open>a carrier of function type: the field takes two arguments, and a pattern on a further
  argument is no pattern of the value.  simp gets the value\<close>
ML \<open>
  val _ = P.rewritten "monoid.mult pf.f1";
  val _ = P.rewritten "monoid.mult pf.f2";
  val _ = P.gives "monoid.mult pf.f1 f g (a, b)" "f (a, b) + g (a, b)";
  val _ = P.gives "monoid.mult pf.f2 f g (a, b)" "f (a, b) + g (b, a)";
\<close>

text \<open>a pattern on a datatype with several constructors is none: simp gets the value\<close>
ML \<open>
  val _ = P.rewritten "monoid.mult po.opt";
\<close>

text \<open>a case on a computed term between two patterns, at explicit tuples; a case on a
  parameter of the instance after the pattern, at explicit tuples\<close>
ML \<open>
  val _ = P.gives "monoid.mult pv.p7 (a, b) (c, d)" "(a + c, b + d)";
  val _ = P.rewritten "monoid.mult (pz.shift z) (a, b) (c, d)";
\<close>

text \<open>a case on a parameter of the instance applied to an argument of the field: on a variable,
  a case on a computed term, and simp gets the value; on an abstraction, the value reduced at
  it is that of pv.p2, which begins with a pattern, and the field stays; so too where that case
  follows a case on the tuple of the arguments (pz.via)\<close>
ML \<open>
  val _ = P.rewritten "monoid.mult (pz.direct h) x y";
  val _ = P.stays "monoid.mult (pz.direct (\<lambda>z. z)) x y";
  val _ = P.stays "monoid.mult (pz.direct (\<lambda>z. z))";
  val _ =
    \<^assert> (is_none (Concept_Type.selector_equation P.ctxt
      (Syntax.read_term P.ctxt "monoid.mult (pz.direct (\<lambda>z. z))")));
  val _ = P.stays "monoid.mult (pz.via (\<lambda>z. z)) x y";
\<close>


section \<open>the field at fewer arguments than it takes\<close>

text \<open>the selector simproc gives no equation, and so the attribute concept_selector none, also
  where the value at these arguments would hold a case on a variable\<close>
ML \<open>
  val _ =
    \<^assert> (is_none (Concept_Type.selector_equation P.ctxt
      (Syntax.read_term P.ctxt "monoid.mult pv.p2 x")));
\<close>

end
