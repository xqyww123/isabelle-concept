(*the for at the end of an assumes clause of a header (concept A1, 2026-12-12): what a header with
  several clauses declares, the one type that a for gives its variable, where the variable is
  bound, and the names of the header that it hides.  The rules are those of
  ai-artifacts/CONCEPT_DESIGN_A_DECLARATION.md 1.4 and 2.2; T1 to T12 keep the numbers of the
  tests in section 8 of ai-artifacts/concept_A_header_for_design_2026-12-12/design.md.  What is
  refused, with its text, is in Command_Errors_Test*)
theory Header_For_Test
  imports Header_Attribute_Test
begin

section \<open>What the checks share\<close>

ML \<open>
structure HF =
struct

(*the conjuncts of the definition of a concept that its assumptions make, in their order: those
  after the conjuncts of its parents*)
fun conjuncts thy name =
  let
    val {def, components, ...} = Concept_Package.the_concept thy name;
    val parents =
      components |> filter (fn {kind, ...}: Concept_Package.component =>
        (case kind of
          Concept_Package.Major _ => true
        | Concept_Package.View _ => true
        | _ => false));
  in drop (length parents) (HOLogic.conjuncts (#2 (Logic.dest_equals (Thm.prop_of def)))) end;

(*the variables that the universal quantifiers at the head of a conjunct bind, with their types*)
fun binders (Const (\<^const_name>\<open>All\<close>, _) $ Abs (x, T, t)) = (x, T) :: binders t
  | binders _ = [];
val names = map #1 o binders;

(*the type parameter 'a of a concept, as a definition has it*)
fun is_param (TVar (("'a", _), _)) = true
  | is_param (TFree ("'a", _)) = true
  | is_param _ = false;

fun has_const c = Term.exists_Const (fn (c', _) => c' = c);

(*the binders of the conjuncts of the assumptions of a header*)
fun binders_of s =
  let val (name, thy) = HA.declare s in map binders (conjuncts thy name) end;

end
\<close>


section \<open>T1: two clauses, the second with a for\<close>

concept 'a nm = "'a group" + norm :: "'a \<Rightarrow> nat"
  + assumes tri: "norm (mult x y) \<le> norm x + norm y"
  + assumes nonneg: "0 \<le> norm x" and zero: "norm x = 0 \<longleftrightarrow> x = one" for x

ML \<open>
  val thy = \<^theory>;
  (*the undeclared x y closed in the first clause; x of the for, one variable of one type,
    closed in each proposition of the second on its own*)
  val conjuncts = HF.conjuncts thy \<^const_name>\<open>nm\<close>;
  val _ = \<^assert> (map HF.names conjuncts = [["x", "y"], ["x"], ["x"]]);
  val _ = \<^assert> (forall (HF.is_param o #2) (maps HF.binders conjuncts));
  val _ =
    HA.check (HA.show thy @{thm nm.tri})
      ("nm ?\<S> \<Longrightarrow> nm.norm ?\<S> (monoid.mult (group.monoid (nm.group ?\<S>)) ?x ?y) \<le> " ^
        "nm.norm ?\<S> ?x + nm.norm ?\<S> ?y");
  val _ = HA.check (HA.show thy @{thm nm.nonneg}) "nm ?\<S> \<Longrightarrow> 0 \<le> nm.norm ?\<S> ?x";
  val _ =
    HA.check (HA.show thy @{thm nm.zero})
      "nm ?\<S> \<Longrightarrow> (nm.norm ?\<S> ?x = 0) = (?x = monoid.one (group.monoid (nm.group ?\<S>)))";
\<close>


section \<open>T2 to T8: the type that a for gives, and where it binds\<close>

ML \<open>
  (*T2: one type through the for, nat in both propositions; without the for, a is refused
    (f1a of Command_Errors_Test)*)
  val (hf2, thy2) =
    HA.declare "'a hf2 = \"'a group\" + assumes a: \"x = x\" and b: \"x + (1::nat) = 2\" for x";
  val _ =
    \<^assert> (member (op =) (Term.add_vars (Thm.prop_of (HA.fact thy2 hf2 "a")) [])
      (("x", 0), \<^typ>\<open>nat\<close>));

  (*T3: two types for the one variable: Isabelle's own text*)
  val _ =
    \<^assert> (String.isPrefix "Type unification failed"
      (HA.error_of "'a hf3 = \"'a group\" + assumes a: \"x = (1::nat)\" and b: \"x = True\" for x"));

  (*T4: types written in the for: one variable, two names of one type, two variables*)
  val _ =
    \<^assert> (case HF.binders_of "'a hf4 = \"'a group\" + assumes a: \"x = x\" for x :: 'a" of
      [[("x", T)]] => HF.is_param T
    | _ => false);
  (*y = x, not x = y, whose inner quantifier the definition keeps eta-contracted, without a name*)
  val _ =
    \<^assert> (case HF.binders_of "'a hf4 = \"'a group\" + assumes a: \"y = x\" for x y :: 'a" of
      [[("x", T), ("y", U)]] => HF.is_param T andalso HF.is_param U
    | _ => false);
  val _ =
    \<^assert>
      (case
        HF.binders_of
          "'a hf4 = \"'a group\" + assumes a: \"n = 0 \<longrightarrow> x = x\" for x :: 'a and n :: nat"
       of
        [[("x", T), ("n", U)]] => HF.is_param T andalso U = \<^typ>\<open>nat\<close>
      | _ => false);

  (*T6: a variable of the for that no proposition has: no quantifier, no warning*)
  val ((hf6, thy6), seen6) =
    with_warnings (fn () =>
      HA.declare
        "'a hf6 = \"'a group\" + norm :: \"'a \<Rightarrow> nat\" + assumes a: \"0 \<le> norm y\" for x");
  val _ = if null seen6 then () else error ("warnings:\n" ^ cat_lines seen6);
  val _ = \<^assert> (map HF.names (HF.conjuncts thy6 hf6) = [["y"]]);
  (*accepted even with a type that is no type parameter, which no proposition keeps; x is
    closed in a alone*)
  val ((hf6b, thy6b), seen6b) =
    with_warnings (fn () =>
      HA.declare
        ("'a hf6b = \"'a group\" + norm :: \"'a \<Rightarrow> nat\"" ^
          " + assumes a: \"0 \<le> norm x\" and b: \"0 \<le> norm y\" for x and z :: 'b"));
  val _ = if null seen6b then () else error ("warnings:\n" ^ cat_lines seen6b);
  val _ = \<^assert> (map HF.names (HF.conjuncts thy6b hf6b) = [["x"], ["y"]]);

  (*T7: the same name in two clauses, two variables of two types*)
  val _ =
    \<^assert>
      (HF.binders_of
        ("'a hf7 = \"'a group\" + assumes a: \"x = (1::nat)\" for x" ^
          " + assumes b: \"x = True\" for x") =
       [[("x", \<^typ>\<open>nat\<close>)], [("x", \<^typ>\<open>bool\<close>)]]);

  (*T8: the variables of the for outermost, the undeclared ones inside*)
  val _ =
    \<^assert>
      (map (map #1)
        (HF.binders_of
          ("'a hf8 = \"'a group\" + norm :: \"'a \<Rightarrow> nat\"" ^
            " + assumes a: \"norm (mult y x) = norm (mult x y)\" for x")) =
       [["x", "y"]]);
\<close>


section \<open>T9, T10: attributes and the rule of the simplifier, as without the for\<close>

ML \<open>
  val plain = "hax ?\<S> \<Longrightarrow> hax.rx ?\<S> ?x ?x";
  (*T9: [simp] keeps the theorem with ?x; [of e] instantiates the variable of the for*)
  val (hax9, thy9) = HA.declare (HA.one "r_refl" "simp" "rx x x" ^ " for x");
  val _ = \<^assert> (map (HA.show thy9) (HA.declared_with thy9 hax9 "simp") = [plain]);
  val (hax9b, thy9b) = HA.declare (HA.one "r_refl" "of e" "rx x x" ^ " for x");
  val _ =
    HA.check (HA.show thy9b (HA.fact thy9b hax9b "r_refl"))
      "hax ?\<S> \<Longrightarrow> hax.rx ?\<S> (hax.e ?\<S>) (hax.e ?\<S>)";

  (*T10: C ?S ==> assumption == True, the same with the for and without it*)
  fun header_rules s =
    let val (name, thy) = HA.declare s
    in map (HA.show thy) (Concept_Package.header_rules thy name) end;
  val with_for = header_rules (HA.one "r_refl" "" "rx x x" ^ " for x");
  val _ = \<^assert> (not (null with_for));
  val _ = \<^assert> (with_for = header_rules (HA.one "r_refl" "" "rx x x"));
\<close>


section \<open>T12: a mixfix on a variable of the for, read in its clause only\<close>

concept 'a hf12 = "'a group"
  + assumes a: "x \<oplus> y = mult x y" for f (infixl "\<oplus>" 65)

ML \<open>
  val _ = \<^assert> (map HF.names (HF.conjuncts \<^theory> \<^const_name>\<open>hf12\<close>) = [["f", "x", "y"]]);
  (*in the next clause, and in the block, the notation is not there: Isabelle's own text*)
  val _ =
    \<^assert> (String.isSubstring "Failed to parse prop"
      (HA.error_of
        ("'a hf12b = \"'a group\" + assumes a: \"x \<oplus> y = mult x y\" for f (infixl \"\<oplus>\" 65)" ^
          " + assumes b: \"x \<oplus> y = y\"")));
  val _ =
    \<^assert> (String.isSubstring "Failed to parse term"
      (run_in \<^theory> "context hf12 begin term \"x \<oplus> y\" end"));
\<close>


section \<open>A variable of the for hides a name of the header in its clause, as \<open>\<And>\<close> does\<close>

text \<open>Each with a proposition that determines the type of the variable\<close>

ML \<open>
  (*the conjunct of the one assumption of a header, with the name of the concept*)
  fun only_conjunct s =
    let val (name, thy) = HA.declare s
    in (name, the_single (HF.conjuncts thy name)) end;

  (*an own field: the variable of the for in a, the field in b*)
  val (hfh, thyh) =
    HA.declare
      ("'a hfh = \"'a group\" + norm :: \"'a \<Rightarrow> nat\"" ^
        " + assumes a: \"norm (x :: 'a) = (0 :: nat)\" for norm + assumes b: \"norm x = norm x\"");
  val norm_field = Long_Name.append hfh "norm";
  val _ =
    \<^assert> (case HF.conjuncts thyh hfh of
      [a, b] =>
        HF.names a = ["norm", "x"] andalso not (HF.has_const norm_field a) andalso
          HF.has_const norm_field b
    | _ => false);

  (*an inherited field, which the context of the header fixes until zone D's reading is merged*)
  val (_, hfi) =
    only_conjunct "'a hfi = \"'a group\" + assumes a: \"carrier = (UNIV :: 'a set)\" for carrier";
  val _ =
    \<^assert> (case HF.binders hfi of
      [("carrier", Type (\<^type_name>\<open>set\<close>, [T]))] => HF.is_param T
    | _ => false);
  val _ = \<^assert> (not (HF.has_const \<^const_name>\<open>monoid.carrier\<close> hfi));

  (*a parent with a qualifier*)
  val (hfq, hfq_a) =
    only_conjunct
      ("'a hfq = \"'a group\" + ord: \"'a order\" where carrier = carrier" ^
        " + assumes a: \"ord = (ord :: 'a order)\" for ord");
  val _ = \<^assert> (HF.names hfq_a = ["ord"]);
  val _ = \<^assert> (not (HF.has_const (Long_Name.append hfq "ord") hfq_a));

  (*the structure*)
  val (_, hfs) = only_conjunct "'a hfs = \"'a group\" + assumes a: \"\<S> = (0 :: nat)\" for \<S>";
  val _ = \<^assert> (HF.binders hfs = [("\<S>", \<^typ>\<open>nat\<close>)]);
\<close>


section \<open>A mark in a proposition of a clause governs that proposition only\<close>

text \<open>Each proposition of a clause is checked as a statement of its own, the type inference shared
  (CONCEPT_DESIGN_A_DECLARATION.md 2.2).  hfm has no mult of its own.  Governing the whole clause,
  the mark on G, written first, would give mult in b the structure G.  c is the proposition of b
  alone in its clause\<close>

concept 'a hfm = "'a order"
  + assumes a: "monoid G \<lbrakk>structure\<rbrakk> \<Longrightarrow> mult x x = x"
    and b: "monoid H \<lbrakk>structure\<rbrakk> \<Longrightarrow> mult x x = x" for G H :: "'a monoid"
  + assumes c: "monoid H \<lbrakk>structure\<rbrakk> \<Longrightarrow> mult x x = x" for H :: "'a monoid"

ML \<open>
  (*mult on the variable of the outer of two quantifiers*)
  val on_outer =
    Term.exists_subterm (fn Const (\<^const_name>\<open>monoid.mult\<close>, _) $ Bound 1 => true | _ => false);
  val _ =
    \<^assert> (case HF.conjuncts \<^theory> \<^const_name>\<open>hfm\<close> of
      [a, b, c] =>
        (*in a the mark governs: mult is that of G*)
        HF.names a = ["G", "x"] andalso on_outer a andalso
        (*b has no G and reads as c*)
        HF.names b = ["H", "x"] andalso on_outer b andalso b aconv c
    | _ => false);
\<close>


section \<open>What declare' tells of the assumptions, and the attributes it asks for\<close>

text \<open>For a caller that declares a concept as data (TAT): per proposition, the variables that the
  command closed by itself and those of the for that do not occur in it; per assumption, the
  attributes that the caller adds, after those written, as if written there\<close>

concept 'a hfd = elems :: "'a set" + mul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"

ML \<open>
local

val thy = \<^theory>;
fun told s =
  #2 (#1 (Concept_Package.declare' (K (K (K []))) (HA.header s) thy))
  |> map (fn {undeclared, unused_for, ...}: Concept_Package.read_assumption =>
    (undeclared, unused_for));
fun expect actual expected =
  if actual = expected then () else error ("Unexpected: " ^ \<^make_string> actual);
val src = Token.make_src ("intro", Position.none) [];
fun is_member (Const (\<^const_name>\<open>Set.member\<close>, _)) = true
  | is_member _ = false;
(*intro on an assumption about membership; what ask was given, the latest first*)
val given = Unsynchronized.ref ([]: (Proof.context * binding * term list) list);
fun ask ctxt a props =
  (given := (ctxt, a, props) :: ! given;
   if exists (Term.exists_subterm is_member) props then [src] else []);
fun header atts_t =
  "'a hfd4 = \"'a hfd\" + assumes s [simp]: \"mul x x = x\"" ^
  " and t [" ^ atts_t ^ "]: \"mul x y \<in> elems\"";
val ((_, told_ask), thy_ask) = Concept_Package.declare' ask (HA.header (header "simp")) thy;
val (name_written, thy_written) = HA.declare_in thy (header "simp, intro");
fun kept thy =
  Concept_Package.header_assumes thy name_written |> map (fn (a, facts) =>
    (Binding.name_of (#1 a),
      facts |> map (fn (ths, srcs) => (map Thm.prop_of ths, map (#1 o Token.name_of_src) srcs))));

in

(*an inherited name is read through the table, so it is no variable; x is*)
val _ =
  expect (told "'a hfd1 = \"'a hfd\" + assumes r: \"x \<in> elems \<Longrightarrow> mul x x \<in> elems\"")
    [([["x"]], [[]])];
(*a misspelt component is a variable that the command closed; a dummy is none; per proposition*)
val _ =
  expect (told
    ("'a hfd2 = \"'a hfd\" + assumes m: \"mul x y \<in> elemz\" and d: \"mul _ x \<in> elems\"" ^
      " and two: \"mul x x \<in> elems\" \"mul y elemz \<in> elems\""))
    [([["x", "y", "elemz"]], [[]]), ([["x"]], [[]]), ([["x"], ["y", "elemz"]], [[], []])];
(*a variable of the for is never closed by the command; one is unused in a proposition where
  it occurs only under the user's own \<And>*)
val _ =
  expect (told
    ("'a hfd3 = \"'a hfd\" + assumes f: \"mul x y \<in> elems\"" ^
      " and g: \"\<And>z. mul z x \<in> elems\" for x y z :: 'a"))
    [([[]], [["z"]]), ([[]], [["y", "z"]])];

(*ask is given each assumption's name, in order, and its propositions over the structure, the
  inherited name read, in the context in which they were checked: there the structure is fixed*)
val _ = expect (map (Binding.name_of o #2) (rev (! given))) ["s", "t"];
val _ =
  \<^assert> (length (! given) = 2 andalso
    forall (fn (ctxt, _, props) =>
        forall (fn prop =>
            let val frees = Term.add_free_names prop [] in
              not (member (op =) frees "elems") andalso not (null frees) andalso
              forall (Variable.is_fixed ctxt) frees
            end) props)
      (! given));
(*added as ask answered; the theory as with the attributes written after the others*)
val _ =
  \<^assert> (map (map (#1 o Token.name_of_src) o #added) told_ask = [[], ["intro"]]);
val _ =
  \<^assert> (kept thy_ask = kept thy_written andalso
    map #1 (kept thy_written) = ["s", "t"] andalso
    (case kept thy_written of
      [_, (_, [(_, [simp, intro])])] =>
        Long_Name.base_name simp = "simp" andalso Long_Name.base_name intro = "intro"
    | _ => false));

end
\<close>

end
