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


section \<open>Term bindings of a concept\<close>

concept 'a ab_root = ab_point :: 'a + ab_next :: "'a \<Rightarrow> 'a"
  + abbrevs ?p = ab_point and ?op = ab_next and ?xs = "[]"
  + assumes first: "?op ?p = ?p"
  + abbrevs ?p = "?op ?p" and ?old = "?p"
  + assumes second: "?p = ab_next ?old" and third: "?old = ab_point" for ab_point :: 'a
  + abbrevs ?self = "\<S>" and ?saved.3 = "(?old, ?p)"
begin

lemma saved: "?saved.3 = (ab_point, ab_next ab_point)" by (rule refl)
lemma self: "?self = \<S>" by (rule refl)
lemma poly: "(?xs :: nat list, ?xs :: bool list) = ([], [])" by (rule refl)
lemma inner: abbrevs ?p = "True" shows "?p" by (rule TrueI)
lemma outer: "?p = ab_next ab_point" by (rule refl)

ML \<open>
(*Concept_Package.block_abbrevs: each name of the header once, each bound in the block*)
val bs = Concept_Package.block_abbrevs \<^context>;
val _ = \<^assert> (eq_set (op =) (map #1 bs,
  [("old", 0), ("op", 0), ("p", 0), ("saved", 3), ("self", 0), ("xs", 0)]));
val _ = \<^assert> (not (has_duplicates (op =) (map #1 bs)));
val _ = \<^assert> (forall (Vartab.defined (Variable.binds_of \<^context>) o #1) bs);
\<close>

end

lemma (in ab_root) unchanged: "?p = ab_next ab_point" by (rule refl)
context ab_root begin
lemma old: "?old = ab_point" by (rule refl)
end

ML \<open>
val _ = \<^assert> (not (Vartab.defined (Variable.binds_of \<^context>) ("p", 0)));
val _ = \<^assert> (Thm.nprems_of @{thm ab_root.saved} = 1);
val _ = \<^assert> (null (Concept_Package.header_assumes \<^theory> \<^const_name>\<open>ab_root\<close>));
(*the for binds the right operand only*)
val _ = \<^assert> (case HOLogic.dest_Trueprop (Thm.concl_of @{thm ab_root.third}) of
    Const (\<^const_name>\<open>HOL.eq\<close>, _) $ (Const (\<^const_name>\<open>ab_root.ab_point\<close>, _) $ _) $ Var _ => true
  | _ => false);
\<close>

concept 'b ab_child = "'b list ab_root" + ab_tag :: 'b
  + abbrevs ?new = "ab_tag # ?p"
  + assumes child: "?new = ab_tag # ab_next ab_point"

context ab_child begin
lemma inherited: "?new = ab_tag # ab_next ab_point" by (rule refl)
lemma projected: "?self = ab_child.ab_root \<S>" by (rule refl)
lemma inherited_poly: "(?xs :: nat list, ?xs :: bool list) = ([], [])" by (rule refl)
end

concept 'b ab_refinement = "'b ab_child" + abbrevs ?p = "True" and ?copy = "?p"
lemma (in ab_refinement) replaced: "?p = True" by (rule refl)
lemma (in ab_refinement) before: "?copy = ab_next ab_point" by (rule refl)

concept ab_edge = ab_flag :: bool + abbrevs ?edge_self = "\<S>"
concept ab_middle = ab_edge + abbrevs ?mid = "True"
concept ab_final = ab_edge + assumes side: "ab_middle ?edge_self"
lemma (in ab_final) inherited_side: "?mid = True" by (rule refl)

text \<open>The block reads a name as the end of the header does. A parent that an assumption
  makes only adds names; the first such assumption that has a name gives it.\<close>

concept ab_low = ab_b :: bool + abbrevs ?b = ab_b
concept ab_high = ab_low + abbrevs ?b = "True" and ?high = "False"
concept ab_both = ab_low + assumes s: "ab_high \<S>" + assumes a: "?b"
context ab_both begin
lemma "ab_b" by (fact a[OF ab_both_axiom])
lemma kept: "?b = ab_b" by (rule refl)
lemma added: "?high = False" by (rule refl)
end
concept ab_below = ab_both + abbrevs ?seen = "(?b, ?high)"
lemma (in ab_below) "?seen = (ab_b, False)" by (rule refl)

concept ab_left = ab_low + abbrevs ?side = "True"
concept ab_right = ab_low + abbrevs ?side = "False"
concept ab_left_right = ab_low + assumes l: "ab_left \<S>" + assumes r: "ab_right \<S>"
concept ab_right_left = ab_low + assumes r: "ab_right \<S>" + assumes l: "ab_left \<S>"
lemma (in ab_left_right) "?side = True" by (rule refl)
lemma (in ab_right_left) "?side = False" by (rule refl)
concept ab_left_child = ab_left
concept ab_far = ab_left_child + assumes r: "ab_right \<S>"
lemma (in ab_far) "?side = True" by (rule refl)
ML \<open>
val _ = HA.check (run_in \<^theory>
  \<^verbatim>\<open>concept ab_bad = ab_low + assumes s: "ab_high \<S>" + assumes a: "?high"\<close>)
  "Unbound schematic variable: ?high";
\<close>

text \<open>Such a parent under a view, with a type parameter.\<close>

concept 'a ab_mon = ab_mul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a ab_square = "'a ab_mon" + abbrevs ?sq = "\<lambda>x. ab_mul x x" and ?nil = "[] :: 'a list"
concept 'a ab_ring = "'a ab_mon" + ab_add :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'b ab_list_ring = "'b list ab_ring" + assumes s: "ab_square \<S>"
context ab_list_ring begin
lemma "?sq x = ab_mon.ab_mul (ab_ring.ab_mon \<S>) x x" by (rule refl)
lemma "?nil = ([] :: 'b list list)" by (rule refl)
end

concept ab_data = ab_n :: nat + abbrevs ?n = "ab_n" and ?v = "\<S>"
concept_instance ab_zero: ab_data where ab_n = "0" (transparent) by -
lemma (in ab_zero) inst: "?n = ab_data.ab_n ab_zero" by (rule refl)

concept ab_host = ab_k :: nat + abbrevs ?host = "ab_k" and ?n = "True"
concept_instance (in ab_host) nested: ab_data where ab_n = "ab_k" (transparent) by -
context ab_host.nested begin
lemma instance_first: "?n = ab_data.ab_n (ab_host.nested \<S>)" by (rule refl)
lemma host_binding: "?host = ab_host.ab_k \<S>" by (rule refl)
ML \<open>
(*the instance's ?n shadows the host's ?n = True; the host's ?host stays; outside, none*)
val bs = Concept_Package.block_abbrevs \<^context>;
val _ = \<^assert> (length (filter (equal ("n", 0) o #1) bs) = 1);
val _ = \<^assert> (case AList.lookup (op =) bs ("n", 0) of
    SOME (Const (\<^const_name>\<open>True\<close>, _)) => false
  | SOME _ => true
  | NONE => false);
val _ = \<^assert> (AList.defined (op =) bs ("host", 0));
val _ = \<^assert> (null (Concept_Package.block_abbrevs (Proof_Context.init_global \<^theory>)));
\<close>
end

concept_instance (in ab_host) shifted: ab_data
  where ab_n = "ab_k + i" (transparent) for i :: nat by -
lemma (in ab_host.shifted) parameters: "?v = ab_host.shifted \<S> i" by (rule refl)

concept ab_member = ab_data + abbrevs ?copy = "?v"
concept_family ab_family
concept_instance ab_family: ab_data where ab_n = "1" (transparent) by -
concept_instance ab_family: ab_member by -
lemma (in ab_family.ab_member) member: "?copy = ab_family.ab_data" by (rule refl)

concept ab_unrelated = data: ab_data
context ab_unrelated begin
ML \<open>val _ = \<^assert> (not (Vartab.defined (Variable.binds_of \<^context>) ("n", 0)))\<close>
end

text \<open>Attributes see the binding at their assumption. A declaration split off by
  partial evaluation survives, but the bindings themselves do not become facts.\<close>

concept ab_attr = ab_i :: nat + ab_j :: nat
  + abbrevs ?att = ab_i
  + assumes a [recorded "?att", symmetric]: "ab_i = ab_j"
  + abbrevs ?att = ab_j
  + assumes b [recorded "?att"]: "ab_i = ab_j"
  + abbrevs ?att = "False"

ML \<open>
val _ = \<^assert> (case Recorded.get (Context.Theory \<^theory>) of
    Const (\<^const_name>\<open>ab_attr.ab_j\<close>, _) $ Var _ ::
      Const (\<^const_name>\<open>ab_attr.ab_i\<close>, _) $ Var _ :: _ => true
  | _ => false);
val _ = \<^assert> (length (Concept_Package.header_assumes \<^theory> \<^const_name>\<open>ab_attr\<close>) = 2);
local
  fun fails text = HA.error_of ("ab_bad = p :: nat + " ^ text);
in
  val _ = HA.check (fails "abbrevs ?x = j") "Extra variable on rhs: \"j\"";
  val _ = HA.check (fails "abbrevs ?x = p and ?y = ?x") "Unbound schematic variable: ?x";
  val _ = HA.check (fails "assumes a: \"x = p\" for x + abbrevs ?y = x")
    "Extra variable on rhs: \"x\"";
end
\<close>
lemma (in ab_attr) last: "?att = False" by (rule refl)

text \<open>The bindings of a concept with a type parameter, in an instance.\<close>

concept 'a ab_typed = ab_g :: "'a \<Rightarrow> 'a" + abbrevs ?pair = "(ab_g, [] :: 'a list)"
concept_instance ab_typed_nat: "nat ab_typed" where ab_g = Suc (transparent) by -
lemma (in ab_typed_nat) typed: "?pair = (ab_typed.ab_g ab_typed_nat, [] :: nat list)"
  by (rule refl)

text \<open>A type parameter that only a right-hand side has is fixed there.\<close>

concept 'a ab_empty = ab_test :: "'a \<Rightarrow> bool" + abbrevs ?none = "[] :: 'a list"
concept 'a ab_empty_child = "'a ab_empty" + abbrevs ?copy = ?none
lemma (in ab_empty_child) "?copy = ([] :: 'a list)" by (rule refl)
ML \<open>
val _ = \<^assert> (String.isPrefix "Type unification failed" (run_in \<^theory>
  \<^verbatim>\<open>lemma (in ab_empty_child) "?copy = ([] :: nat list)" by (rule refl)\<close>));
\<close>

text \<open>A mark in one right-hand side does not govern its sibling. A mark
  in a proposition does govern the notation inserted into that proposition.\<close>

concept 'a ab_parent = ab_mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a ab_sibling = "'a ab_parent" + other: "'a ab_parent"
  + abbrevs ?s = "ab_parent other \<lbrakk>structure\<rbrakk>" and ?m = ab_mult
  + assumes h [recorded "?m"]: "ab_parent G \<lbrakk>structure\<rbrakk> \<Longrightarrow> ?m x x = x"
      for G :: "'a ab_parent" and x :: 'a
lemma (in ab_sibling) own: "?m = ab_parent.ab_mult (ab_sibling.ab_parent \<S>)" by (rule refl)
ML \<open>
val _ = \<^assert> (case Recorded.get (Context.Theory \<^theory>) of
    Const (\<^const_name>\<open>ab_parent.ab_mult\<close>, _) $
      (Const (\<^const_name>\<open>ab_sibling.ab_parent\<close>, _) $ Var _) :: _ => true
  | _ => false);
val _ = \<^assert> (case HOLogic.dest_Trueprop (Thm.concl_of @{thm ab_sibling.h}) of
    Const (\<^const_name>\<open>HOL.eq\<close>, _) $
      (Const (\<^const_name>\<open>ab_parent.ab_mult\<close>, _) $ Var (("G", _), _) $ _ $ _) $ _ => true
  | _ => false);
\<close>

text \<open>An unused binding creates no sort hypothesis, even in a reopened block.\<close>

class ab_operation = fixes ab_apply :: "'a \<Rightarrow> 'a"
concept ab_plain = ab_f :: nat
concept ab_unused = ab_f :: nat + abbrevs ?unused = "ab_apply"
lemma (in ab_plain) plain: True by (rule TrueI)
lemma (in ab_unused) plain: True by (rule TrueI)
ML \<open>
val _ = \<^assert> (Thm.extra_shyps @{thm ab_unused.plain} = Thm.extra_shyps @{thm ab_plain.plain});
\<close>


section \<open>Term bindings of one assumes clause\<close>

text \<open>The where of a clause follows its for, whose variables it may use. It holds in the
  propositions of that clause, over the bindings of the header, and nowhere else.\<close>

concept 'a aw_root = aw_f :: "'a \<Rightarrow> 'a" + aw_S :: "'a set"
  + abbrevs ?S = aw_S and ?g = aw_f
  + assumes a: "x \<in> ?S \<Longrightarrow> ?y \<in> ?S" and b [simp]: "?y = ?g ?old" for x
      where ?y = "?g x" and ?old = x
  + assumes c: "?g x = x" where ?g = "\<lambda>x. ?g (?g x)"
  + assumes d: "?g x = x \<Longrightarrow> (?e :: nat list, ?e :: bool list) = ([], [])" where ?e = "[]"
  + assumes e: "\<exists>x. x = ?y" for x where ?y = "aw_f x"
  + abbrevs ?z = "?g"

context aw_root begin
lemma "x \<in> aw_S \<Longrightarrow> aw_f x \<in> aw_S" by (fact a[OF aw_root_axiom])
lemma "aw_f x = aw_f x" by (fact b[OF aw_root_axiom])
lemma "aw_f (aw_f x) = x" by (fact c[OF aw_root_axiom])
lemma "aw_f x = x \<Longrightarrow> ([] :: nat list, [] :: bool list) = ([], [])" by (fact d[OF aw_root_axiom])
lemma "\<exists>y. y = aw_f x" by (fact e[OF aw_root_axiom])
lemma "?z = aw_f" by (rule refl)
ML \<open>
val _ = \<^assert> (["y", "old", "e"] |> forall (fn x =>
  not (Vartab.defined (Variable.binds_of \<^context>) (x, 0))));
\<close>
end

text \<open>Inherited bindings, one shadowed by a term that uses it; an attribute sees the binding
  of the header; a variable of the for hides a field.\<close>

concept 'a aw_child = "'a aw_root" + aw_p :: nat
  + abbrevs ?r = aw_p
  + assumes k: "?y = aw_f" where ?y = ?z
  + assumes l: "?z x = x" where ?z = "\<lambda>x. ?z (?z x)"
  + assumes m [recorded "?r"]: "?r = n" for n where ?r = "Suc aw_p"
  + assumes n: "?x = aw_p" for aw_p :: 'a where ?x = aw_p
context aw_child begin
lemma "(\<lambda>x. aw_f x) = aw_f" by (fact k[OF aw_child_axiom])
lemma "aw_f (aw_f x) = x" by (fact l[OF aw_child_axiom])
lemma "Suc aw_p = n" by (fact m[OF aw_child_axiom])
lemma "x = x" for x :: 'a by (fact n[OF aw_child_axiom])
end
ML \<open>
val _ = \<^assert> (case Recorded.get (Context.Theory \<^theory>) of
    Const (\<^const_name>\<open>aw_child.aw_p\<close>, _) $ Var _ :: _ => true
  | _ => false);
\<close>

concept 'a aw_poly = "'a ab_root"
  + assumes a: "?xy = ([], [])" where ?xy = "(?xs :: nat list, ?xs :: bool list)"

text \<open>A right-hand side is read in the propositions only, as if written there: with the marks
  of each, and with a mark of its own. Each assumption is followed by the one in full.\<close>

concept 'a aw_marked = aw_q :: 'a
  + assumes a: "ab_parent G \<lbrakk>structure\<rbrakk> \<Longrightarrow> ?m x x = x"
      and b: "ab_parent H \<lbrakk>structure\<rbrakk> \<Longrightarrow> ?m y y = y"
      for G :: "'a ab_parent" and H :: "'a set ab_parent" and x y where ?m = ab_mult
  + assumes a_full: "ab_parent G \<lbrakk>structure\<rbrakk> \<Longrightarrow> ab_mult x x = x"
      and b_full: "ab_parent H \<lbrakk>structure\<rbrakk> \<Longrightarrow> ab_mult y y = y"
      for G :: "'a ab_parent" and H :: "'a set ab_parent" and x y
  + assumes c: "?g \<Longrightarrow> ?g \<Longrightarrow> ab_mult x x = x" for G :: "'a ab_parent" and x
      where ?g = "ab_parent G \<lbrakk>structure\<rbrakk>"
  + assumes c_full: "ab_parent G \<lbrakk>structure\<rbrakk> \<Longrightarrow> ab_parent G \<lbrakk>structure\<rbrakk> \<Longrightarrow> ab_mult x x = x"
      for G :: "'a ab_parent" and x

ML \<open>
val _ =
  (case HF.conjuncts \<^theory> \<^const_name>\<open>aw_marked\<close> of
    [a, b, a_full, b_full, c, c_full] =>
      \<^assert> (a aconv a_full andalso b aconv b_full andalso c aconv c_full andalso
        HF.names a = ["G", "x"] andalso HF.names b = ["H", "y"] andalso HF.names c = ["G", "x"])
  | _ => error "aw_marked");

local
  val thy = \<^theory>;
  fun fails text = HA.error_of ("aw_bad = p :: nat + " ^ text);
  fun told text =
    #2 (#1 (Concept_Package.declare' (K (K (K [])))
      (HA.header ("aw_told = p :: nat + assumes a: " ^ text)) thy))
    |> map (fn {undeclared, unused_for, ...}: Concept_Package.read_assumption =>
      (undeclared, unused_for));
in
  val _ = HA.check (fails "assumes a: \"?x = p\" where ?x = p + assumes b: \"?x = p\"")
    "Unbound schematic variable: ?x";
  val _ = HA.check (fails "assumes a: \"?y = p\" where ?x = p and ?y = ?x")
    "Unbound schematic variable: ?x";
  val _ = HA.check (fails "assumes a [of ?x]: \"y = p\" for y where ?x = p")
    "Unbound schematic variable: ?x";
  val _ = HA.check (fails "assumes a: \"?x = p\" where ?x = \"fst (p, _)\"")
    "Illegal dummy pattern(s) in term";
  val _ = \<^assert> (String.isPrefix "Type unification failed"
    (fails "assumes a: \"?x\" for y where ?x = \"y = p \<and> y\""));

  (*what is told of an assumption is that of the one in full: a variable that only a
    right-hand side has is closed with the proposition; one that only a binding without a use
    has does not occur.  A binding without a use is only parsed: its type error goes unreported*)
  val _ = \<^assert> (told "\"?x = p\" where ?x = \"j + p\"" = [([["j"]], [[]])]);
  val _ = \<^assert> (told "\"?x = y\" where ?x = \"j + y + p\"" = told "\"j + y + p = y\"");
  val _ = \<^assert> (told "\"\<And>j. ?x = j\" where ?x = \"j + p\"" = [([["j"]], [[]])]);
  val _ = \<^assert> (told "\"?x = p\" for y z and w where ?x = \"y + z\" and ?u = w" =
    [([[]], [["w"]])]);
  val _ = \<^assert> (told
    "\"?x = p\" for y z and w where ?x = \"y + z\" and ?u = w and ?v = \"True + (1::nat)\"" =
    [([[]], [["w"]])]);
end;
\<close>


section \<open>Several parse trees\<close>

text \<open>Two constants with one notation give two parse trees where the option \<open>overloaded_syntax\<close>
  is off: to the end of this theory.\<close>

declare [[overloaded_syntax = false]]

text \<open>Disambiguation checks each parse tree with the right-hand sides written in, of local and
  inherited bindings and of a where: a type constraint selects one tree, and so does the type
  of a right-hand side.\<close>

consts ab_nat :: "nat \<Rightarrow> nat" ("ABTEST _" [1000] 999)
consts ab_bool :: "nat \<Rightarrow> bool" ("ABTEST _" [1000] 999)
concept ab_parse = ab_arg :: nat
  + abbrevs ?arg = ab_arg
  + assumes local_test: "(ABTEST ?arg :: nat) = ab_arg"
concept ab_parse_child = ab_parse
  + assumes inherited_test: "(ABTEST ?arg :: nat) = ab_arg"
ML \<open>
val _ = \<^assert> (forall (HF.has_const \<^const_name>\<open>ab_nat\<close> o Thm.prop_of)
  [@{thm ab_parse.local_test}, @{thm ab_parse_child.inherited_test}]);
val _ = HA.check (run_in \<^theory>
  \<^verbatim>\<open>concept ab_bad = n :: nat + abbrevs ?x = n + assumes a: "(ABTEST ?missing :: nat) = n"\<close>)
  "Unbound schematic variable: ?missing";
\<close>

consts ab_on_nat :: "nat \<Rightarrow> bool" ("ABARG _" [1000] 999)
consts ab_on_bool :: "bool \<Rightarrow> bool" ("ABARG _" [1000] 999)
concept ab_decide = ab_dn :: nat
  + abbrevs ?dn = ab_dn
  + assumes local_arg: "ABARG ?dn"
  + assumes where_arg: "ABARG ?db" where ?db = "ab_dn = 0"
concept ab_decide_child = ab_decide
  + assumes inherited_arg: "ABARG ?dn"
ML \<open>
val _ = \<^assert> (forall (HF.has_const \<^const_name>\<open>ab_on_nat\<close> o Thm.prop_of)
  [@{thm ab_decide.local_arg}, @{thm ab_decide_child.inherited_arg}]);
val _ = \<^assert> (HF.has_const \<^const_name>\<open>ab_on_bool\<close> (Thm.prop_of @{thm ab_decide.where_arg}));
\<close>

text \<open>Beside an ambiguous parse too, each use of a polymorphic binding has its own type.\<close>

concept ab_poly = ab_m :: nat + abbrevs ?e = "[]"
  + assumes a: "(ABTEST ab_m :: nat) = ab_m \<and> (?e :: nat list, ?e :: bool list) = ([], [])"
  + assumes b: "(ABTEST ab_m :: nat) = ab_m \<and> (?d :: nat list, ?d :: bool list) = ([], [])"
      where ?d = "[]"
concept ab_poly_child = ab_poly
  + assumes c: "(ABTEST ab_m :: nat) = ab_m \<and> (?e :: nat list, ?e :: bool list) = ([], [])"

text \<open>The where of a clause\<close>

concept aw_parse = aw_n :: nat + assumes a: "(ABTEST ?arg :: nat) = aw_n" where ?arg = aw_n
ML \<open>val _ = \<^assert> (HF.has_const \<^const_name>\<open>ab_nat\<close> (Thm.prop_of @{thm aw_parse.a}))\<close>

end
