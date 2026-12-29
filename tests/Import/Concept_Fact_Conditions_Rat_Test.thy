(*test of what the pass that makes a copy loses where a fact of a concept predicate is declared
  concept_import_simp, and of the remedy, at a real import site (the owner's example of
  NAMED_PREMISE_PLAN.md of concept E, section 6 item 4, signed 2026-12-29).  In the pass the
  condition field rat_ring of field_Units goes to the search as written; it is not rewritten to
  True by field_rat.  So the copy of "1 is a unit" at rat_ring keeps Units rat_ring, and the goal
  1 \<in> Units rat_ring, which the user's simp writes 1 \<in> nonzero rat_ring, stays open.  Declaring
  the fact concept_intro as well gives the copy and the goal back.  Three instances of the
  rationals as a ring, each with "the rationals are a field" declared otherwise, all before the
  rule.  The axioms are abridged and the proofs omitted (sorry); every statement is true of rings
  and fields*)
theory Concept_Fact_Conditions_Rat_Test
  imports Concept.Concept Complex_Main
begin

ML \<open>
structure CFR =
struct

val out_path =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "concept_fact_conditions_rat_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);

fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

(*printed with the uncheck phase of Isabelle alone, which contracts abbreviations*)
fun shown_term ctxt t =
  Syntax.unparse_term (Config.put show_types false ctxt)
    (singleton (Proof_Context.standard_term_uncheck ctxt) t)
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of;

(*the copies held at the site of the constant site, written out*)
fun copies_at ctxt site =
  let
    val thy = Proof_Context.theory_of ctxt;
    val full = Sign.intern_const thy site;
  in
    Concept_Import.site_names thy
    |> filter (fn s => hd (space_explode " " s) = full)
    |> maps (Concept_Import.copies_at thy) |> map #copy
  end;

fun copies ctxt site =
  let
    val cs = map (shown_term ctxt o Thm.prop_of) (copies_at ctxt site);
    val _ = out ("  copies at " ^ site ^ ": " ^ commas cs);
  in cs end;

(*the subgoals that simp leaves of the goal, written, the copies held at these sites taken out
  first; NONE where simp changes nothing*)
fun left ctxt without s =
  let
    val ctxt' = Simplifier.del_simps (maps (copies_at ctxt) without) ctxt;
    val g = Thm.cterm_of ctxt (Syntax.read_prop ctxt s);
  in
    Seq.pull (CHANGED_PROP (asm_full_simp_tac ctxt' 1) (Goal.init g))
    |> Option.map (map (shown_term ctxt) o Thm.prems_of o #1)
  end;

(*whether simp proves the goal; the subgoals left are written*)
fun by_simp ctxt without s =
  (case left ctxt without s of
    SOME [] => true
  | SOME gs => (out ("  left: " ^ space_implode "; " gs); false)
  | NONE => (out "  no change"; false));

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then ()
   else error ("concept_fact_conditions_rat_test: " ^ commas (rev (! failures))));

end
\<close>

concept 'a ring = carrier :: "'a set" + add :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + zero :: 'a + one :: 'a
  + assumes zero_closed: "zero \<in> carrier"
    and one_closed: "one \<in> carrier"
    and mult_closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"

concept 'a field = "'a ring"
  + assumes one_not_zero: "one \<noteq> zero"
    and inverse_exists: "x \<in> carrier \<Longrightarrow> x \<noteq> zero \<Longrightarrow> \<exists>y\<in>carrier. mult x y = one"

definition Units :: "'a ring \<Rightarrow> 'a set"
  where "Units R = {x \<in> ring.carrier R. \<exists>y\<in>ring.carrier R. ring.mult R x y = ring.one R \<and> ring.mult R y x = ring.one R}"

definition nonzero :: "'a ring \<Rightarrow> 'a set"
  where "nonzero R = ring.carrier R - {ring.zero R}"

text \<open>The units of a field are its nonzero elements (HOL-Algebra: field.field_Units)\<close>

lemma field_Units [simp, concept_import_simp]: "field K \<Longrightarrow> Units K = nonzero K"
  sorry

text \<open>The rationals as a ring, three times; the user's simp unfolds their operations
  (transparent), so each is an import site.  "The rationals are a field": at rat_ring declared
  simp and concept_import_simp; at rat_ring_remedy concept_intro as well; at rat_ring_intro simp
  and concept_intro\<close>

concept_instance rat_ring: ring
  where carrier = "UNIV :: rat set" (transparent)  add = "(+)" (transparent)  mult = "(*)" (transparent)
    zero = "0" (transparent)  one = "1" (transparent)
  sorry

lemma field_rat [simp, concept_import_simp]: "field rat_ring"
  sorry

concept_instance rat_ring_remedy: ring
  where carrier = "UNIV :: rat set" (transparent)  add = "(+)" (transparent)  mult = "(*)" (transparent)
    zero = "0" (transparent)  one = "1" (transparent)
  sorry

lemma field_rat_remedy [simp, concept_import_simp, concept_intro]: "field rat_ring_remedy"
  sorry

concept_instance rat_ring_intro: ring
  where carrier = "UNIV :: rat set" (transparent)  add = "(+)" (transparent)  mult = "(*)" (transparent)
    zero = "0" (transparent)  one = "1" (transparent)
  sorry

lemma field_rat_intro [simp, concept_intro]: "field rat_ring_intro"
  sorry

text \<open>In every ring 1 is a unit; the import makes the copies of this rule at the three instances\<close>

lemma (in ring) one_Unit [simp]: "one \<in> Units \<S>"
  sorry

ML \<open>
  val ctxt = \<^context>;
  val _ = CFR.check "the user's rules alone write 1 \<in> Units rat_ring as 1 \<in> nonzero rat_ring"
    (CFR.left (Simplifier.add_simps @{thms field_Units field_rat}
        (Raw_Simplifier.clear_simpset ctxt)) [] "(1::rat) \<in> Units rat_ring"
      = SOME ["1 \<in> nonzero rat_ring"]);
  val _ = CFR.check "rat_ring: the copy keeps Units rat_ring (the cost, signed)"
    (CFR.copies ctxt "rat_ring" = ["1 \<in> Units rat_ring"]);
  val _ = CFR.check "rat_ring: 1 \<in> Units rat_ring is not proved by simp"
    (CFR.left ctxt [] "(1::rat) \<in> Units rat_ring" = SOME ["1 \<in> nonzero rat_ring"]);
  val _ = CFR.check "rat_ring_remedy: the copy is written on nonzero rat_ring_remedy"
    (CFR.copies ctxt "rat_ring_remedy" = ["1 \<in> nonzero rat_ring_remedy"]);
  val _ = CFR.check "rat_ring_remedy: 1 \<in> Units rat_ring_remedy by simp"
    (CFR.by_simp ctxt [] "(1::rat) \<in> Units rat_ring_remedy");
  val _ = CFR.check "rat_ring_remedy: not by simp without its copies"
    (not (CFR.by_simp ctxt ["rat_ring_remedy"] "(1::rat) \<in> Units rat_ring_remedy"));
  val _ = CFR.check "rat_ring_intro: the copy is written on nonzero rat_ring_intro"
    (CFR.copies ctxt "rat_ring_intro" = ["1 \<in> nonzero rat_ring_intro"]);
  val _ = CFR.check "rat_ring_intro: 1 \<in> Units rat_ring_intro by simp"
    (CFR.by_simp ctxt [] "(1::rat) \<in> Units rat_ring_intro");
\<close>

ML \<open>CFR.finish ()\<close>

end
