(*The field post_processing of Concept.template_rules (CONCEPT_TEMPLATE_RULES_RECORD_PLAN.md 2.2,
  4): the morphism for a template instance.  Its fact part maps the instance to the instance with
  the ground concept premises removed that the search proves, written with the selector Simpset
  where it may change it, the premises pruned that became True, the tags kept in step; every other
  theorem to itself.  Its term part writes a term under the premises that the removal leaves.  An
  instance is made by RSN at the trigger premise, as the package makes it, or by the package
  itself (apply_templates).  The writing makes concept E's request (NAMED_PREMISE_PLAN.md), as
  the pass that makes a copy does: the rows of TR1 hold the theorems of the writing that asks.
  And at a merge the package makes its instances after what concept does at the beginning of the
  theory, since Concept registers the package's completion behind its own functions of
  Theory.at_begin (CONCEPT_TEMPLATE_RULES_AT_BEGIN_PLAN.md 3); the theories of these cases are
  made here (theory_of_text, as in Fitting_Test).  Each check is an assertion; what is checked
  goes to post_processing_test.out next to this theory*)
theory Post_Processing_Test
  imports Concept.Concept
begin

ML \<open>
structure PP =
struct

val out =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "post_processing_test.out");
val _ = File.write out "";
fun note s = File.append out (s ^ "\n");
fun check name b = (note ((if b then "PASS " else "FAIL ") ^ name); \<^assert> b);

fun str ctxt t =
  Syntax.string_of_term (Config.put show_types false ctxt) t
  |> YXML.parse_body |> XML.content_of |> split_lines |> map Symbol.trim_blanks
  |> space_implode " ";
fun show ctxt th = str ctxt (Thm.prop_of th);

(*the type variables that the context does not fix made schematic*)
fun read ctxt =
  singleton (Variable.polymorphic ctxt) o
    Syntax.read_term (Proof_Context.set_mode Proof_Context.mode_schematic ctxt);
fun read_prop ctxt =
  singleton (Variable.polymorphic ctxt) o
    Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt);
fun stated ctxt s = Skip_Proof.make_thm (Proof_Context.theory_of ctxt) (read_prop ctxt s);

(*equal up to the names of the schematic variables*)
fun same_prop thy (t, u) = Pattern.matches thy (t, u) andalso Pattern.matches thy (u, t);

(*the instance of a rule at a fact: RSN at the first premise with the constant c*)
fun instance c rule arg =
  let val k = find_index (Term.exists_Const (fn (c', _) => c' = c)) (Thm.prems_of rule)
  in Drule.zero_var_indexes (arg RSN (k + 1, rule)) end;

(*the same, the new premises closed by assumption*)
fun filled ctxt c rule arg =
  let
    val k = find_index (Term.exists_Const (fn (c', _) => c' = c)) (Thm.prems_of rule) + 1;
    fun step 0 st = st
      | step j st = step (j - 1) (Seq.hd (assume_tac ctxt k st));
  in Drule.zero_var_indexes (step (Thm.nprems_of arg) (arg RSN (k, rule))) end;

fun post ctxt inst = Morphism.thm (Concept_Fact.post_processing ctxt inst) inst;
fun post_term ctxt inst = Morphism.term (Concept_Fact.post_processing ctxt inst);

(*th states the proposition s, up to the names of schematic variables*)
fun states ctxt name th s =
  (note ("  " ^ name ^ ": " ^ show ctxt th);
   check (name ^ ": " ^ s)
    (same_prop (Proof_Context.theory_of ctxt) (Thm.prop_of th, read_prop ctxt s)));

fun is_term ctxt name t s =
  (note ("  " ^ name ^ ": " ^ str ctxt t); check (name ^ ": " ^ s) (t aconv read ctxt s));

(*the writing ungated: make_copy's pieces*)
fun ungated ctxt th =
  #1 (Concept_Type.prune_true_premises ctxt (Concept_Type.selector_simplify_fixed ctxt th));

(*the instances that the walks of the package make, by their names*)
val made = Unsynchronized.ref ([]: (string * thm) list);
fun take () = rev (! made) before made := [];
fun made_as name insts =
  map #2 (filter (fn (a, _) => a = name orelse String.isSuffix ("." ^ name) a) insts);
fun show_made ctxt = List.app (fn (a, th) => note ("  made " ^ a ^ ": " ^ show ctxt th));

(*a theory of these commands on the parents*)
fun theory_of_text name parents text =
  let
    val thy = Theory.begin_theory (name, Position.none) parents;
    fun run [] st = st
      | run (tr :: trs) st =
          (case Toplevel.command_errors tr st of
            ([], SOME st') => run trs st'
          | (errs, _) => error (cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs)));
  in
    Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text
    |> (fn trs => run trs (Toplevel.make_state (SOME (Context.Theory thy))))
    |> Toplevel.theory_of |> Theory.end_theory
  end;

end
\<close>

setup \<open>
  Context.theory_map
    (Template_Rules.observe_instances (fn insts => PP.made := rev insts @ ! PP.made))
\<close>


section \<open>One concept and a predicate of homomorphisms (run p1 of post_processing)\<close>

concept 'a mon = car :: "'a set" + op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + e :: 'a
  + assumes e_in: "e \<in> car" and closed: "x \<in> car \<Longrightarrow> y \<in> car \<Longrightarrow> op x y \<in> car"

definition hom :: "'a mon \<Rightarrow> 'b mon \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool"
  where "hom A B f \<longleftrightarrow> (\<forall>x \<in> mon.car A. f x \<in> mon.car B)"

lemma (in mon) homD: "hom \<S> K f \<Longrightarrow> x \<in> car \<Longrightarrow> f x \<in> mon.car K"
  sorry

lemma (in mon) homK: "hom \<S> K f \<Longrightarrow> mon K \<Longrightarrow> x \<in> car \<Longrightarrow> f x \<in> mon.car K"
  sorry

axiomatization W2 :: "nat set \<Rightarrow> (nat \<Rightarrow> nat mon) \<Rightarrow> nat mon \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> bool"
  and K0 :: "nat mon" and H0 :: "nat mon" and G0 :: "nat mon"
  and Gu :: "nat \<Rightarrow> nat mon" and Gi :: "nat \<Rightarrow> nat mon" and I :: "nat set"
  and f0 :: "nat \<Rightarrow> nat" and f1 :: "nat \<Rightarrow> nat" and fu :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  and ff :: "nat \<Rightarrow> nat \<Rightarrow> nat"
where w2: "(\<And>i. i \<in> J \<Longrightarrow> hom (Gs i) K (fs i)) \<Longrightarrow> (\<And>i. i \<in> J \<Longrightarrow> mon (Gs i)) \<Longrightarrow> mon K \<Longrightarrow>
    W2 J Gs K fs"
  and homfam: "i \<in> I \<Longrightarrow> hom (Gi i) K0 (ff i)"
  and hom0: "hom G0 K0 f0" and hom1: "hom H0 K0 f1" and homU: "hom (Gu i) K0 (fu i)"
  and plain: "mon G0" and plainK: "mon K0" and famU: "mon (Gu i)" and fam: "i \<in> I \<Longrightarrow> mon (Gi i)"
  and homE: "hom S K f \<Longrightarrow> x \<in> mon.car S \<Longrightarrow> f x \<in> mon.car K"

declare plain [concept_intro] and plainK [concept_intro] and famU [concept_intro]
  and fam [concept_intro]

axiomatization Gp :: "'a mon" and idp :: "'a \<Rightarrow> 'a"
  where monP: "mon (Gp :: 'a mon)" and homP: "hom (Gp :: 'a mon) (Gp :: 'a mon) idp"

declare monP [concept_intro]

axiomatization link :: "nat \<Rightarrow> nat \<Rightarrow> bool" and good :: "nat \<Rightarrow> bool" and c0 :: nat and c1 :: nat
  and pp :: "nat \<Rightarrow> bool"
  where linkD: "link a b \<Longrightarrow> good a \<Longrightarrow> good b" and link0: "link c0 c1"

ML \<open>
  val ctxt = \<^context>;
  val inst = PP.instance \<^const_name>\<open>hom\<close>;
  val a = inst @{thm mon.homD} @{thm hom0};
  val _ = PP.states ctxt "1 (p1 A) the instance received" a
    "mon G0 \<Longrightarrow> ?x \<in> mon.car G0 \<Longrightarrow> f0 ?x \<in> mon.car K0";
  val _ = PP.states ctxt "1 (p1 A) a ground concept premise proved is removed" (PP.post ctxt a)
    "?x \<in> mon.car G0 \<Longrightarrow> f0 ?x \<in> mon.car K0";
  val b = inst @{thm mon.homD} @{thm hom1};
  val _ = PP.states ctxt "1 (p1 B) one not known is left" (PP.post ctxt b)
    "mon H0 \<Longrightarrow> ?x \<in> mon.car H0 \<Longrightarrow> f1 ?x \<in> mon.car K0";
  val _ = PP.states ctxt "2 (p1 A2) two ground concept premises are removed"
    (PP.post ctxt (inst @{thm mon.homK} @{thm hom0})) "?x \<in> mon.car G0 \<Longrightarrow> f0 ?x \<in> mon.car K0";
  val e = PP.filled ctxt \<^const_name>\<open>hom\<close> @{thm w2} @{thm homfam};
  val _ = PP.states ctxt "3 (p1 E) the instance received" e
    "(\<And>i. i \<in> I \<Longrightarrow> mon (Gi i)) \<Longrightarrow> mon K0 \<Longrightarrow> W2 I Gi K0 ff";
  val _ = PP.states ctxt "3 (p1 E) a premise in HHF is removed by the family" (PP.post ctxt e)
    "W2 I Gi K0 ff";
  val _ = PP.states ctxt "4 (p1 C) a concept premise with a schematic variable stays"
    (PP.post ctxt (inst @{thm mon.homD} @{thm homU}))
    "mon (Gu ?i) \<Longrightarrow> ?x \<in> mon.car (Gu ?i) \<Longrightarrow> fu ?i ?x \<in> mon.car K0";
  val p = inst @{thm mon.homD} @{thm homP};
  val _ = PP.check "4 (p4 P) the instance has a schematic type variable"
    (not (null (Term.add_tvars (Thm.prop_of p) [])));
  val _ = PP.states ctxt "4 (p4 P) mon Gp at a schematic type is removed" (PP.post ctxt p)
    "?x \<in> mon.car Gp \<Longrightarrow> idp ?x \<in> mon.car Gp";

  (*9: nothing to do; the instance has tags and a name hint*)
  val n0 = inst @{thm mon.homD} @{thm hom1};
  val n =
    n0 |> Thm.put_name_hint ("Post_Processing_Test.n", 0) |> Rule_Cases.name ["one", "two"];
  val n' = PP.post ctxt n;
  val _ = PP.check "9 nothing to do: the very same theorem, with its tags and name hint"
    (Thm.eq_thm_strict (n, n') andalso Thm.get_tags n = Thm.get_tags n' andalso
      Thm.get_name_hint n' = Thm.get_name_hint n);
  val phi = Concept_Fact.post_processing ctxt a;
  val list_facts = [@{thm hom0}, @{thm mon.homD}, @{thm conjI}];
  val _ = PP.check "9 a list fact is always the same theorem"
    (eq_list Thm.eq_thm_strict (Morphism.fact phi list_facts, list_facts));

  (*10: the gate*)
  val l = @{thm link0} RSN (1, @{thm linkD});
  val _ = PP.check "10 an instance that the gate skips: no projection, no bounded quantifier, none of the fixed rules' patterns"
    (not (Concept_Type.may_rewrite ctxt (Thm.prop_of l)) andalso
      not (Concept_Type.selector_has_extended_rule ctxt));
  val _ = PP.check "10 it comes back as it is, the theorem of the ungated pass"
    (Thm.eq_thm_strict (PP.post ctxt l, l) andalso Thm.eq_thm_prop (PP.ungated ctxt l, l));
  val pr = inst @{thm homE} @{thm hom0};
  val _ = PP.check "10 an instance with a projection at a plain structure: the gate open"
    (Concept_Type.may_rewrite ctxt (Thm.prop_of pr));
  val _ = PP.check "10 it comes back the same theorem" (Thm.eq_thm_strict (PP.post ctxt pr, pr));
  val tr = PP.stated ctxt "True \<Longrightarrow> pp ?a";
  val _ = PP.check "10 True \<Longrightarrow> pp ?a: step 2 skipped"
    (not (Concept_Type.may_rewrite ctxt (Thm.prop_of tr)));
  val _ = PP.states ctxt "10 True \<Longrightarrow> pp ?a: step 3 prunes the premise" (PP.post ctxt tr) "pp ?a";
\<close>


section \<open>Rings, fields and the units of a field (items TR1, TR2, TR3)\<close>

concept 'a ring = carrier :: "'a set" + add :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  + zero :: 'a + one :: 'a
  + assumes zero_closed: "zero \<in> carrier"
    and one_closed: "one \<in> carrier"
    and mult_closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"

concept 'a field = "'a ring"
  + assumes one_not_zero: "one \<noteq> zero"

definition Units :: "'a ring \<Rightarrow> 'a set"
  where "Units R = {x \<in> ring.carrier R. \<exists>y\<in>ring.carrier R. ring.mult R x y = ring.one R}"

definition nonzero :: "'a ring \<Rightarrow> 'a set"
  where "nonzero R = ring.carrier R - {ring.zero R}"

definition rhom :: "'a ring \<Rightarrow> 'b ring \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool"
  where "rhom R S h \<longleftrightarrow> (\<forall>x\<in>ring.carrier R. h x \<in> ring.carrier S)"

definition Qp :: "('a \<Rightarrow> 'b) \<Rightarrow> 'b \<Rightarrow> bool"
  where "Qp h y \<longleftrightarrow> True"

lemma field_Units [simp, concept_import_simp]: "field K \<Longrightarrow> Units K = nonzero K"
  sorry

axiomatization opp :: "'a ring \<Rightarrow> 'a ring"
  where opp_Units: "ring K \<Longrightarrow> Units (opp K) = Units K"

declare opp_Units [simp, concept_import_simp]

lemma (in ring) hom_Units: "rhom \<S> K h \<Longrightarrow> ring K \<Longrightarrow> x \<in> Units \<S> \<Longrightarrow> h x \<in> Units K"
  sorry

lemma (in ring) hom_closed: "rhom \<S> K h \<Longrightarrow> ring K \<Longrightarrow> x \<in> carrier \<Longrightarrow> h x \<in> ring.carrier K"
  sorry

lemma (in field) hom_into_Units: "rhom K \<S> h \<Longrightarrow> ring K \<Longrightarrow> x \<in> Units K \<Longrightarrow> h x \<in> Units \<S>"
  sorry

lemma (in field) hom_into_opp_Units:
  "rhom K (opp \<S>) h \<Longrightarrow> ring K \<Longrightarrow> x \<in> Units K \<Longrightarrow> h x \<in> Units (opp \<S>)"
  sorry

lemma (in ring) one_mem: "one \<in> carrier"
  sorry

lemma (in field) one_Units: "one \<in> Units \<S>"
  sorry

text \<open>A construction: a ring on a subset, its selectors transparent\<close>

concept_instance sub: ring
  where carrier = "H" (transparent)  add = "ring.add G" (transparent)
    mult = "ring.mult G" (transparent)  zero = "ring.zero G" (transparent)
    one = "ring.one G" (transparent)
  if G: "'a ring"
  for H :: "'a set"
  sorry

lemma img_closed: "rhom S K h \<Longrightarrow> x \<in> ring.carrier S \<Longrightarrow> h x \<in> ring.carrier K"
  sorry

lemma (in ring) hc: "rhom \<S> K h \<Longrightarrow> x \<in> carrier \<Longrightarrow> h x \<in> ring.carrier K"
  sorry

definition PQ :: "'a ring \<Rightarrow> 'a \<Rightarrow> bool" where "PQ R x \<longleftrightarrow> True"

lemma sub_img: "rhom S (sub G H) h \<Longrightarrow> y \<in> ring.carrier (sub G H) \<Longrightarrow> Qp h y"
  by (simp add: Qp_def)

lemma sub_mem: "ring G \<Longrightarrow> ring.zero G \<in> H \<Longrightarrow> ring.zero G \<in> ring.carrier (sub G H)"
  sorry

text \<open>The template rules of choice A: TR2's rows, a fact named in the list (C, J), a list that
  simplifies by simp_thms (I), a fact used on the rule before template (K, K2, L); and the rows of
  B3's list_facts_fable.md: a block rule whose list names a block fact (B1), the fact meeting the
  other structure (lC), a bracket at the fact (lD), an inner template (lI), the fact used before
  template in the block (lB3)\<close>

lemma img_C [template [OF ring.one_mem]]:
  "rhom S K h \<Longrightarrow> x \<in> ring.carrier S \<Longrightarrow> h x \<in> ring.carrier K"
  sorry
lemma img_I [template [THEN conjI[OF TrueI], simplified simp_thms]]:
  "rhom S K h \<Longrightarrow> x \<in> ring.carrier S \<Longrightarrow> h x \<in> ring.carrier K"
  sorry
lemmas img_K [template on "rhom _ _ _"] = img_closed[OF _ ring.one_mem]
lemmas sub_L [template on "rhom _ _ _"] = sub_img[OF _ sub_mem]

lemma (in ring) lB1 [template on "rhom \<S> K h" [OF one_mem]]:
  "rhom \<S> K h \<Longrightarrow> x \<in> carrier \<Longrightarrow> h x \<in> ring.carrier K"
  sorry
lemma (in ring) lC [template on "rhom \<S> K h" [OF one_mem]]:
  "rhom \<S> K h \<Longrightarrow> y \<in> ring.carrier K \<Longrightarrow> Qp h y"
  sorry
lemma (in ring) lD [template on "rhom \<S> K h" [OF one_mem[of _]]]:
  "rhom \<S> K h \<Longrightarrow> x \<in> carrier \<Longrightarrow> h x \<in> ring.carrier K"
  sorry
lemma lI [template on "rhom _ _ _" [template on "_ \<in> ring.carrier _" [OF ring.one_mem]]]:
  "rhom S K h \<Longrightarrow> x \<in> ring.carrier S \<Longrightarrow> y \<in> ring.carrier S \<Longrightarrow> PQ K (h x)"
  sorry
context ring begin
lemmas lB3 [template on "rhom \<S> K h"] = hc[of_concept _, OF _ one_mem[of_concept _]]
end

ML \<open>
  val ctxt = \<^context>;
  val phi = Concept_Fact.post_processing ctxt @{thm ring.one_mem};
  val simps = @{thms simp_thms};
  val written = filter_out (fn th => Thm.eq_thm_prop (PP.ungated ctxt th, th)) simps;
  val _ = PP.note ("  simp_thms that the writing changes: " ^ string_of_int (length written) ^
    " of " ^ string_of_int (length simps));
  val _ = PP.check "7 a fact of the list comes back unchanged: simp_thms, some of which the writing changes"
    (not (null written) andalso eq_list Thm.eq_thm_strict (Morphism.fact phi simps, simps));
  val _ = PP.check "7 field.one_Units, which the writing changes, comes back unchanged"
    (not (Thm.eq_thm_prop (PP.ungated ctxt @{thm field.one_Units}, @{thm field.one_Units})) andalso
      Thm.eq_thm_strict (Morphism.thm phi @{thm field.one_Units}, @{thm field.one_Units}));
\<close>

notepad
begin
  fix R :: "'a ring" and F :: "'b ring" and h :: "'a \<Rightarrow> 'b" and H1 :: "'a set"
    and k2 :: "'a \<Rightarrow> 'b" and H0 :: "'b set" and k :: "'a \<Rightarrow> 'b" and a :: 'a
  assume R [extract_concepts]: "ring R" and F [extract_concepts]: "field F"
  ML_val \<open>ignore (PP.take ())\<close>
  assume h [apply_templates]: "rhom R F h"
  ML_val \<open>
    val ctxt = \<^context>;
    val insts = PP.take ();
    val _ = PP.show_made ctxt insts;
    fun one name s = PP.states ctxt name (the_single (PP.made_as name insts)) s;
    val _ = one "img_C" "ring R \<Longrightarrow> h (ring.one R) \<in> ring.carrier F";
    val _ = PP.note "  7 (TR2 C) a block fact named in the list: as stored";
    val _ = one "img_I" "?x \<in> ring.carrier R \<Longrightarrow> h ?x \<in> ring.carrier F";
    val _ = PP.note "  7 (TR2 I) the list [THEN conjI[OF TrueI], simplified simp_thms] does what it says";
    val _ = one "img_K" "h (ring.one R) \<in> ring.carrier F";
    val _ = PP.note "  7 (TR2 K) the fact used on the rule before template";
    val _ = one "lB1" "ring R \<Longrightarrow> h (ring.one R) \<in> ring.carrier F";
    val _ = PP.note "  7 (list_facts B1) a block fact in the list of a block rule, the structure known";
    val _ = one "lC" "ring F \<Longrightarrow> Qp h (ring.one F)";
    val _ = PP.note "  7 (list_facts C) the fact meets the other structure";
    val _ = one "lD" "ring R \<Longrightarrow> h (ring.one R) \<in> ring.carrier F";
    val _ = PP.note "  7 (list_facts D) a bracket at the fact is applied after the morphisms";
    val _ = one "lB3" "h (ring.one R) \<in> ring.carrier F";
    val _ = PP.note "  7 (list_facts) the fact used before template, in the block";
  \<close>
  assume ha [apply_templates]: "a \<in> ring.carrier R"
  ML_val \<open>
    val ctxt = \<^context>;
    val insts = PP.take ();
    val _ = PP.show_made ctxt insts;
    val _ = PP.check "7 (list_facts I) the inner template's list names a fact: as stored"
      (exists (fn (_, th) => PP.same_prop \<^theory> (Thm.prop_of th,
        PP.read_prop ctxt "ring R \<Longrightarrow> PQ F (h a)")) insts);
  \<close>
  assume k2 [apply_templates]: "rhom (sub R H1) F k2"
  ML_val \<open>
    val ctxt = \<^context>;
    val insts = PP.take ();
    val _ = PP.show_made ctxt insts;
    val _ = PP.check "7 (TR2 J) the list fails where the writing changed the part the fact meets: no instance"
      (null (PP.made_as "img_C" insts));
    val _ = PP.states ctxt "7 (TR2 K2) the fact used on the rule before template"
      (the_single (PP.made_as "img_K" insts)) "k2 (ring.one R) \<in> ring.carrier F";
  \<close>
  assume k [apply_templates]: "rhom R (sub F H0) k"
  ML_val \<open>
    val ctxt = \<^context>;
    val insts = PP.take ();
    val _ = PP.show_made ctxt insts;
    val _ = PP.states ctxt "7 (TR2 L) the lemma about the construction used before template"
      (the_single (PP.made_as "sub_L" insts)) "ring.zero F \<in> H0 \<Longrightarrow> Qp k (ring.zero F)";
  \<close>
end

notepad
begin
  fix R :: "'a ring" and F :: "'b ring" and h :: "'a \<Rightarrow> 'b"
  ML_val \<open>ignore (PP.take ())\<close>
  assume h [apply_templates]: "rhom R F h"
  ML_val \<open>
    val ctxt = \<^context>;
    val insts = PP.take ();
    val _ = PP.show_made ctxt insts;
    val _ = PP.check "7 (list_facts B1) the structure not known: the list fails, no instance"
      (null (PP.made_as "lB1" insts));
    val _ = PP.check "7 (list_facts C) the structure not known: no instance"
      (null (PP.made_as "lC" insts));
    val _ = PP.states ctxt "7 (list_facts) the fact used before template, the structure not known"
      (the_single (PP.made_as "lB3" insts)) "ring R \<Longrightarrow> h (ring.one R) \<in> ring.carrier F";
  \<close>
end

text \<open>TR1's rows (test 12), choice B's rows D1, D2, F (test 8)\<close>

lemma
  fixes R :: "'a ring" and F :: "'b ring" and h :: "'a \<Rightarrow> 'b"
  assumes R [extract_concepts]: "ring R" and F [extract_concepts]: "field F" and h: "rhom R F h"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val inst = PP.instance \<^const_name>\<open>rhom\<close>;
    val a = inst @{thm ring.hom_Units} @{thm h};
    val _ = PP.states ctxt "12 (TR1 A) the instance, the writing asks" (PP.post ctxt a)
      "?x \<in> Units R \<Longrightarrow> h ?x \<in> nonzero F";
    val c = inst @{thm ring.hom_closed} @{thm h};
    val _ = PP.states ctxt "12 (TR1 C) no equation with a condition meets it: premises removed"
      (PP.post ctxt c)
      "?x \<in> ring.carrier R \<Longrightarrow> h ?x \<in> ring.carrier F";
    val d = inst @{thm field.hom_into_Units} @{thm h};
    val d' = PP.post ctxt d;
    val _ = PP.states ctxt "12 (TR1 D1) removal before writing" d'
      "?x \<in> Units R \<Longrightarrow> h ?x \<in> nonzero F";
    val _ = PP.states ctxt "12 (TR1 D1) writing before removal: the same theorem"
      (PP.post ctxt (Concept_Type.selector_simplify_fixed ctxt d))
      "?x \<in> Units R \<Longrightarrow> h ?x \<in> nonzero F";
    val t = PP.post_term ctxt d (PP.read ctxt "Units F");
    val _ = PP.is_term ctxt "8 (TR3 D1) the term Units F agrees with the instance" t "nonzero F";
  \<close>
  show ?thesis ..
qed

lemma
  fixes R :: "'a ring" and S :: "'b ring" and h :: "'a \<Rightarrow> 'b"
  assumes R [extract_concepts]: "ring R" and S [extract_concepts]: "ring S" and h: "rhom R S h"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val d = PP.instance \<^const_name>\<open>rhom\<close> @{thm field.hom_into_Units} @{thm h};
    val _ = PP.states ctxt "12 (TR1 D2) field S not known: kept, and the condition closed by it"
      (PP.post ctxt d) "field S \<Longrightarrow> ?x \<in> Units R \<Longrightarrow> h ?x \<in> nonzero S";
    val _ = PP.is_term ctxt "8 (TR3 D2) the term Units S, under the premise kept"
      (PP.post_term ctxt d (PP.read ctxt "Units S")) "nonzero S";
  \<close>
  show ?thesis ..
qed

lemma
  fixes R :: "'a ring" and Fm :: "nat \<Rightarrow> 'b ring" and hm :: "nat \<Rightarrow> 'a \<Rightarrow> 'b"
  assumes R [extract_concepts]: "ring R" and hm: "\<And>i. rhom R (opp (Fm i)) (hm i)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val f = PP.instance \<^const_name>\<open>rhom\<close> @{thm field.hom_into_opp_Units} @{thm hm};
    val _ = PP.states ctxt "12 (TR1 F) the instance" (PP.post ctxt f)
      "field (Fm ?i) \<Longrightarrow> ?x \<in> Units R \<Longrightarrow> hm ?i ?x \<in> nonzero (Fm ?i)";
    val _ = PP.is_term ctxt "8 (TR3 F) the term agrees with the instance"
      (PP.post_term ctxt f (PP.read ctxt "Units (opp (Fm ?i))")) "nonzero (Fm ?i)";
  \<close>
  show ?thesis ..
qed

text \<open>Row E of TR1, as concept E's cost 4 gives it: a field fact declared concept_import_simp
  alone is no concept fact that the search finds; declared concept_intro as well, it is one\<close>

concept_instance nat_ring1: ring
  where carrier = "UNIV :: nat set" (transparent)  add = "(+)" (transparent)
    mult = "(*)" (transparent)  zero = "0" (transparent)  one = "1" (transparent)
  sorry

concept_instance nat_ring2: ring
  where carrier = "UNIV :: nat set" (transparent)  add = "(+)" (transparent)
    mult = "(*)" (transparent)  zero = "0" (transparent)  one = "1" (transparent)
  sorry

concept_instance nat_ring3: ring
  where carrier = "UNIV :: nat set" (transparent)  add = "(+)" (transparent)
    mult = "(*)" (transparent)  zero = "0" (transparent)  one = "1" (transparent)
  sorry

lemma field_nat1 [simp, concept_import_simp]: "field nat_ring1"
  sorry
lemma field_nat2 [simp, concept_import_simp, concept_intro]: "field nat_ring2"
  sorry
lemma field_nat3 [simp, concept_intro]: "field nat_ring3"
  sorry

lemma
  fixes R :: "'a ring" and p :: "'a \<Rightarrow> nat" and q :: "'a \<Rightarrow> nat" and r :: "'a \<Rightarrow> nat"
  assumes R [extract_concepts]: "ring R"
    and p: "rhom R nat_ring1 p" and q: "rhom R nat_ring2 q" and r: "rhom R nat_ring3 r"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun row name arg s =
      PP.states ctxt name (PP.post ctxt (PP.instance \<^const_name>\<open>rhom\<close> @{thm ring.hom_Units} arg)) s;
    val _ = row "12 (TR1 E1) field nat_ring1 [simp, concept_import_simp]" @{thm p}
      "?x \<in> Units R \<Longrightarrow> p ?x \<in> Units nat_ring1";
    val _ = row "12 (TR1 E2) field nat_ring2 [simp, concept_import_simp, concept_intro]"
      @{thm q} "?x \<in> Units R \<Longrightarrow> q ?x \<in> nonzero nat_ring2";
    val _ = row "12 (TR1 E3) field nat_ring3 [simp, concept_intro]" @{thm r}
      "?x \<in> Units R \<Longrightarrow> r ?x \<in> nonzero nat_ring3";
  \<close>
  show ?thesis ..
qed


section \<open>A rewrites clause with a premise that is no concept fact (item TR3, row G)\<close>

concept 'a pm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

definition pf :: "'a pm \<Rightarrow> 'a \<Rightarrow> 'a"
  where "pf M x = pm.mult M x x"

concept_instance zq: pm
  where carrier = "{0..} :: int set"  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites c: "x \<in> pm.carrier zq \<Longrightarrow> pf zq x = 2 * x"
  sorry

axiomatization trig :: "'a pm \<Rightarrow> 'a \<Rightarrow> bool" and P2 :: "'a \<Rightarrow> nat \<Rightarrow> bool"
  and Q :: "'a pm \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> bool" and foo :: "'a pm \<Rightarrow> 'a \<Rightarrow> 'a"
  where foo_pf: "foo K x = pf K x"

declare foo_pf [simp, concept_import_simp]

lemma (in pm) tr: "trig \<S> x \<Longrightarrow> x \<in> carrier \<Longrightarrow> P2 (pf \<S> x) y \<Longrightarrow> Q \<S> x y"
  sorry

lemma (in pm) tr_rev: "trig \<S> x \<Longrightarrow> P2 (pf \<S> x) y \<Longrightarrow> x \<in> carrier \<Longrightarrow> Q \<S> x y"
  sorry

lemma
  fixes a :: int
  assumes t: "trig zq a" and u: "\<And>v. trig zq v"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val inst = PP.instance \<^const_name>\<open>trig\<close>;
    val g = inst @{thm pm.tr} @{thm t};
    val g' = PP.post ctxt g;
    val _ = PP.states ctxt "8 (TR3 G) the instance" g'
      "a \<in> pm.carrier zq \<Longrightarrow> P2 (2 * a) ?y \<Longrightarrow> Q zq a ?y";
    val _ = PP.is_term ctxt "8 (TR3 G) the term pf zq a" (PP.post_term ctxt g (PP.read ctxt "pf zq a"))
      "2 * a";
    val pat = PP.post_term ctxt g (PP.read ctxt "P2 (pf zq a) ?y");
    val _ = PP.check "8 (TR3 G) the pattern P2 (pf zq a) ?y is a premise of the instance"
      (member (op aconv) (Thm.prems_of g') (HOLogic.mk_Trueprop pat));
    val g2 = inst @{thm pm.tr} @{thm u};
    val _ = PP.states ctxt "8 (TR3 G2) the instance at trig zq ?v" (PP.post ctxt g2)
      "?x \<in> pm.carrier zq \<Longrightarrow> P2 (2 * ?x) ?y \<Longrightarrow> Q zq ?x ?y";
    val _ = PP.is_term ctxt "8 (TR3 G2) the term pf zq ?x"
      (PP.post_term ctxt g2 (PP.read ctxt "pf zq ?x")) "2 * (?x :: int)";
    val _ = PP.is_term ctxt "8 (TR3) the chain foo zq a"
      (PP.post_term ctxt g (PP.read ctxt "foo zq a")) "2 * a";
    val m = PP.read ctxt "pm.mult zq a a";
    val _ = PP.check "8 (TR3) a term at which the prover is not called"
      (is_some (Concept_Type.unless_prover_called (fn ctxt' =>
        Concept_Type.selector_simplify_terms ctxt' [] [m]) ctxt));
    val m' = PP.post_term ctxt g m;
    val _ = PP.is_term ctxt "8 (TR3) it gives the term of the pass under the premises" m' "a + a";
    val _ = PP.check "8 (TR3) the pass under the premises that the removal leaves gives it too"
      (m' aconv the_single (Concept_Type.selector_simplify_terms ctxt (tl (Thm.cprems_of g)) [m]));
    val _ = PP.is_term ctxt "8 (TR3) the control: the gate false" (PP.post_term ctxt g (PP.read ctxt "P2 a 3"))
      "P2 a 3";
    val gr = inst @{thm pm.tr_rev} @{thm t};
    val gr' = PP.post ctxt gr;
    val _ = PP.states ctxt "8 (TR3 GR, the known limit) the instance keeps the premise before the condition"
      gr' "P2 (pf zq a) ?y \<Longrightarrow> a \<in> pm.carrier zq \<Longrightarrow> Q zq a ?y";
    val patr = PP.post_term ctxt gr (PP.read ctxt "P2 (pf zq a) ?y");
    val _ = PP.is_term ctxt "8 (TR3 GR, the known limit) the pattern is written" patr "P2 (2 * a) ?y";
    val _ = PP.check "8 (TR3 GR, the known limit) and is no premise of the instance"
      (not (member (op aconv) (Thm.prems_of gr') (HOLogic.mk_Trueprop patr)));
  \<close>
  show ?thesis ..
qed


section \<open>A withheld copy's instance at a global instance with transparent fields (E2's Hook_Probe)\<close>

concept 'a bm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

lemma (in bm) m_closed [simp]: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
  sorry

consts bU :: "'a bm \<Rightarrow> 'a set"

concept_instance (in bm) usub: bm
  where carrier = "H" (transparent) mult = mult (transparent) one = one (transparent)
  if sub: "H \<subseteq> bU \<S>"
  for H :: "'a set"
  sorry

typedecl tk
consts kc :: "tk set"  km :: "tk \<Rightarrow> tk \<Rightarrow> tk"  k1 :: tk

concept_instance kmon: bm
  where carrier = kc (transparent) mult = km (transparent) one = k1 (transparent)
  sorry

lemma
  fixes J :: "tk set"
  shows True
proof -
  have c3: "concept (bm.usub kmon J)" sorry
  ML_val \<open>
    val ctxt = \<^context>;
    val inst = @{thm c3} RS @{thm bm.usub.m_closed};
    val inst' = PP.post ctxt inst;
    val _ = PP.states ctxt "5 (Hook_Probe kmon) the instance" inst'
      "?x \<in> J \<Longrightarrow> ?y \<in> J \<Longrightarrow> km ?x ?y \<in> J";
    val goal = PP.read_prop ctxt "a \<in> J \<Longrightarrow> b \<in> J \<Longrightarrow> km a b \<in> J";
    val _ = PP.check "5 (Hook_Probe kmon) as a simp rule it proves km a b \<in> J"
      (can (Goal.prove ctxt ["a", "b"] [] goal) (fn {context, ...} =>
        asm_full_simp_tac (Simplifier.add_simp inst' context) 1));
  \<close>
  show ?thesis ..
qed


section \<open>Pruned premises and the tags (Import_Test's fixtures tu, tui, tuE, tuN)\<close>

consts tagu :: "'a \<Rightarrow> bool"  tagw :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"
  tagv :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"

concept 'a tu = carrier :: "'a set"

concept_instance tui: tu where carrier = "UNIV :: nat set" (transparent) by -

lemma (in tu) tuE [consumes 2, template on "tagw _ _"]:
  "x \<in> tu.carrier \<S> \<Longrightarrow> tagw (tu.carrier \<S>) x \<Longrightarrow> (tagu x \<Longrightarrow> P) \<Longrightarrow> P"
  sorry

text \<open>tuN as Import_Test has it, but the premise of its case b with an assumption, which tells
  the cases apart by use.  The attribute consumes counts the premises that are not concept
  premises: tuN consumes tu S and tagu x; its cases a and b are the other two premises\<close>

lemma tuN [consumes 1, case_names a b, template]:
  "tu S \<Longrightarrow> tagu x \<Longrightarrow> x \<in> tu.carrier S \<Longrightarrow> (tagw (tu.carrier S) y \<Longrightarrow> tagu y) \<Longrightarrow>
    tagv (tu.carrier S) x y"
  sorry

notepad
begin
  fix a b c :: nat
  ML_val \<open>ignore (PP.take ())\<close>
  assume w [apply_templates]: "tagw (tu.carrier tui) a"
  ML_val \<open>
    val ctxt = \<^context>;
    val insts = PP.take ();
    val _ = PP.show_made ctxt insts;
    val _ = PP.states ctxt "6 step 1 removes tu tui and step 3 prunes the consumed premise a \<in> UNIV"
      (the_single (PP.made_as "tuE" insts)) "(tagu a \<Longrightarrow> ?P) \<Longrightarrow> ?P";
  \<close>
  have "tagu a"
  proof (cases rule: w.tuE)
    case 1
    then show ?thesis .
  qed
  ML_val \<open>PP.check "6 the elimination consumes nothing more: its case is used" true\<close>
  have u [apply_templates]: "tu tui" by concept_fact
  ML_val \<open>
    val ctxt = \<^context>;
    val insts = PP.take ();
    val _ = PP.show_made ctxt insts;
    val _ = PP.states ctxt "6 step 3 prunes the premise ?x \<in> UNIV of the case a"
      (the_single (PP.made_as "tuN" insts))
      "tagu (?x :: nat) \<Longrightarrow> (tagw UNIV ?y \<Longrightarrow> tagu ?y) \<Longrightarrow> tagv UNIV ?x ?y";
  \<close>
  assume tb: "tagu b" and tc: "tagw UNIV c \<Longrightarrow> tagu c"
  have "tagv UNIV b c" using tb
  proof (cases rule: u.tuN [of b c])
    case b
    show "tagu c" by (rule tc [OF b])
  qed
  ML_val \<open>PP.check "6 the name a goes, the case b keeps its premise, the instance consumes tagu ?x" true\<close>
end


section \<open>The instances at a merge, made after what concept does at the beginning\<close>

text \<open>Each case: a base, A and B, theories made here; A + B and B + A, B's text on A and A's on
  B.  At a merge the package's completion makes the instance, on one parent the command; at a
  merge TN's copy at the site mi is made by the sites' catch-up.  TN gives the same on the base;
  EQ guards the registration, and MO that what a forward-use rule gives of a theorem of the theory
  is not in the table, whichever comes first\<close>

ML \<open>
  (*the theory Post_Processing_Test_name of the text on the parents, with the instances made
    there, which are noted; each fact of these names states its proposition s*)
  fun merge_case name parents text facts =
    let
      val thy = PP.theory_of_text ("Post_Processing_Test_" ^ name) parents text;
      val ctxt = Proof_Context.init_global thy;
      val made = PP.take ();
    in
      PP.show_made ctxt made;
      facts |> List.app (fn (fact, s) =>
        PP.states ctxt ("merge (" ^ name ^ ") " ^ fact) (Global_Theory.get_thm thy fact) s);
      (thy, made)
    end;

  (*MO: in A a forward-use rule and the template rule, in B the fact whose product is the
    instance's premise grp Z0, which the instance keeps*)
  val mo =
    PP.theory_of_text "Post_Processing_Test_MO" [\<^theory>]
      "concept 'a grp = carrier :: \"'a set\" + one :: 'a\n\
      \  + assumes one_closed: \"one \<in> carrier\"\n\
      \axiomatization pr :: \"'a grp \<Rightarrow> 'b grp \<Rightarrow> ('a \<times> 'b) grp\"\n\
      \  and QG :: \"'a grp \<Rightarrow> bool\" and P :: \"'a grp \<Rightarrow> bool\"\n\
      \  and Z0 :: \"nat grp\" and W0 :: \"bool grp\"";
  val mo_a_text =
    "lemma pr_left [concept_extraction]: \"grp (pr G H) \<Longrightarrow> grp G\" sorry\n\
    \lemma pq [template on \"QG G\"]: \"grp G \<Longrightarrow> QG G \<Longrightarrow> P G\" sorry";
  val mo_b_text =
    "lemma zw [concept_intro]: \"grp (pr Z0 W0)\" sorry\n\
    \lemma qz: \"QG Z0\" sorry\n\
    \template_instantiation qz";
  val mo_a = PP.theory_of_text "Post_Processing_Test_MO_A" [mo] mo_a_text;
  val mo_b = PP.theory_of_text "Post_Processing_Test_MO_B" [mo] mo_b_text;
  val _ = PP.take ();
\<close>

ML \<open>val _ = merge_case "MO_AB" [mo_a, mo_b] "" [("qz.pq", "grp Z0 \<Longrightarrow> P Z0")]\<close>
ML \<open>val _ = merge_case "MO_BA" [mo_b, mo_a] "" [("qz.pq", "grp Z0 \<Longrightarrow> P Z0")]\<close>
ML \<open>val _ = merge_case "MO_L" [mo_a] mo_b_text [("qz.pq", "grp Z0 \<Longrightarrow> P Z0")]\<close>
ML \<open>val _ = merge_case "MO_L2" [mo_b] mo_a_text [("qz.pq", "grp Z0 \<Longrightarrow> P Z0")]\<close>

ML \<open>
  (*EQ: in A an instance of cg at the transparent instance zm, its pending equation; in B a rule
    about the projection to the monoid and the template rule*)
  val eq =
    PP.theory_of_text "Post_Processing_Test_EQ" [\<^theory>]
      "consts Pc :: \"'a \<Rightarrow> bool\"\n\
      \concept 'a carrier_struct = carrier :: \"'a set\"\n\
      \concept 'a semigroup = \"'a carrier_struct\" + mult :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\"\n\
      \concept 'a monoid = \"'a semigroup\" + one :: 'a\n\
      \concept 'a group = \"'a monoid\" + inv :: \"'a \<Rightarrow> 'a\"\n\
      \concept 'a comm_monoid = \"'a monoid\"\n\
      \concept 'a cg = \"'a group\" + assumes cg_t: \"Pc \<S>\"\n\
      \concept_instance zm: monoid\n\
      \  where carrier = \"UNIV :: int set\" (transparent)  mult = \"(+)\" (transparent)\n\
      \    one = \"0\" (transparent)\n\
      \  sorry\n\
      \axiomatization QM :: \"'a monoid \<Rightarrow> bool\" and PM :: \"'a monoid \<Rightarrow> bool\"";
  val eq_a_text =
    "concept_instance zg: cg where monoid = zm (transparent)  inv = \"uminus\" (transparent) sorry\n\
    \lemma qzm: \"QM zm\" sorry\n\
    \template_instantiation qzm";
  val eq_b_text =
    "lemma cg_cm [concept_intro]: \"cg G \<Longrightarrow> comm_monoid (group.monoid G)\" sorry\n\
    \lemma pqm [template on \"QM M\"]: \"comm_monoid M \<Longrightarrow> QM M \<Longrightarrow> PM M\" sorry";
  val eq_a = PP.theory_of_text "Post_Processing_Test_EQ_A" [eq] eq_a_text;
  val eq_b = PP.theory_of_text "Post_Processing_Test_EQ_B" [eq] eq_b_text;
  val _ = PP.take ();
\<close>

ML \<open>val _ = merge_case "EQ_AB" [eq_a, eq_b] "" [("qzm.pqm", "PM zm")]\<close>
ML \<open>val _ = merge_case "EQ_BA" [eq_b, eq_a] "" [("qzm.pqm", "PM zm")]\<close>
ML \<open>val _ = merge_case "EQ_L" [eq_a] eq_b_text [("qzm.pqm", "PM zm")]\<close>
ML \<open>val _ = merge_case "EQ_L2" [eq_b] eq_a_text [("qzm.pqm", "PM zm")]\<close>

ML \<open>
  (*TN: in A a note of mag marked concept_export, with the package's attribute template, whose
    instances are simp; in B the instance mi, whose site takes the note at a merge in the sites'
    catch-up, and the argument lz*)
  val tn =
    PP.theory_of_text "Post_Processing_Test_TN" [\<^theory>]
      "concept 'a mag = carrier :: \"'a set\" + op :: \"'a \<Rightarrow> 'a \<Rightarrow> 'a\"\n\
      \axiomatization LL :: \"'a mag \<Rightarrow> 'a \<Rightarrow> bool\"";
  val tn_a_text =
    "lemma (in mag) tn [template on \"LL \<S> _\" [simp], concept_export]:\n\
    \  \"LL \<S> x \<Longrightarrow> op x x = x\" sorry";
  val tn_b_text =
    "concept_instance mi: mag where carrier = \"UNIV :: int set\" (transparent)\n\
    \  op = \"max\" (transparent) sorry\n\
    \lemma lz: \"LL mi 3\" sorry\n\
    \template_instantiation lz";
  val tn_a = PP.theory_of_text "Post_Processing_Test_TN_A" [tn] tn_a_text;
  val tn_b = PP.theory_of_text "Post_Processing_Test_TN_B" [tn] tn_b_text;
  val tn_facts =
    [("mi.tn", "LL mi ?x \<Longrightarrow> max ?x ?x = ?x"), ("lz.tn", "max (3 :: int) 3 = 3")];
  val _ = PP.take ();
\<close>

ML \<open>val tn_ab = merge_case "TN_AB" [tn_a, tn_b] "" tn_facts\<close>
ML \<open>val tn_ba = merge_case "TN_BA" [tn_b, tn_a] "" tn_facts\<close>
ML \<open>val tn_l = merge_case "TN_L" [tn_a] tn_b_text tn_facts\<close>
ML \<open>val tn_l2 = merge_case "TN_L2" [tn_b] tn_a_text tn_facts\<close>

ML \<open>
  val (tn_l_thy, tn_l_made) = tn_l;
  val _ =
    PP.check "merge (TN) the instances made at TN_AB, TN_BA, TN_L2 state those of TN_L, in order"
      (forall (fn (_, made) =>
          eq_list (PP.same_prop tn_l_thy o apply2 (Thm.prop_of o #2)) (made, tn_l_made))
        [tn_ab, tn_ba, tn_l2]);
\<close>


section \<open>The flag of the gate: a relation rule, and an extended cong rule (item TR4)\<close>

definition eqm :: "int \<Rightarrow> int \<Rightarrow> bool" where "eqm x y \<longleftrightarrow> x mod 4 = y mod 4"
definition fm :: "int \<Rightarrow> int" where "fm x = x mod 4"
definition at1 :: int where "at1 = 1"
definition at5 :: int where "at5 = 5"
axiomatization pi :: "int \<Rightarrow> bool"

lemma eqm_refl: "eqm x x" by (simp add: eqm_def)
lemma eqm_trans [trans]: "eqm x y \<Longrightarrow> eqm y z \<Longrightarrow> eqm x z" by (simp add: eqm_def)
declare eqm_refl [cong "eqm"]
lemma fm_cong: "eqm x x' \<Longrightarrow> fm x = fm x'" by (simp add: eqm_def fm_def)
lemma at5_at1: "eqm at5 at1" by (simp add: eqm_def at5_def at1_def)

declare at5_at1 [concept_import_simp]

ML \<open>
  val ctxt = \<^context>;
  val th = PP.stated ctxt "pi (fm at5)";
  val _ = PP.check "10 a relation rule alone sets the flag"
    (Concept_Type.selector_has_extended_rule ctxt andalso
      not (Concept_Type.may_rewrite ctxt (Thm.prop_of th)));
  val _ = PP.check "10 and changes nothing" (Thm.eq_thm_prop (PP.post ctxt th, th));
\<close>

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (fn ctxt =>
  Context.proof_of (the (Simplifier.add_extended_cong NONE @{thm fm_cong} (Context.Proof ctxt)))))\<close>

ML \<open>
  val ctxt = \<^context>;
  val _ = PP.states ctxt "10 an extended cong rule put in by ML: pi (fm at5) is written"
    (PP.post ctxt (PP.stated ctxt "pi (fm at5)")) "pi (fm at1)";
\<close>

end
