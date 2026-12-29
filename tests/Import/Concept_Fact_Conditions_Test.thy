(*test of the conditions of selector equations that are concept facts, in the pass that makes a
  copy: every concept fact without schematic variables, concept t or a fact of a concept predicate
  (fld S), is closed by a premise of the pass that states it, else by the search
  (CONCEPT_DESIGN_E_IMPORT.md 6.4 step 3; concept E, NAMED_PREMISE_PLAN.md, 2026-12-29).  The
  places that give such a condition: a view whose host is it, an instance whose condition gives
  it, an instance in the concept that is it, a fact handed over with it in front, a closed
  structure whose fact the theory has.  The rules are tags, so that only the rewriting shows; the
  goals by the user's simp and auto*)
theory Concept_Fact_Conditions_Test
  imports Concept.Concept
begin

ML \<open>
structure CFC =
struct

val out_path =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "concept_fact_conditions_test.out");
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

fun shown ctxt th = shown_term ctxt (Thm.prop_of th);

fun has_const c t = Term.exists_Const (fn (c', _) => c' = c) t;

(*whether the simpset of the context has a rewrite rule made of this theorem*)
fun in_simpset ctxt th =
  let
    val rules = map (Thm.prop_of o #2) (Simplifier.dest_simps (Simplifier.simpset_of ctxt));
    val mine = map (Thm.prop_of o #thm) (Simplifier.mk_rrules ctxt (Thm.transfer' ctxt th));
  in exists (fn p => exists (fn q => p aconv q) rules) mine end;

fun written ctxt th sources =
  shown ctxt th ^ "   [" ^ commas (map (Long_Name.base_name o #1 o Token.name_of_src) sources) ^
    (if in_simpset ctxt th then "; in the simpset" else "") ^ "]";

(*the copies held at the site of the constant site whose propositions have the constant c, each
  written out with its declarations; all copies held there are counted*)
fun copies ctxt site c =
  let
    val thy = Proof_Context.theory_of ctxt;
    val full = Sign.intern_const thy site;
    val all =
      Concept_Import.site_names thy
      |> filter (fn s => hd (space_explode " " s) = full)
      |> maps (Concept_Import.copies_at thy);
    val some = filter (fn {copy, ...} => has_const c (Thm.prop_of copy)) all;
    val _ =
      out ("  at " ^ site ^ ": " ^ string_of_int (length all) ^ " copies held, with " ^
        Long_Name.base_name c ^ ":");
    val _ = some |> List.app (fn {copy, sources, ...} => out ("    " ^ written ctxt copy sources));
  in map (shown ctxt o #copy) some end;

(*the notes of the concept C whose rules have the constant c, written out*)
fun notes ctxt C c =
  let
    val thy = Proof_Context.theory_of ctxt;
    val ns = Concept_Import.notes_of thy (Sign.intern_type thy C);
    val some = filter (fn {rule, ...} => has_const c (Thm.prop_of rule)) ns;
    val _ =
      out ("  notes of " ^ C ^ ": " ^ string_of_int (length ns) ^ ", with " ^
        Long_Name.base_name c ^ ":");
    val _ = some |> List.app (fn {rule, sources, ...} => out ("    " ^ written ctxt rule sources));
  in map (shown ctxt o #rule) some end;

fun thm ctxt name th = (out ("  " ^ name ^ ": " ^ shown ctxt th); shown ctxt th);

fun prop ctxt s = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s;

(*whether the tactic proves the goal, in at most 20 seconds; the subgoals left are written*)
fun proves tac ctxt s =
  (case
    Timeout.apply (Time.fromSeconds 20)
      (fn () => Seq.pull (tac ctxt (Goal.init (Thm.cterm_of ctxt (prop ctxt s))))) ()
   of
    SOME (st, _) =>
      (if Thm.nprems_of st = 0 then ()
       else out ("  left: " ^ space_implode "; " (map (shown_term ctxt) (Thm.prems_of st)));
       Thm.nprems_of st = 0)
  | NONE => (out "  no result"; false))
  handle ERROR msg => (out ("  error: " ^ msg); false)
    | Timeout.TIMEOUT _ => (out "  timeout"; false);

val by_simp = proves (fn ctxt => CHANGED_PROP (asm_full_simp_tac ctxt 1));
fun by_simp_del ths =
  proves (fn ctxt => CHANGED_PROP (asm_full_simp_tac (Simplifier.del_simps ths ctxt) 1));
val by_auto = proves (fn ctxt => CHANGED_PROP (auto_tac ctxt));
val by_blast = proves (fn ctxt => blast_tac ctxt 1);

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then ()
   else error ("concept_fact_conditions_test: " ^ commas (rev (! failures))));

end
\<close>

section \<open>The world\<close>

text \<open>A monoid, a ring on it, a field; eq_f and eq_r, equations whose condition is a fact of a
  concept predicate, declared concept_import_simp and simp; an instance pm whose rewrites clause
  has a condition that is no concept fact\<close>

concept 'a mon = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
  + assumes closed: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier"
    and unit: "one \<in> carrier"
concept 'a rng = mm: "'a mon" + zero :: 'a
  + assumes zero_in: "zero \<in> mon.carrier mm"
concept 'a fld = "'a rng"
  + assumes inverses: "x \<in> mon.carrier mm \<Longrightarrow> x \<noteq> zero \<Longrightarrow> \<exists>y\<in>mon.carrier mm. mon.mult mm x y = mon.one mm"

axiomatization
  op1 op2 op3 op4 :: "'a mon \<Rightarrow> 'a \<Rightarrow> 'a" and finv rinv uinv :: "'a rng \<Rightarrow> 'a \<Rightarrow> 'a"
  and pinv :: "nat \<Rightarrow> nat \<Rightarrow> nat" and mu :: "'a rng \<Rightarrow> 'a mon"
  and tagp :: "'a \<Rightarrow> bool" and posn :: "nat \<Rightarrow> bool"
  where eq_f: "fld S \<Longrightarrow> op1 (rng.mm S) x = finv S x"
    and eq_r: "rng S \<Longrightarrow> op2 (rng.mm S) x = rinv S x"
    and eq_u: "fld S \<Longrightarrow> op4 (mu S) x = uinv S x"

declare eq_f [simp, concept_import_simp] and eq_r [simp, concept_import_simp]
  and eq_u [simp, concept_import_simp]

concept_instance pm: mon
  where carrier = "{..<n}" (transparent)  mult = "\<lambda>x y. x * y mod n"  one = "1 mod n"
  rewrites "posn n \<Longrightarrow> op3 (pm n) x = pinv n x"
  for n :: nat
  sorry

lemma (in mon) q1 [simp]: "tagp (op1 \<S> x)"
  sorry
lemma (in mon) q2 [simp]: "tagp (op2 \<S> x)"
  sorry
lemma (in mon) q3 [simp]: "tagp (op3 \<S> x)"
  sorry
lemma (in mon) q4 [simp]: "tagp (op4 \<S> x)"
  sorry


section \<open>A view whose host is the condition\<close>

text \<open>The notes of rng made at its view rng.mm: the condition rng S of eq_r is the host's, so
  q2 is written on rinv; the condition fld S of eq_f is not given there, so q1 keeps op1.  The
  view holds the copy of q2\<close>

ML \<open>
  val ctxt = \<^context>;
  val _ = CFC.check "V: the notes of rng made at its view: q2 written on rinv, the others as they are"
    (CFC.notes ctxt "rng" \<^const_name>\<open>tagp\<close> =
      ["rng ?\<S> \<Longrightarrow> tagp (op1 (rng.mm ?\<S>) ?x)", "rng ?\<S> \<Longrightarrow> tagp (rinv ?\<S> ?x)",
       "rng ?\<S> \<Longrightarrow> tagp (op3 (rng.mm ?\<S>) ?x)", "rng ?\<S> \<Longrightarrow> tagp (op4 (rng.mm ?\<S>) ?x)"]);
  val _ = CFC.check "V: the view rng.mm holds the copy of q2 on rinv"
    (CFC.copies ctxt "rng.mm" \<^const_name>\<open>tagp\<close> = ["rng ?\<S> \<Longrightarrow> tagp (rinv ?\<S> ?x)"]);
\<close>


section \<open>An instance whose condition gives the condition\<close>

concept_instance wr: rng
  where mm = "rng.mm R"  zero = "rng.zero R"
  if f: "fld R"
  for R :: "'a rng"
  sorry

ML \<open>
  val ctxt = \<^context>;
  val _ = CFC.check "W: wr holds the copy of q1 on finv, the condition fld R of wr giving fld"
    (member (op =) (CFC.copies ctxt "wr" \<^const_name>\<open>tagp\<close>)
      "concept (wr ?R) \<Longrightarrow> tagp (finv ?R ?x)");
\<close>


section \<open>An instance in the concept that is the condition\<close>

concept_instance (in fld) cp: rng
  where mm = "rng.mm \<S>"  zero = "rng.zero \<S>"
  sorry

ML \<open>
  val ctxt = \<^context>;
  val _ = CFC.check "N: fld.cp holds the copy of q1 on finv"
    (member (op =) (CFC.copies ctxt "fld.cp" \<^const_name>\<open>tagp\<close>)
      "concept (fld.cp ?S) \<Longrightarrow> tagp (finv ?S ?x)");
\<close>


section \<open>A fact handed to of_concept, with the condition in front and without it\<close>

text \<open>With fld ?S or rng ?S in front the condition is given; the condition posn ?n of
  pm.rewrites is no concept fact, so the pass simplifies it and closes it from the premise, as
  before; without a premise nothing changes\<close>

lemmas q1_f = mon.q1[of_concept "fld ?S \<Longrightarrow> mon (rng.mm ?S)"]
lemmas q2_r = mon.q2[of_concept "rng ?S \<Longrightarrow> mon (rng.mm ?S)"]
lemmas q2_f = mon.q2[of_concept "fld ?S \<Longrightarrow> mon (rng.mm ?S)"]
lemmas q1_r = mon.q1[of_concept "rng ?S \<Longrightarrow> mon (rng.mm ?S)"]
lemmas q3_p = mon.q3[of_concept "posn ?n \<Longrightarrow> mon (pm ?n)"]
lemmas q3_0 = mon.q3[of_concept "mon (pm ?n)"]

ML \<open>
  val ctxt = \<^context>;
  val _ = CFC.check "O: q1 at fld ?S \<Longrightarrow> mon (rng.mm ?S) is written on finv"
    (CFC.thm ctxt "q1_f" @{thm q1_f} = "fld ?S \<Longrightarrow> tagp (finv ?S ?x)");
  val _ = CFC.check "O: q2 at rng ?S \<Longrightarrow> mon (rng.mm ?S) is written on rinv"
    (CFC.thm ctxt "q2_r" @{thm q2_r} = "rng ?S \<Longrightarrow> tagp (rinv ?S ?x)");
  val _ = CFC.check "O: q2 at fld ?S \<Longrightarrow> mon (rng.mm ?S) is written on rinv, rng S by the search"
    (CFC.thm ctxt "q2_f" @{thm q2_f} = "fld ?S \<Longrightarrow> tagp (rinv ?S ?x)");
  val _ = CFC.check "O: q1 at rng ?S \<Longrightarrow> mon (rng.mm ?S) keeps op1: fld ?S is not given"
    (CFC.thm ctxt "q1_r" @{thm q1_r} = "rng ?S \<Longrightarrow> tagp (op1 (rng.mm ?S) ?x)");
  val _ = CFC.check "O: q3 at posn ?n \<Longrightarrow> mon (pm ?n), a premise that is no concept fact"
    (CFC.thm ctxt "q3_p" @{thm q3_p} = "posn ?n \<Longrightarrow> tagp (pinv ?n ?x)");
  val _ = CFC.check "O: q3 at mon (pm ?n), without a premise"
    (CFC.thm ctxt "q3_0" @{thm q3_0} = "tagp (op3 (pm ?n) ?x)");
\<close>


section \<open>The goals by the user's simp\<close>

lemma
  fixes F R :: "'a rng" and n m :: nat
  assumes [concept_intro]: "fld F" "concept (wr R)" and [simp]: "posn n"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = CFC.check "G1 fld F: tagp (op1 (rng.mm F) x) by simp"
      (CFC.by_simp ctxt "tagp (op1 (rng.mm F) x)");
    val _ = CFC.check "G1 the same, eq_f taken out of simp"
      (CFC.by_simp_del @{thms eq_f} ctxt "tagp (op1 (rng.mm F) x)");
    val _ = CFC.check "G2 fld F: tagp (op2 (rng.mm F) x) by simp"
      (CFC.by_simp ctxt "tagp (op2 (rng.mm F) x)");
    val _ = CFC.check "G3 concept (wr R): tagp (op1 (rng.mm (wr R)) x) by simp"
      (CFC.by_simp ctxt "tagp (op1 (rng.mm (wr R)) x)");
    val _ = CFC.check "G4 fld F: tagp (op1 (rng.mm (fld.cp F)) x) by simp"
      (CFC.by_simp ctxt "tagp (op1 (rng.mm (fld.cp F)) x)");
    val _ = CFC.check "G5 posn n: tagp (op3 (pm n) x) is not proved by simp: no copy has the premise posn n in front"
      (not (CFC.by_simp ctxt "tagp (op3 (pm n) x)"));
    val _ = CFC.check "G5 the same, pm.rewrites taken out of simp"
      (CFC.by_simp_del @{thms pm.rewrites} ctxt "tagp (op3 (pm n) x)");
    val _ = CFC.check "G6 posn m not known: tagp (op3 (pm m) x) by simp"
      (CFC.by_simp ctxt "tagp (op3 (pm m) x)");
  \<close>
  show ?thesis ..
qed


section \<open>An intro rule and a dest rule, by auto\<close>

axiomatization tagr tags tagt :: "'a \<Rightarrow> bool"

lemma (in mon) i1 [intro]: "tagr (op1 \<S> x)"
  sorry
lemma (in mon) d1 [dest]: "tags (op1 \<S> x) \<Longrightarrow> tagt x"
  sorry

ML \<open>
  val ctxt = \<^context>;
  val _ = CFC.check "C: wr holds the copy of the intro rule on finv"
    (CFC.copies ctxt "wr" \<^const_name>\<open>tagr\<close> = ["concept (wr ?R) \<Longrightarrow> tagr (finv ?R ?x)"]);
  val _ = CFC.check "C: fld.cp holds the copy of the dest rule on finv"
    (CFC.copies ctxt "fld.cp" \<^const_name>\<open>tags\<close> =
      ["\<lbrakk>concept (fld.cp ?S); tags (finv ?S ?x)\<rbrakk> \<Longrightarrow> tagt ?x"]);
\<close>

lemma
  fixes F D :: "'a rng"
  assumes [concept_intro]: "fld F" "rng D"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = CFC.check "J1 fld F: tagr (op1 (rng.mm F) x) is not proved by blast, as written"
      (not (CFC.by_blast ctxt "tagr (op1 (rng.mm F) x)"));
    val _ = CFC.check "J1 fld F: tagr (op1 (rng.mm F) x) by auto"
      (CFC.by_auto ctxt "tagr (op1 (rng.mm F) x)");
    val _ = CFC.check "J1 rng D: tagr (op1 (rng.mm D) x) by auto"
      (CFC.by_auto ctxt "tagr (op1 (rng.mm D) x)");
    val _ = CFC.check "J2 fld F: tags (op1 (rng.mm F) x) \<Longrightarrow> tagt x by auto"
      (CFC.by_auto ctxt "tags (op1 (rng.mm F) x) \<Longrightarrow> tagt x");
    val _ = CFC.check "J2 rng D: tags (op1 (rng.mm D) x) \<Longrightarrow> tagt x by auto"
      (CFC.by_auto ctxt "tags (op1 (rng.mm D) x) \<Longrightarrow> tagt x");
  \<close>
  show ?thesis ..
qed


section \<open>use_concept with the condition in front\<close>

text \<open>mu F is at no site; the copy of q4 that use_concept makes has fld F in front, and the
  pass closes the condition fld F of eq_u by it\<close>

lemma
  fixes F :: "'a rng"
  assumes [concept_intro]: "fld F"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = CFC.check "U fld F: tagp (op4 (mu F) x) is not proved by simp before use_concept"
      (not (CFC.by_simp ctxt "tagp (op4 (mu F) x)"));
  \<close>
  use_concept "fld F \<Longrightarrow> mon (mu F)"
    sorry
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = CFC.check "U fld F: tagp (op4 (mu F) x) by simp after use_concept \"fld F \<Longrightarrow> mon (mu F)\""
      (CFC.by_simp ctxt "tagp (op4 (mu F) x)");
  \<close>
  show ?thesis ..
qed


section \<open>A closed structure whose fact the theory has\<close>

text \<open>F0 is a field by a fact of the theory.  At a fact without premise or schematic variable
  the copy is made first where the fact is not taken apart (Concept_Import.proof_copy); the
  condition asks for a search there, so it is made again where the fact is taken apart\<close>

axiomatization F0 :: "nat rng" where F0_fld [concept_intro]: "fld F0"

lemmas q1_F0 = mon.q1[of_concept "mon (rng.mm F0)"]
lemmas q2_F0 = mon.q2[of_concept "mon (rng.mm F0)"]

ML \<open>
  val ctxt = \<^context>;
  val _ = CFC.check "F: q1 at mon (rng.mm F0) is written on finv"
    (CFC.thm ctxt "q1_F0" @{thm q1_F0} = "tagp (finv F0 ?x)");
  val _ = CFC.check "F: q2 at mon (rng.mm F0) is written on rinv"
    (CFC.thm ctxt "q2_F0" @{thm q2_F0} = "tagp (rinv F0 ?x)");
\<close>

lemma True
proof -
  use_concept "mon (rng.mm F0)" by concept_fact
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = CFC.check "F: tagp (op1 (rng.mm F0) x) by simp after use_concept \"mon (rng.mm F0)\""
      (CFC.by_simp ctxt "tagp (op1 (rng.mm F0) x)");
    val _ = CFC.check "F: tagp (op2 (rng.mm F0) x) by simp after use_concept"
      (CFC.by_simp ctxt "tagp (op2 (rng.mm F0) x)");
  \<close>
  show ?thesis ..
qed

ML \<open>CFC.finish ()\<close>

end
