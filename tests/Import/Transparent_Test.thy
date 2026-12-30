(*test of the import where instances do not unfold unless a where clause is marked
  (transparent): which instances are import sites, what the copies keep, and what the mark
  concept_export and the handler of concept_intro do there (concept E, 2026-12-19)*)
theory Transparent_Test
  imports Concept.Concept
begin

ML \<open>
structure TTest =
struct

val out_path = Path.append (Resources.master_directory \<^theory>) (Path.basic "transparent_test.out");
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

(*the site of an instance by its name without the theory*)
fun site ctxt name =
  find_first (fn full => Long_Name.implode (tl (Long_Name.explode full)) = name orelse full = name)
    (Concept_Import.site_names (Proof_Context.theory_of ctxt));

val is_site = is_some oo site;

fun copies ctxt name =
  (case site ctxt name of
    SOME full =>
      map (shown ctxt o #copy) (Concept_Import.copies_at (Proof_Context.theory_of ctxt) full)
  | NONE => []);

(*the site holds a copy with this text in it*)
fun has ctxt name part =
  let val found = filter (String.isSubstring part) (copies ctxt name)
  in out ("  copies at " ^ name ^ " with " ^ part ^ ": " ^ commas found); not (null found) end;

(*the fact of this name is one theorem with this text in it*)
fun fact ctxt name part =
  (case try (Proof_Context.get_thms ctxt) name of
    SOME [th] => (out ("  " ^ name ^ ": " ^ shown ctxt th); String.isSubstring part (shown ctxt th))
  | SOME ths => (out ("  " ^ name ^ ": " ^ string_of_int (length ths) ^ " theorems"); false)
  | NONE => (out ("  " ^ name ^ ": no such fact"); false));

fun unnamed ctxt name = not (can (Proof_Context.get_thms ctxt) name);

(*the notes of a concept made at an instance in it, as they are shown*)
fun body_notes ctxt concept =
  let val thy = Proof_Context.theory_of ctxt in
    Concept_Import.notes_of thy (Sign.intern_const thy concept)
    |> filter #through_body |> map (shown ctxt o #rule)
  end;

(*the intro table of the theory has an entry of this proposition, whatever the names of its
  variables; its type variables are schematic, as those of an entry are*)
fun has_entry ctxt s =
  let
    val thy = Proof_Context.theory_of ctxt;
    val p =
      Logic.varify_types_global
        (Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s);
    val found = exists (fn q => Pattern.equiv thy (p, q)) (Concept_Reasoner.theory_propositions thy);
  in out ("  entry " ^ s ^ ": " ^ Bool.toString found); found end;

(*simp proves the proposition*)
fun by_simp ctxt text =
  let val prop = Syntax.read_prop ctxt text in
    can (fn () => Goal.prove ctxt [] [] prop (fn {context, ...} => asm_full_simp_tac context 1)) ()
  end;

fun provable ctxt text =
  can (Goal.prove ctxt [] [] (Syntax.read_prop ctxt text)) (fn {context, ...} =>
    Concept_Fact.concept_fact_tac
      {instantiate = false, conditions = false, max_distance = NONE, warn_goal_limit = false}
      context 1);

fun contextual ctxt text =
  let val p = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) text
  in exists (fn q => Pattern.equiv (Proof_Context.theory_of ctxt) (p, q))
    (#entries (Concept_Reasoner.contextual_contents ctxt)) end;

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("transparent_test: " ^ commas (rev (! failures))));

end
\<close>

concept 'a tm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

lemma (in tm) tm_r_one [simp]: "x \<in> tm.carrier \<S> \<Longrightarrow> tm.mult \<S> x (tm.one \<S>) = x"
  sorry
lemma (in tm) tm_twice [concept_export]:
  "x \<in> tm.carrier \<S> \<Longrightarrow> tm.mult \<S> (tm.one \<S>) (tm.mult \<S> (tm.one \<S>) x) = x"
  sorry

concept 'a tg = "'a tm" + inv :: "'a \<Rightarrow> 'a"

lemma (in tg) tg_l_inv [simp]:
  "x \<in> tm.carrier (tg.tm \<S>) \<Longrightarrow> tm.mult (tg.tm \<S>) (tg.inv \<S> x) x = tm.one (tg.tm \<S>)"
  sorry


section \<open>An instance on which the user's simp rewrites nothing\<close>

text \<open>No clause marked, no part from another structure, no rewrites: no site, so no copy and no
  name, also of a marked rule.  The copy that of_concept makes keeps every selector; with the
  equation of a field unfolded it has the value of the field\<close>

concept_instance zg0: tg
  where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"  inv = "uminus"
  by -

lemmas zg0_twice = tm.tm_twice[xOF zg0]

lemmas zg0_r_one = tm.tm_r_one[of_concept "tm (tg.tm zg0)"]
lemmas zg0_r_one_unfolded = tm.tm_r_one[of_concept "tm (tg.tm zg0)", unfolded zg0.one]

ML \<open>
val _ = TTest.check "zg0: no site" (not (TTest.is_site \<^context> "zg0"));
val _ = TTest.check "zg0: no name of a marked rule" (TTest.unnamed \<^context> "zg0.tm_twice");
val _ = TTest.check "zg0: xOF keeps the selectors of the marked rule"
  (TTest.fact \<^context> "zg0_twice" "tm.mult (tg.tm zg0) (tm.one (tg.tm zg0))");
val _ = TTest.check "zg0: of_concept keeps the selectors"
  (TTest.fact \<^context> "zg0_r_one" "tm.mult (tg.tm zg0) ?x (tm.one (tg.tm zg0)) = ?x");
val _ = TTest.check "zg0: with the equation of its field one unfolded, its value"
  (TTest.fact \<^context> "zg0_r_one_unfolded" "tm.mult (tg.tm zg0) ?x 0 = ?x");
\<close>

text \<open>use_concept there declares no copy; with a name it binds the marked rule\<close>

lemma True
proof -
  use_concept K: "tg zg0" by concept_fact
  ML_val \<open>
    val _ = TTest.check "use_concept at zg0: the marked rule by the name"
      (exists (can (Proof_Context.get_thms \<^context>)) ["K.tm_twice", "K.tm.tm_twice"]);
    val _ = TTest.check "use_concept at zg0: no simp rule of a copy"
      (Simplifier.dest_simps (Simplifier.simpset_of \<^context>)
        |> forall (fn (_, th) => not (String.isSubstring "zg0" (TTest.shown \<^context> th))));
  \<close>
  show ?thesis ..
qed

text \<open>the first member of a family with no clause marked is no site; a member that continues it
  on another concept has it as a source, which the user's simp uses: a site, whose copies
  bridge the view of the major parent to that member, the inverse kept\<close>

concept_family tf

concept_instance tf: tm where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"
  by -

concept_instance tf: tg where inv = "uminus"
  by -

ML \<open>
val _ = TTest.check "tf.tm: no site" (not (TTest.is_site \<^context> "tf.tm"));
val _ = TTest.check "tf.tg: a site" (TTest.is_site \<^context> "tf.tg");
val _ = TTest.check "tf.tg: the copy of tg_l_inv on tf.tm, the inverse kept"
  (TTest.has \<^context> "tf.tg" "tm.mult tf.tm (tg.inv tf.tg ?x) ?x = tm.one tf.tm");
val _ = TTest.check "tf.tg: simp proves l_inv through the copy"
  (TTest.by_simp \<^context>
    "x \<in> tm.carrier (tg.tm tf.tg) \<Longrightarrow> tm.mult (tg.tm tf.tg) (tg.inv tf.tg x) x = tm.one (tg.tm tf.tg)");
\<close>


section \<open>Sites by a mark and by rewrites\<close>

text \<open>an instance with one clause not marked: the copies keep the selector of that field; a marked
  rule is named there, though it does not mention that field\<close>

concept_instance zs: tg
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
    inv = "uminus"
  by -

ML \<open>
val _ = TTest.check "zs: a site" (TTest.is_site \<^context> "zs");
val _ = TTest.check "zs: the copy of tg_l_inv keeps the inverse"
  (TTest.has \<^context> "zs" "tg.inv zs ?x + ?x = 0");
val _ = TTest.check "zs.tm_twice" (TTest.fact \<^context> "zs.tm_twice" "0 + (0 + ?x) = ?x");
\<close>

text \<open>Marking just the inverse gives names even to rules that do not use it.\<close>

concept_instance zi: tg
  where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"  inv = "uminus" (transparent)
  by -

ML \<open>
val _ = TTest.check "zi: name of an unchanged marked rule"
  (TTest.fact \<^context> "zi.tm_twice" "tm.mult (tg.tm zi) (tm.one (tg.tm zi))");
val _ = TTest.check "only marked inverse values unfold"
  (Concept_Type.values_headed_by \<^theory> \<^const_name>\<open>uminus\<close>
    |> filter (fn {const, unfolds, ...} =>
        unfolds andalso dest_Const_name const = \<^const_name>\<open>tg.inv\<close>)
    |> map #declared |> (fn names => names = [\<^const_name>\<open>zi\<close>]));
\<close>

text \<open>The product of a quotient unfolds; the equivalence relation does not.\<close>

concept 'a quotient_ops = opq :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + eq :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
lemma (in quotient_ops) idem [simp]: "quotient_ops.eq \<S> (quotient_ops.opq \<S> x x) x"
  sorry
concept_instance splitq: quotient_ops
  where opq = "max :: nat \<Rightarrow> nat \<Rightarrow> nat" (transparent)  eq = "(=)"
  by -

ML \<open>
local
  fun estimates goal rule =
    let
      val ctxt = \<^context>;
      val structures = Concept_Match.structures ctxt {goal = [goal], facts = []};
    in
      Concept_Match.matches ctxt {goal = [goal], structures = structures} rule
      |> map_filter (fn {estimate, ...} => Option.map #prop (Lazy.force estimate))
    end;
  val goal = \<^prop>\<open>quotient_ops.eq splitq (max (x::nat) x) x\<close>;
in
val _ = TTest.check "the estimate for splitq keeps eq and unfolds the product"
  (exists (fn p => Pattern.equiv \<^theory> (p, Thm.prop_of @{thm splitq.idem}))
    (estimates goal @{thm quotient_ops.idem}));
val _ = TTest.check "no estimate for the opaque zg0"
  (null (estimates \<^prop>\<open>tg.inv zg0 x = x\<close> @{thm tg.tg_l_inv}));
end
val _ = TTest.check "splitq: eq stays on the instance, the product unfolds"
  (TTest.has \<^context> "splitq" "quotient_ops.eq splitq (max ?x ?x) ?x");
\<close>

text \<open>an instance with only rewrites: a site, whose copies are rewritten by them, the fields
  kept\<close>

definition tdbl :: "'a tm \<Rightarrow> 'a \<Rightarrow> 'a"
  where "tdbl M x = tm.mult M x x"

lemma (in tm) tdbl_one [simp]: "tdbl \<S> (tm.one \<S>) = tm.one \<S>"
  sorry

concept_instance zw: tm
  where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"
  rewrites d: "tdbl zw x = 2 * x"
  sorry

ML \<open>
val _ = TTest.check "zw: a site by its rewrites" (TTest.is_site \<^context> "zw");
val _ = TTest.check "zw: the copy of tdbl_one by its rewrites, the unit kept"
  (TTest.has \<^context> "zw" "2 * tm.one zw = tm.one zw");
\<close>

text \<open>a marked rule declared later: named at the site, not at the instance that is none\<close>

declare (in tm) tm_r_one [concept_export]

ML \<open>
val _ = TTest.check "zs.tm_r_one, and no zg0.tm_r_one"
  (TTest.fact \<^context> "zs.tm_r_one" "?x + 0 = ?x" andalso TTest.unnamed \<^context> "zg0.tm_r_one");
\<close>


section \<open>An instance in a concept\<close>

text \<open>with no clause marked it is no site, and the concept gets no note from it\<close>

concept_instance (in tm) tsub0: tm
  where carrier = H  mult = "tm.mult \<S>"  one = "tm.one \<S>"
  if one_h: "tm.one \<S> \<in> H"
  for H :: "'a set"
  sorry

ML \<open>
val _ = TTest.check "tm.tsub0: no site, no note of tm from it"
  (not (TTest.is_site \<^context> "tm.tsub0") andalso
    not (exists (String.isSubstring "tm.tsub0") (TTest.body_notes \<^context> "tm")));
\<close>

concept 'a tq = carrier :: "'a set"

consts twa :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a tq"
consts twb :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a tq"
consts twc :: "'a set \<Rightarrow> 'a tq"

lemma (in tm) ti_plain [concept_intro]: "tq (twa (tm.carrier \<S>) (tm.one \<S>))"
  sorry
lemma (in tm) ti_marked [concept_intro, concept_export]: "tq (twb (tm.carrier \<S>) (tm.one \<S>))"
  sorry
lemma (in tm) ti_novalue [concept_intro, concept_export]: "tq (twc (tm.carrier \<S>))"
  sorry

text \<open>The form of an opaque selector is still the selector.  The unmarked rule has no
  copy in the proof, either on the selector or on its value.\<close>

lemma
  fixes H :: "int set"
  assumes sub [extract_concepts]: "concept (tm.tsub0 tf.tm H)"
  shows True
proof -
  ML_val \<open>
    val _ = TTest.check "tsub0: no route to the value goal before use_concept"
      (not (TTest.provable \<^context> "tq (twa H (tm.one tf.tm))"));
  \<close>
  use_concept K: "tm (tm.tsub0 tf.tm H)" by concept_fact
  ML_val \<open>
    val _ = TTest.check "tsub0: use_concept does not prove the value goal"
      (not (TTest.provable \<^context> "tq (twa H (tm.one tf.tm))"));
    val raw = \<^prop>\<open>tq (twa (tm.carrier (tm.tsub0 tf.tm H)) (tm.one (tm.tsub0 tf.tm H)))\<close>;
    val _ = TTest.check "tsub0: the form of the conclusion keeps both selectors"
      (Concept_Reasoner.form_prop (the (Concept_Reasoner.form_of_goal \<^context> raw)) aconv raw);
    val _ = TTest.check "tsub0: the unmarked rule does not acquire a local copy"
      (TTest.unnamed \<^context> "K.ti_plain" andalso
       not (TTest.contextual \<^context>
         "tq (twa (tm.carrier (tm.tsub0 tf.tm H)) (tm.one (tm.tsub0 tf.tm H)))") andalso
       not (TTest.contextual \<^context> "tq (twa H (tm.one tf.tm))"));
  \<close>
  show ?thesis ..
qed

text \<open>Fixing the parameter of an opaque instance in a proof does not unfold it.\<close>

concept_instance tpp: tm where carrier = "{0..n}"  mult = max  one = n for n :: nat by -

lemma True
proof -
  use_concept "tm (tpp 5)" by concept_fact
  ML_val \<open>
    val _ = TTest.check "tpp 5: no local copy on the selectors or their values"
      (not (TTest.is_site \<^context> "tpp") andalso
       not (TTest.contextual \<^context> "tq (twa (tm.carrier (tpp 5)) (tm.one (tpp 5)))") andalso
       not (TTest.contextual \<^context> "tq (twa {0..5::nat} 5)"));
  \<close>
  show ?thesis ..
qed

text \<open>The note of an unmarked intro rule is stored as stated. The rule in the intro
  table and the copy are in form, so the proof needs no new entry.\<close>

consts wrap :: "'a tm \<Rightarrow> 'a tq"  norm :: "'a tm \<Rightarrow> 'a tq"
lemma normalize [concept_import_simp]: "wrap M = norm M" sorry
lemma (in tm) raw_intro [concept_intro]: "tq (wrap \<S>)" sorry
lemmas made = tm.raw_intro[of_concept "tm (tpp 5)"]

ML \<open>
local
  val thy = \<^theory>;
  val note = Concept_Import.notes_of thy \<^const_name>\<open>tm\<close>
    |> filter (fn {rule, ...} => Thm.eq_thm_prop (rule, @{thm tm.raw_intro})) |> the_single;
  val raw = Thm.concl_of (#rule note);
  val formed = Concept_Reasoner.form_prop (the (Concept_Reasoner.form_of_goal \<^context> raw));
  val copy = Thm.concl_of @{thm made};
in
val _ = TTest.check "tpp 5: the form of the intro rule matches the copy, the note as stated does not"
  (not (#marked note) andalso not (Pattern.matches thy (raw, copy)) andalso
    Pattern.matches thy (formed, copy) andalso copy aconv \<^prop>\<open>tq (norm (tpp 5))\<close>);
val _ = TTest.check "tpp 5: the theory has the general rule in form, not this copy"
  (TTest.has_entry \<^context> "tm ?S \<Longrightarrow> tq (norm ?S)" andalso
    not (TTest.has_entry \<^context> "tq (norm (tpp 5))"));
end
\<close>

lemma True
proof -
  ML_val \<open>TTest.check "tpp 5: no exact entry before use_concept"
    (not (TTest.contextual \<^context> "tq (norm (tpp 5))"))\<close>
  use_concept "tm (tpp 5)" by concept_fact
  ML_val \<open>TTest.check "tpp 5: no exact entry after use_concept either"
    (not (TTest.contextual \<^context> "tq (norm (tpp 5))"))\<close>
  show ?thesis ..
qed

text \<open>marked, it is a site of its own, and no instance on its term is one.  The handler of
  concept_intro makes a copy there only of a rule marked concept_export, and declares it as it
  is written, also one that leaves a variable without value (33.1 of
  CONCEPT_DESIGN_B_REASONING.md): the structure of the block where the conclusion has only the
  subset\<close>

concept_instance (in tm) tsub: tm
  where carrier = H (transparent)  mult = "tm.mult \<S>" (transparent)  one = "tm.one \<S>" (transparent)
  if one_h: "tm.one \<S> \<in> H"
  for H :: "'a set"
  sorry

ML \<open>
val _ = TTest.check "tm.tsub: a site" (TTest.is_site \<^context> "tm.tsub");
val _ = TTest.check "tm.tsub: no instance on its term is a site"
  (not (TTest.is_site \<^context> "tm.tsub.tsub") andalso
    TTest.unnamed \<^context> "tm.tsub.tsub.tm_twice" andalso
    not (TTest.has \<^context> "tm.tsub" "tm.tsub (tm.tsub"));
val _ = TTest.check "tm.tsub: no copy of a concept_intro rule not marked"
  (not (TTest.has \<^context> "tm.tsub" "twa"));
val _ = TTest.check "tm.tsub: the marked one is held and declared"
  (TTest.has \<^context> "tm.tsub" "tq (twb ?H (tm.one ?S))" andalso
    TTest.has_entry \<^context> "concept (tm.tsub ?S ?H) \<Longrightarrow> tq (twb ?H (tm.one ?S))");
val _ = TTest.check "tm.tsub: the marked one that leaves the structure without value is held and declared"
  (TTest.has \<^context> "tm.tsub" "tq (twc ?H)" andalso
    TTest.has_entry \<^context> "concept (tm.tsub ?S ?H) \<Longrightarrow> tq (twc ?H)");
\<close>


text \<open>A nested instance with a source on a host with a source: only a marked introduction
  rule reaches the goal in simp's form at theory level.  A proof can ask for the other.\<close>

consts sc :: "'a tm \<Rightarrow> 'a tq"  sce :: "'a tm \<Rightarrow> 'a tq"
concept_instance (in tm) part: tm
  where carrier = H  mult = "tm.mult \<S>"  one = "tm.one \<S>"
  for H :: "'a set" sorry
concept_instance (in tg) sub: tg
  where tm = "tm.part (tg.tm \<S>) H"  inv = "tg.inv \<S>"
  for H :: "'a set"
  sorry
lemma (in tg) tc_plain [concept_intro]: "tq (sc (tg.tm \<S>))" sorry
lemma (in tg) tc_marked [concept_intro, concept_export]: "tq (sce (tg.tm \<S>))" sorry

ML \<open>
val _ = TTest.check "tg.sub: a site by its source, even with no marks"
  (TTest.is_site \<^context> "tg.sub");
val _ = TTest.check "theory: only the marked rule proves the goal on the nested source"
  (not (TTest.provable \<^context> "tq (sc (tm.part tf.tm H))") andalso
    TTest.provable \<^context> "tq (sce (tm.part tf.tm H))");
\<close>

lemma "tq (sc (tm.part tf.tm H))"
proof -
  use_concept "tg (tg.sub tf.tg H)" by concept_fact
  show ?thesis by concept_fact
qed

section \<open>The exclusion of a part given by a term (6.9) at an alias that is not marked\<close>

text \<open>tcm is a refinement of tm, of its type.  ztc gives its view tm by zt, which has no
  condition, in a clause that is not marked: the user's simp does not use that source, so the
  notes of tm are imported at ztc, where its rewrites need them; marked, they are not\<close>

concept 'a tcm = "'a tm"
  + assumes tc: "x \<in> carrier \<Longrightarrow> x \<in> carrier"

concept_instance zt: tm where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by -

concept_instance ztc: tcm where tm = zt
  rewrites e: "tdbl ztc x = 2 * x"
  sorry

concept_instance ztm: tcm where tm = zt (transparent)
  sorry

ML \<open>
val _ = TTest.check "ztc: a site by its rewrites, the notes of tm imported"
  (TTest.is_site \<^context> "ztc" andalso TTest.has \<^context> "ztc" "2 * tm.one ztc = tm.one ztc");
val _ = TTest.check "ztm: marked, the notes of tm are not imported"
  (TTest.unnamed \<^context> "ztm.tm_twice" andalso TTest.unnamed \<^context> "ztm.tm.tm_twice");
\<close>

text \<open>A member without a constant follows a source whose only trigger is rewrites.\<close>

concept_family twf
concept_instance twf: tm where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"
  rewrites "tdbl twf.tm x = 2 * x" sorry
concept_instance twf: tcm sorry

ML \<open>
val _ = TTest.check "twf: a member without a constant follows a site by rewrites alone"
  (TTest.is_site \<^context> "twf.tm" andalso TTest.is_site \<^context> "twf.tcm");
\<close>

text \<open>A parameterized source on a family member. The schematic copy still has the view
  of the parameter. The specialized instance needs its own copy on tf.tm.\<close>

concept_instance param: tm
  where carrier = "tm.carrier (tg.tm G)" (transparent)
    mult = "tm.mult (tg.tm G)" (transparent)  one = "tm.one (tg.tm G)" (transparent)
  for G :: "'a tg" sorry
concept_instance applied: tg where tm = "param tf.tg"  inv = "uminus" sorry

ML \<open>
val _ = TTest.check "applied: a parameterized source is not excluded"
  (TTest.fact \<^context> "applied.tm_r_one" "tm.mult tf.tm ?x (tm.one tf.tm) = ?x");
\<close>

section \<open>Only retained equations of rewrites count\<close>

text \<open>An unrelated fact named x.rewrites neither opens a site nor gives a marked rule
  a name. Anonymous equations count; redundant equations do not.\<close>

local_setup \<open>Local_Theory.note
  ((Binding.qualify true "static" (Binding.name "rewrites"), []), @{thms TrueI}) #> #2\<close>
concept_instance static: tm where carrier = "UNIV :: int set"  mult = "(+)"  one = "0" by -

concept_instance redundant: tm where carrier = "UNIV :: int set"  mult = "(+)"  one = "0"
  rewrites "tdbl redundant x = tdbl redundant x" by -

ML \<open>
local
  val ctxt = \<^context>;
  val thy = \<^theory>;
  fun opaque x = not (Concept_Type.rewritten_by_simp thy (Sign.intern_const thy x)) andalso
    not (TTest.is_site ctxt x);
in
val _ = TTest.check "static: an unrelated fact named rewrites does not open a site"
  (Thm.eq_thm_prop (@{thm static.rewrites}, @{thm TrueI}) andalso
    opaque "static" andalso TTest.unnamed ctxt "static.tm_twice");
val _ = TTest.check "redundant: all the equations were ignored"
  (opaque "redundant" andalso TTest.unnamed ctxt "redundant.rewrites" andalso
    TTest.unnamed ctxt "redundant.tm_twice");
val _ = TTest.check "twf.tm: a retained anonymous equation opens a site"
  (not (Concept_Type.rewritten_by_simp thy \<^const_name>\<open>twf.tm\<close>) andalso
    can (Proof_Context.get_thm ctxt) "twf.tm.rewrites" andalso TTest.is_site ctxt "twf.tm");
end
val _ = TTest.finish ();
\<close>

end
