(*Copies made on demand for Sledgehammer, and what is remembered of them
  (concept_import_trigger.ML, concept_import_cache.ML): which rules are offered to MePo for a goal
  and in which order; that the theorem of a candidate is the one that its name gives; which uses
  are recorded; when a copy that was made is taken again.  Every proof of the test world is sorry;
  each check is an assertion, which fails the build*)
theory Dynamic_Import_Test
  imports Concept.Concept
begin

declare [[ML_print_depth = 0]]

consts good :: "'a \<Rightarrow> bool"

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

lemma (in monoid) l_one: "monoid.mult \<S> (monoid.one \<S>) x = x"
  sorry
lemma (in monoid) r_one: "x \<in> monoid.carrier \<S> \<Longrightarrow> monoid.mult \<S> x (monoid.one \<S>) = x"
  sorry
lemma (in monoid) good_mult: "good x \<Longrightarrow> good (monoid.mult \<S> x x)"
  sorry
lemma (in monoid) closed:
  "x \<in> monoid.carrier \<S> \<Longrightarrow> y \<in> monoid.carrier \<S> \<Longrightarrow>
    monoid.mult \<S> x y \<in> monoid.carrier \<S>"
  sorry
lemma (in monoid) named_one [simp]: "monoid.mult \<S> x x = monoid.one \<S>"
  sorry
text \<open>it reads no value\<close>
lemma (in monoid) plain: "good \<S> \<Longrightarrow> good (0::nat)"
  sorry

text \<open>a part on a subset\<close>

concept_instance (in monoid) sub: monoid
  where carrier = H (transparent)  mult = "monoid.mult \<S>" (transparent)
    one = "monoid.one \<S>" (transparent)
  if h: "H \<subseteq> monoid.carrier \<S>"
  for H :: "'a set"
  sorry

text \<open>at an instance without parameters, at one with a number as parameter, at one with a number
  and a condition, and at one at every type\<close>

definition f :: "int \<Rightarrow> int \<Rightarrow> int" where "f x y = x + y + 1"
definition e :: int where "e = -1"
definition g :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "g n x y = (x + y) mod n"
definition app :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where "app xs ys = xs @ ys"
definition h :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "h n x y = (x + y) mod n"

concept_instance zf: monoid
  where carrier = UNIV (transparent)  mult = f (transparent)  one = e (transparent)
  sorry

concept_instance md: monoid
  where carrier = "{0..<n}" (transparent)  mult = "g n" (transparent)  one = "0" (transparent)
  for n :: nat
  sorry

concept_instance cnd: monoid
  where carrier = "{..<n}" (transparent)  mult = "h n" (transparent)  one = "0" (transparent)
  if pos: "0 < n"
  for n :: nat
  sorry

concept_instance lst: monoid
  where carrier = "UNIV :: 'a list set" (transparent)  mult = app (transparent)
    one = "[]" (transparent)
  sorry

ML \<open>
fun check name b = if b then () else error ("Failed check: " ^ name);

(*the candidates for a goal, the pool being the rules and the facts of the proof, all marked Local,
  as auto_sledgehammer marks them; each with the name of its rule and the rest of its name*)
fun pool rules facts : Sledgehammer_Fact.lazy_fact list =
  rules @ facts |> map (fn th =>
    ((fn () => Thm_Name.print (Thm.get_name_hint th),
      (ATP_Problem_Generate.Local, ATP_Problem_Generate.General)), th));

val rules =
  @{thms monoid.l_one monoid.r_one monoid.good_mult monoid.closed monoid.named_one monoid.plain
    zf.named_one};

fun candidates ctxt facts goal =
  Concept_Import_Trigger.candidates ctxt (map (Syntax.read_prop ctxt) goal) (pool rules facts);
fun names ctxt facts goal = map (fn {name, ...} => name ()) (candidates ctxt facts goal);

(*out of sight, as it is no use of the rule*)
val thms_of_name = Sledgehammer_Util.thms_of_name o Context_Position.set_visible false;

(*the theorem that a candidate hands over is the one that its name gives; what it states up to
  then says the same*)
fun agrees ctxt ({name, thm, prop, ...}: Sledgehammer_MePo.candidate) =
  let
    val th = Lazy.force thm;
    val [named] = thms_of_name ctxt (name ());
    val thy = Proof_Context.theory_of ctxt;
  in
    Pattern.equiv thy (apply2 Thm.prop_of (th, named)) andalso
    eq_set (op aconv) (apply2 Thm.hyps_of (th, named)) andalso
    Pattern.equiv thy (Envir.beta_eta_contract (Thm.prop_of th), Envir.beta_eta_contract prop)
  end;
fun has name = exists (String.isPrefix name);

(*the rules offered for a goal, each with its structure term, in the order in which they are
  offered*)
fun offered ctxt facts goal =
  names ctxt facts goal |> map (fn name =>
    let
      val SOME (rule, place) =
        first_field "[of_concept \"" name |> Option.map (apsnd (unsuffix "\"]"))
    in
      (Long_Name.base_name rule, perhaps (try (unprefix "Dynamic_Import_Test.monoid ")) place)
    end);
fun check_offered name ctxt facts goal expected =
  let val found = offered ctxt facts goal in
    if found = expected andalso forall (agrees ctxt) (candidates ctxt facts goal) then ()
    else error ("Failed check: " ^ name ^ ": " ^
      commas (map (fn (rule, place) => rule ^ " at " ^ place) found))
  end;

val _ = Concept_Import_Cache.reset ();
\<close>


section \<open>What is offered\<close>

text \<open>first what applies to the goal, then the shorter; not \<open>closed\<close>, which is True at \<open>zf\<close>, nor
  \<open>named_one\<close>, whose copy has a name there, nor \<open>plain\<close>, which says nothing new\<close>

ML \<open>
val thy0 = \<^theory>;
val _ = check_offered "at zf" \<^context> [] ["f x e = y"]
  [("l_one", "zf"), ("r_one", "zf"), ("good_mult", "zf")];
val _ = check_offered "what applies comes first" \<^context> [] ["good (f 3 e)"]
  [("r_one", "zf"), ("good_mult", "zf"), ("l_one", "zf")];
val _ = check_offered "nothing of a structure in the goal" \<^context> [] ["x = (y::int)"] [];
\<close>

text \<open>the set \<open>{0..<5}\<close> is not in the goal, so no rule that reads it; \<open>named_one\<close> has a name
  at \<open>md\<close>, a site from its declaration\<close>

ML \<open>
val _ = check_offered "at md 5" \<^context> [] ["g 5 x 0 = y"]
  [("l_one", "(md 5)"), ("good_mult", "(md 5)")];
val _ = check_offered "at md 5 with its carrier" \<^context> [] ["g 5 x 0 \<in> {0..<5}"]
  [("l_one", "(md 5)"), ("r_one", "(md 5)"), ("closed", "(md 5)"), ("good_mult", "(md 5)")];
val _ = check "two types of one instance"
  (forall (fn T =>
      let val cs = candidates \<^context> [] ["app [] xs = (ys :: " ^ T ^ " list)"]
      in length cs = 3 andalso forall (agrees \<^context>) cs end) ["nat", "int", "'a"]);
\<close>

text \<open>at most 256 candidates, the first of the order: here the rules are given a hundred times, so
  \<open>good_mult\<close>, the last at \<open>md 5\<close> with its carrier, is left out\<close>

ML \<open>
val _ =
  let
    val goal = map (Syntax.read_prop \<^context>) ["g 5 x 0 \<in> {0..<5}"];
    val once = Concept_Import_Trigger.candidates \<^context> goal (pool rules []);
    val cs =
      Concept_Import_Trigger.candidates \<^context> goal (pool (flat (replicate 100 rules)) []);
  in
    check "at most 256 candidates, the first of the order"
      (length once * 100 > 256 andalso
        map (fn c : Sledgehammer_MePo.candidate => #order (the (#apart c))) cs = (0 upto 255)
        andalso
        not (has "Dynamic_Import_Test.monoid.good_mult"
          (map (fn {name, ...} : Sledgehammer_MePo.candidate => name ()) cs)))
  end;
\<close>

text \<open>in a proof with use_concept K: at \<open>md 6\<close>, a site without a premise, the copies have the
  names of the site, \<open>K\<close> names none of them, and what is offered is what the theory gives.  At a
  number at which no check before has made a copy\<close>

ML \<open>
fun facts_of_proof ctxt =
  Facts.dest_static false [Global_Theory.facts_of (Proof_Context.theory_of ctxt)]
    (Proof_Context.facts_of ctxt) |> maps #2;
\<close>

lemma True
proof -
  use_concept K: "monoid (md 6)" by concept_fact
  ML_val \<open>
    val _ = check_offered "use_concept with a name" \<^context> (facts_of_proof \<^context>)
        ["g 6 x 0 \<in> {0..<6}"]
      [("l_one", "(md 6)"), ("r_one", "(md 6)"), ("closed", "(md 6)"), ("good_mult", "(md 6)")];
  \<close>
  show ?thesis ..
qed

text \<open>at \<open>cnd 6\<close>, a site with a premise, the concept fact has no name of the site, so the theory
  gives \<open>named_one\<close>; with use_concept K: not the rule whose copy \<open>K\<close> has named; without a name
  all\<close>

ML \<open>
val _ = check_offered "at cnd 6" \<^context> [] ["h 6 x 0 \<in> {..<6}"]
  [("l_one", "(cnd 6)"), ("named_one", "(cnd 6)"), ("r_one", "(cnd 6)"), ("closed", "(cnd 6)"),
   ("good_mult", "(cnd 6)")];
\<close>

lemma True
proof -
  use_concept K: "monoid (cnd 6)" by concept_fact
  ML_val \<open>
    val _ = check_offered "use_concept with a name, at cnd 6" \<^context>
        (facts_of_proof \<^context>) ["h 6 x 0 \<in> {..<6}"]
      [("l_one", "(cnd 6)"), ("r_one", "(cnd 6)"), ("closed", "(cnd 6)"), ("good_mult", "(cnd 6)")];
  \<close>
  show ?thesis ..
qed

lemma True
proof -
  use_concept "monoid (cnd 6)" by concept_fact
  ML_val \<open>
    val _ = check_offered "use_concept without a name, at cnd 6" \<^context>
        (facts_of_proof \<^context>) ["h 6 x 0 \<in> {..<6}"]
      [("l_one", "(cnd 6)"), ("named_one", "(cnd 6)"), ("r_one", "(cnd 6)"), ("closed", "(cnd 6)"),
       ("good_mult", "(cnd 6)")];
  \<close>
  show ?thesis ..
qed

text \<open>a parameter of the subgoal, as Sledgehammer hands it over\<close>

ML \<open>
val _ =
  let
    val ctxt = \<^context>;
    val goal = Goal.init \<^cprop>\<open>\<And>n x. g n 0 (g n 0 x) = x\<close>;
    val (_, hyp_ts, concl_t) = ATP_Util.strip_subgoal goal 1 ctxt;
    val cs = Concept_Import_Trigger.candidates ctxt (concl_t :: hyp_ts) (pool rules []);
    val SOME {name, ...} =
      cs |> find_first (fn {name, ...} => String.isSubstring "l_one" (name ()));
    val ths = thms_of_name ctxt (name ());
  in
    check "a parameter of the subgoal"
      (forall (agrees ctxt) cs andalso
        is_some (SINGLE (ALLGOALS (simp_tac (Simplifier.add_simps ths ctxt))) goal))
  end;
\<close>

text \<open>a structure that a fact of the proof gives: also rules that read a value which the goal does
  not have; not those that say there what they say of \<open>M\<close>\<close>

lemma
  fixes M :: "'a monoid" and H :: "'a set"
  assumes [extract_concepts]: "monoid M" and sub [extract_concepts]: "monoid (monoid.sub M H)"
  shows True
proof -
  ML_val \<open>
    val _ = check_offered "of the proof" \<^context> @{thms sub} ["good (monoid.mult M x x)"]
      [("r_one", "(sub\<^bsub>M\<^esub> H)"), ("closed", "(sub\<^bsub>M\<^esub> H)")];
  \<close>
  ML_val \<open>
    val _ = check_offered "of the proof, what its carrier is" \<^context> @{thms sub}
        ["monoid.mult M x y \<in> H"]
      [("r_one", "(sub\<^bsub>M\<^esub> H)"), ("closed", "(sub\<^bsub>M\<^esub> H)")];
  \<close>
  ML_val \<open>
    val _ = check "of the proof: no copy for a tool of what the rule says of M"
      (is_none (Concept_Import_Trigger.copy_at \<^context>
        {rule = @{thm monoid.l_one}, concept_fact = \<^prop>\<open>monoid (monoid.sub M H)\<close>}));
  \<close>
  show ?thesis ..
qed

text \<open>at a structure on \<open>zf\<close> also: \<open>named_one\<close> states there what its copy with a name at
  \<open>zf\<close> states\<close>

lemma
  fixes H :: "int set"
  assumes sub [extract_concepts]: "monoid (monoid.sub zf H)"
  shows True
proof -
  ML_val \<open>
    val _ = check_offered "on zf" \<^context> @{thms sub} ["f x e \<in> H"]
      [("l_one", "(sub\<^bsub>zf\<^esub> H)"), ("l_one", "zf"), ("r_one", "zf"),
       ("r_one", "(sub\<^bsub>zf\<^esub> H)"), ("closed", "(sub\<^bsub>zf\<^esub> H)"),
       ("good_mult", "(sub\<^bsub>zf\<^esub> H)"), ("good_mult", "zf")];
  \<close>
  show ?thesis ..
qed


section \<open>Uses\<close>

ML \<open>
fun place s name : Concept_Import_Cache.place =
  {rule = ("Dynamic_Import_Test.monoid." ^ name, 0), concept = "Dynamic_Import_Test.monoid",
   term = s};
fun used s name = Concept_Import_Cache.is_used \<^context> (place s name);
val _ = check "nothing recorded by what was offered and made"
  (not (exists (used \<^term>\<open>zf\<close>) ["l_one", "r_one", "good_mult", "named_one"]));
\<close>

text \<open>a use at \<open>md 5\<close> counts at \<open>md 7\<close>, where \<open>closed\<close> reads a set that the goal does not have\<close>

lemma "x < 5 \<Longrightarrow> g 5 x x < 5"
  using monoid.closed[of_concept "monoid (md 5)", of x x] by simp

ML \<open>
val _ = check "used" (used \<^term>\<open>md 5\<close> "closed" andalso used \<^term>\<open>md 7\<close> "closed" andalso
  not (used \<^term>\<open>zf\<close> "closed") andalso not (used \<^term>\<open>md 5\<close> "l_one"));
val _ = check_offered "used before" \<^context> [] ["g 7 x 0 = y"]
  [("l_one", "(md 7)"), ("closed", "(md 7)"), ("good_mult", "(md 7)")];
\<close>

text \<open>also where the concept fact is written with a quantifier\<close>

lemma "good x \<Longrightarrow> good (g 7 x x)"
  by (rule monoid.good_mult[of_concept "\<And>n. monoid (md n)"])

ML \<open>val _ = check "used, with a quantifier" (used \<^term>\<open>md 5\<close> "good_mult")\<close>

text \<open>not recorded: a copy that has a name, one that says nothing new, one at a variable, one that
  is made out of sight, and any where the cache is off\<close>

lemma "good zf \<Longrightarrow> f x x = e \<and> good (0::nat)"
  using monoid.named_one[of_concept "monoid zf"] monoid.plain[of_concept "monoid zf"] by simp

consts cm :: "int monoid"

lemma cm_one [concept_import_simp]: "monoid.one cm = e"
  sorry

lemma
  assumes a [extract_concepts]: "monoid cm"
  shows True
proof -
  note copy = monoid.l_one[of_concept "monoid cm"]
  ML_val \<open>
    val _ = check "not recorded at a variable, though the copy says something new"
      (Concept_Import.says_something_new \<^context>
          {general = @{thm monoid.l_one}, copy = @{thm copy}, fact = @{thm a}}
        andalso not (used \<^term>\<open>cm\<close> "l_one"));
  \<close>
  show ?thesis ..
qed

ML \<open>
val _ =
  thms_of_name \<^context>
    "monoid.l_one[of_concept \"monoid zf\"]";
val _ =
  Sledgehammer_Util.thms_of_name (Config.put Concept_Import_Cache.enabled false \<^context>)
    "monoid.l_one[of_concept \"monoid zf\"]";
val _ = check "not recorded" (not (exists (used \<^term>\<open>zf\<close>) ["named_one", "plain", "l_one"]));
\<close>

text \<open>nor a rule that has lost its name before\<close>

lemma "f e 3 = 3"
  using monoid.l_one[where x = "3::int", of_concept "monoid zf"] by simp

ML \<open>val _ = check "not recorded without the name" (not (used \<^term>\<open>zf\<close> "l_one"))\<close>

text \<open>in an argument of a method\<close>

lemma "f e e = e"
  by (simp add: monoid.l_one[of_concept "monoid zf", of e] del: zf.named_one)

ML \<open>
val _ = check "in an argument of a method" (used \<^term>\<open>zf\<close> "l_one");
val _ = check "off: nothing is read"
  (not (Concept_Import_Cache.is_used (Config.put Concept_Import_Cache.enabled false \<^context>)
    (place \<^term>\<open>zf\<close> "l_one")));
\<close>

text \<open>by xOF, also where another premise is filled, with which the rule loses its name\<close>

ML \<open>val _ = Concept_Import_Cache.reset ()\<close>

lemma
  assumes a: "x \<in> monoid.carrier (md 9)"
  shows True
proof -
  note monoid.l_one[xOF [[concept_fact "monoid (md 9)"]]]
    and monoid.closed[xOF [[concept_fact "monoid (md 9)"]] a]
  show ?thesis ..
qed

ML \<open>
val _ = check "by xOF" (used \<^term>\<open>md 5\<close> "l_one" andalso used \<^term>\<open>md 5\<close> "closed");
\<close>

ML \<open>
fun number k = {rule = ("many", k), concept = "Dynamic_Import_Test.monoid", term = \<^term>\<open>zf\<close>};
val _ = List.app (Concept_Import_Cache.record_use \<^context> o number) (1 upto 1024);
val _ = Concept_Import_Cache.record_use \<^context> (number 1);
val _ = Concept_Import_Cache.record_use \<^context> (number 1025);
val _ = check "what was not used for longest is forgotten"
  (map (Concept_Import_Cache.is_used \<^context> o number) [1, 2, 3, 1025] =
    [true, false, true, true] andalso not (used \<^term>\<open>zf\<close> "l_one"));
val _ = Concept_Import_Cache.reset ();
\<close>


section \<open>Copies that were made\<close>

ML \<open>
fun rule_named ctxt name =
  Global_Theory.get_thm (Proof_Context.theory_of ctxt) ("Dynamic_Import_Test.monoid." ^ name);
fun made ctxt s name = Concept_Import_Cache.copy_made ctxt (place s name) (rule_named ctxt name);
fun force_all ctxt facts goal =
  candidates ctxt facts goal |> List.app (ignore o Lazy.force o #thm);
fun says ctxt s name t =
  (case made ctxt s name of
    SOME (SOME th) => Pattern.equiv (Proof_Context.theory_of ctxt) (Thm.prop_of th, t)
  | _ => false);

val _ = force_all \<^context> [] ["g 5 x 0 = y"];
val _ = check "the copy at md 5, and none at md 7"
  (says \<^context> \<^term>\<open>md 5\<close> "l_one" (Thm.prop_of @{thm monoid.l_one[of_concept "monoid (md 5)"]})
    andalso is_none (made \<^context> \<^term>\<open>md 7\<close> "l_one") andalso
    is_none (made \<^context> \<^term>\<open>md 5\<close> "closed"));
val _ = check_offered "offered again" \<^context> [] ["g 5 x 0 = y"]
  [("l_one", "(md 5)"), ("good_mult", "(md 5)")];
val _ = check "not in a theory from before it"
  (is_none (made (Proof_Context.init_global thy0) \<^term>\<open>md 5\<close> "l_one"));
\<close>

text \<open>a copy is taken again only for a rule that states what the rule that it was made of states:
  not for a fact with the name of \<open>r_one\<close> and the statement of \<open>l_one\<close>, which the pool gives
  as \<open>l_one\<close>\<close>

ML \<open>
val _ =
  let
    val ctxt = \<^context>;
    val _ = force_all ctxt [] ["g 5 x 0 \<in> {0..<5}"];
    val other = Thm.put_name_hint (Thm.get_name_hint @{thm monoid.r_one}) @{thm monoid.l_one};
    val cs =
      Concept_Import_Trigger.candidates ctxt [Syntax.read_prop ctxt "g 5 x 0 = y"]
        [((fn () => Thm_Name.print (Thm.get_name_hint @{thm monoid.l_one}),
            (ATP_Problem_Generate.Local, ATP_Problem_Generate.General)), other)];
  in
    check "the copy of r_one at md 5"
      (case made ctxt \<^term>\<open>md 5\<close> "r_one" of SOME (SOME _) => true | _ => false);
    check "not taken for another statement"
      (is_none (Concept_Import_Cache.copy_made ctxt (place \<^term>\<open>md 5\<close> "r_one") other) andalso
        length cs = 1 andalso forall (agrees ctxt) cs)
  end;
\<close>

text \<open>a copy that says nothing new is not offered again on that structure, only there; it is offered
  once, as the estimate does not follow a rule with a premise, and again where the cache is off\<close>

lemma good_5 [concept_import_simp]: "n = 5 \<Longrightarrow> good (g n x x)"
  sorry

ML \<open>
val _ = force_all \<^context> [] ["g 5 x 0 = y"];
val _ = check "the copy at md 5 says nothing new"
  (case made \<^context> \<^term>\<open>md 5\<close> "good_mult" of SOME NONE => true | _ => false);
val _ = check_offered "refused at md 5" \<^context> [] ["g 5 x 0 = y"] [("l_one", "(md 5)")];
val _ = check "off: a refusal is not read"
  (offered (Config.put Concept_Import_Cache.enabled false \<^context>) [] ["g 5 x 0 = y"] =
    [("l_one", "(md 5)"), ("good_mult", "(md 5)")]);
val _ = check_offered "not at md 7" \<^context> [] ["g 7 x 0 = y"]
  [("l_one", "(md 7)"), ("good_mult", "(md 7)")];
\<close>

text \<open>nothing is kept of a structure with a variable\<close>

lemma
  fixes H :: "int set"
  assumes sub [extract_concepts]: "monoid (monoid.sub zf H)"
  shows True
proof -
  ML_val \<open>
    val _ = force_all \<^context> @{thms sub} ["f x e \<in> H"];
    val _ = check "a structure with a variable"
      (is_none (made \<^context> \<^term>\<open>monoid.sub zf H\<close> "closed") andalso
        is_some (made \<^context> \<^term>\<open>zf\<close> "l_one"));
  \<close>
  show ?thesis ..
qed

text \<open>what was made stands in a later theory with the same selector Simpset\<close>

ML \<open>
val _ = check "in a later theory"
  (says \<^context> \<^term>\<open>zf\<close> "l_one" (Logic.varify_global \<^prop>\<open>f e x = x\<close>) andalso
    (case made \<^context> \<^term>\<open>md 5\<close> "good_mult" of SOME NONE => true | _ => false));
val _ = check_offered "still refused at md 5" \<^context> [] ["g 5 x 0 = y"] [("l_one", "(md 5)")];
\<close>

text \<open>a rule added to the selector Simpset changes what copies say\<close>

lemma e_int [concept_import_simp]: "e = -1"
  by (simp add: e_def)

ML \<open>
val _ = check "another selector Simpset"
  (is_none (made \<^context> \<^term>\<open>zf\<close> "l_one") andalso
    is_none (made \<^context> \<^term>\<open>md 5\<close> "good_mult"));
val _ = force_all \<^context> [] ["f x e = y"];
val _ = check "made again"
  (says \<^context> \<^term>\<open>zf\<close> "l_one" (Logic.varify_global \<^prop>\<open>f (-1) x = x\<close>));
\<close>

text \<open>with the cache off a call neither fills it nor reads the uses: \<open>closed\<close>, used at \<open>md 7\<close>,
  is not offered\<close>

ML \<open>
val _ =
  let
    val ctxt = \<^context>;
    val off = Config.put Concept_Import_Cache.enabled false ctxt;
    val goal = ["g 7 x 0 = y"];
    val _ = Concept_Import_Cache.reset ();
    val unused = offered ctxt [] goal;
    val _ = force_all off [] goal;
    val _ = Concept_Import_Cache.record_use ctxt (place \<^term>\<open>md 7\<close> "closed");
  in
    check "off: nothing is made"
      (not (null unused) andalso
        forall (fn (name, _) => is_none (made ctxt \<^term>\<open>md 7\<close> name)) unused);
    check "off: a use does not change the order"
      (offered off [] goal = unused andalso offered ctxt [] goal <> unused)
  end;
\<close>


section \<open>The copy for a tool that shows it\<close>

ML \<open>
fun copy ctxt rule fact =
  Concept_Import_Trigger.copy_at ctxt {rule = rule, concept_fact = Syntax.read_prop ctxt fact};
fun cited ctxt {copy, name, attribute} =
  let
    val name' =
      Thm_Name.print name ^ (case attribute of SOME a => "[" ^ a ^ "]" | NONE => "");
    val [th] = thms_of_name ctxt name';
  in Pattern.equiv (Proof_Context.theory_of ctxt) (Thm.prop_of copy, Thm.prop_of th) end;

val _ = check "a copy with a name"
  (case copy \<^context> @{thm monoid.named_one} "monoid zf" of
    SOME (c as {name, attribute = NONE, ...}) =>
      #1 name = "Dynamic_Import_Test.zf.monoid.named_one" andalso cited \<^context> c
  | _ => false);
val _ = check "by the attribute"
  (case copy \<^context> @{thm monoid.l_one} "monoid zf" of
    SOME (c as {name, attribute = SOME _, ...}) =>
      #1 name = "Dynamic_Import_Test.monoid.l_one" andalso cited \<^context> c
  | _ => false);
val _ = check "with a parameter"
  (case copy \<^context> @{thm monoid.l_one} "\<And>n. monoid (md n)" of
    SOME (c as {copy, ...}) =>
      cited \<^context> c andalso
        Pattern.equiv \<^theory>
          (Thm.prop_of copy, Logic.varify_global \<^prop>\<open>g n 0 x = x\<close>)
  | NONE => false);
val _ = check "nothing new" (is_none (copy \<^context> @{thm monoid.plain} "monoid zf"));
val _ = check "not recorded as uses" (not (exists (used \<^term>\<open>zf\<close>) ["l_one", "named_one"]));
\<close>


section \<open>Through MePo\<close>

ML \<open>
val _ =
  let
    val ctxt = \<^context>;
    val params = Sledgehammer_Commands.default_params \<^theory> [];
    val facts =
      Sledgehammer_Fact.nearly_all_facts_of_context ctxt false Sledgehammer_Fact.no_fact_override
        [] [] \<^prop>\<open>g 5 x 0 = y\<close>;
    val res =
      Sledgehammer_MePo.mepo_suggested_facts ctxt params 64 NONE [] \<^prop>\<open>g 5 x 0 = y\<close> facts
      |> map (#1 o #1);
  in
    check "a candidate among the facts of MePo"
      (exists (String.isSubstring "l_one[of_concept") res andalso
        not (exists (String.isSubstring "named_one[of_concept") res) andalso length res <= 64)
  end;
\<close>


section \<open>The second call\<close>

text \<open>A rule stated with an abstraction that contracts: its copy keeps the abstraction, the estimate
  does not.  The cached copy is offered at the second call as the estimate was at the first, so
  that two calls in a row give the same list.  At a number at which no check before has made a
  copy\<close>

lemma (in monoid) image_mult:
  "x \<in> monoid.carrier \<S> \<Longrightarrow> (\<lambda>y. monoid.mult \<S> x y) ` monoid.carrier \<S> \<subseteq> monoid.carrier \<S>"
  sorry

ML \<open>
val _ =
  let
    val ctxt = \<^context>;
    val goal = \<^prop>\<open>g 8 a ` {0..<8} \<subseteq> {0..<8}\<close>;
    val params = Sledgehammer_Commands.default_params \<^theory> [];
    val facts =
      Sledgehammer_Fact.nearly_all_facts_of_context ctxt false Sledgehammer_Fact.no_fact_override
        [] [] goal;
    fun image_mult () =
      Concept_Import_Trigger.candidates ctxt [goal] facts
      |> filter (fn {name, ...} => String.isSubstring "image_mult[of_concept" (name ()));
    fun mepo () =
      Sledgehammer_MePo.mepo_suggested_facts ctxt params 64 NONE [] goal facts |> map (#1 o #1);
    val norm = Sledgehammer_Fact.normalize_vars;
    val _ = Concept_Import_Cache.reset ();
    val first = (image_mult (), mepo ());
    val copy = made ctxt \<^term>\<open>md 8\<close> "image_mult";
    val second = (image_mult (), mepo ());
    val _ = Concept_Import_Cache.reset ();
  in
    check "the copy at md 8 was taken and made, with an abstraction that contracts"
      (exists (String.isSubstring "image_mult[of_concept") (#2 first) andalso
        (case copy of
          SOME (SOME th) => not (Envir.beta_eta_contract (Thm.prop_of th) aconv Thm.prop_of th)
        | _ => false));
    check "at the second call the copy is offered as it was estimated"
      (case (#1 first, #1 second) of
        ([c1], [c2]) => norm (#prop c1) aconv norm (#prop c2)
      | _ => false);
    check "two calls give the same list" (#2 first = #2 second)
  end;
\<close>


section \<open>A copy that says what the rule says on another structure term\<close>

text \<open>At an instance in a concept whose fields are those of the host, and at a global instance on
  the fields of another, which do not unfold, the copy of a rule of \<open>dcm\<close> says what the rule
  says on the host, where \<open>dcm\<close> does not hold: it is changed (3.2 of CONCEPT_DESIGN_E_IMPORT.md),
  so there is an estimate.  At the instance with another carrier it is changed anyway\<close>

concept 'a dm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
consts dU :: "'a dm \<Rightarrow> 'a set"
concept 'a dcm = "'a dm"
  + assumes dcm_comm: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y = mult y x"
lemma (in dcm) d_cancel [simp]:
  "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> z \<in> carrier \<Longrightarrow> mult y x = mult z x \<longleftrightarrow> y = z"
  sorry

concept_instance (in dm) dcen: dcm
  where carrier = carrier (transparent)  mult = mult (transparent)  one = one (transparent)
  sorry
concept_instance (in dm) dcenU: dcm
  where carrier = "dU \<S>" (transparent)  mult = mult (transparent)  one = one (transparent)
  sorry

typedecl dtk
consts dkc :: "dtk set"  dkm :: "dtk \<Rightarrow> dtk \<Rightarrow> dtk"  dk1 :: dtk
concept_instance dg1: dm where carrier = dkc  mult = dkm  one = dk1
  sorry
concept_instance dg2: dcm
  where carrier = "dm.carrier dg1" (transparent)  mult = "dm.mult dg1" (transparent)
    one = "dm.one dg1" (transparent)
  sorry

ML \<open>
val d_cancel = @{thm dcm.d_cancel};
fun d_estimates ctxt facts goal =
  let val goal' = map (Syntax.read_prop ctxt) goal in
    Concept_Match.matches ctxt
      {goal = goal', structures = Concept_Match.structures ctxt {goal = goal', facts = facts}}
      d_cancel
    |> map (fn {part, estimate, ...} => (part, Option.map #prop (Lazy.force estimate)))
  end;
\<close>

lemma
  fixes S :: "'a dm"
  assumes a: "concept (dm.dcen S)" and b: "concept (dm.dcenU S)"
  shows True
proof -
  note c [extract_concepts] = dm.dcen.of_concept[OF a]
  note d [extract_concepts] = dm.dcenU.of_concept[OF b]
  ML_val \<open>
    val ctxt = \<^context>;
    val goal = ["dm.mult S y x = dm.mult S z x \<longleftrightarrow> y = z"];
    val estimates = d_estimates ctxt @{thms c d} goal;
    fun estimate t = the (AList.lookup (op aconv) estimates (Syntax.read_term ctxt t));
    val _ = check "an estimate at dm.dcen S, where the copy says what the rule says on S"
      (case estimate "dm.dcen S" of
        SOME prop =>
          Pattern.equiv \<^theory> (prop, Thm.prop_of @{thm dcm.d_cancel[of_concept "dcm (dm.dcen S)"]})
      | NONE => false);
    val _ = check "an estimate at dm.dcenU S, whose carrier is another"
      (is_some (estimate "dm.dcenU S"));
    val _ = check_offered "offered at both" ctxt (d_cancel :: @{thms c d}) goal
      [("d_cancel", "dcm dcen\<^bsub>S\<^esub>"), ("d_cancel", "dcm dcenU\<^bsub>S\<^esub>")];
  \<close>
  show ?thesis ..
qed

text \<open>at \<open>dg2\<close> the site's copy has a name, so the trigger does not offer it, though there is an
  estimate\<close>

lemma
  assumes a [extract_concepts]: "dcm dg2"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val goal = ["x \<in> dm.carrier dg2 \<Longrightarrow> dm.mult dg1 y x = dm.mult dg1 z x \<longleftrightarrow> y = z"];
    val _ = check "dg2: the copy has a name"
      (is_some (Concept_Import.name_of_copy \<^theory> d_cancel \<^prop>\<open>dcm dg2\<close>));
    val _ = check "dg2: an estimate"
      (AList.lookup (op aconv) (d_estimates ctxt @{thms a} goal) \<^term>\<open>dg2\<close>
        |> Option.join |> is_some);
    val _ = check_offered "dg2: not offered, nor at dg1" ctxt (d_cancel :: @{thms a}) goal [];
  \<close>
  show ?thesis ..
qed

text \<open>at \<open>dm.dcen dg1\<close>, which no site names, the copy that the first call makes is kept, so the
  next call offers it too; the concept fact is proved, not assumed, as a copy with a hypothesis is
  not kept\<close>

lemma True
proof -
  have a [extract_concepts]: "dcm (dm.dcen dg1)" by concept_fact
  ML_val \<open>
    val _ = Concept_Import_Cache.reset ();
    val goal = ["dm.mult dg1 y x = dm.mult dg1 z x \<longleftrightarrow> y = z"];
    val _ = check_offered "dm.dcen dg1: offered" \<^context> (d_cancel :: @{thms a}) goal
      [("d_cancel", "dcm dcen\<^bsub>dg1\<^esub>")];
    val _ = check "dm.dcen dg1: the copy made is kept"
      (case
        Concept_Import_Cache.copy_made \<^context>
          {rule = ("Dynamic_Import_Test.dcm.d_cancel", 0), concept = "Dynamic_Import_Test.dcm",
           term = Concept_Type.selector_form \<^context> \<^term>\<open>dm.dcen dg1\<close>} d_cancel
       of
        SOME (SOME _) => true
      | _ => false);
    val _ = check_offered "dm.dcen dg1: offered again, by the copy kept" \<^context>
      (d_cancel :: @{thms a}) goal [("d_cancel", "dcm dcen\<^bsub>dg1\<^esub>")];
  \<close>
  show ?thesis ..
qed

text \<open>at \<open>dm.dcen dg1\<close> also a use is recorded, and the copy for a tool that shows it is by the
  attribute\<close>

ML \<open>
val _ = Concept_Import_Cache.reset ();
val _ = check "dm.dcen dg1: the copy for a tool, by the attribute"
  (case
    Concept_Import_Trigger.copy_at \<^context>
      {rule = d_cancel, concept_fact = \<^prop>\<open>dcm (dm.dcen dg1)\<close>}
   of
    SOME {attribute = SOME _, ...} => true
  | _ => false);
\<close>

lemma True
proof -
  note dcm.d_cancel[of_concept "dcm (dm.dcen dg1)"]
  show ?thesis ..
qed

ML \<open>
val _ = check "dm.dcen dg1: the use is recorded"
  (Concept_Import_Cache.is_used \<^context>
    {rule = ("Dynamic_Import_Test.dcm.d_cancel", 0), concept = "Dynamic_Import_Test.dcm",
     term = Concept_Type.selector_form \<^context> \<^term>\<open>dm.dcen dg1\<close>});
val _ = Concept_Import_Cache.reset ();
\<close>


section \<open>A rule written in the theory with its concept premise second\<close>

text \<open>its note has the premise in front (3.7 of CONCEPT_DESIGN_E_IMPORT.md), and the rule as
  written finds the name of its copy: at \<open>md 5\<close>, a site with a parameter, the trigger offers
  nothing beside the copy with the name, the copy for a tool is by the name, and no use is
  recorded\<close>

consts tlw :: "'a \<Rightarrow> 'a"

lemma tl_third [simp]:
  "good x \<Longrightarrow> monoid G \<Longrightarrow> monoid.mult G (tlw (tlw x)) (monoid.one G) = tlw (tlw x)"
  sorry

ML \<open>
val _ = check "premise second: the name of the copy at md 5"
  (Concept_Import.name_of_copy \<^theory> @{thm tl_third} \<^prop>\<open>monoid (md 5)\<close> =
    SOME ("Dynamic_Import_Test.md.monoid.tl_third", 0));
val _ = check "premise second: not offered beside the copy with the name"
  (offered (Config.put Concept_Import_Cache.enabled false \<^context>)
      @{thms tl_third md.monoid.tl_third} ["g 5 (tlw (tlw x)) 0 = y"] =
    [("l_one", "(md 5)"), ("good_mult", "(md 5)")]);
val _ = check "premise second: the copy for a tool, by the name"
  (case copy \<^context> @{thm tl_third} "monoid (md 5)" of
    SOME (c as {name, attribute = NONE, ...}) =>
      #1 name = "Dynamic_Import_Test.md.monoid.tl_third" andalso cited \<^context> c
  | _ => false);
\<close>

lemma True
proof -
  note tl_third[of_concept "monoid (md 5)"] monoid.l_one[of_concept "monoid (md 5)"]
  show ?thesis ..
qed

ML \<open>
val _ = check "premise second: no use recorded, one for a rule without a name"
  (not (Concept_Import_Cache.is_used \<^context>
      {rule = ("Dynamic_Import_Test.tl_third", 0), concept = "Dynamic_Import_Test.monoid",
       term = \<^term>\<open>md 5\<close>}) andalso
    used \<^term>\<open>md 5\<close> "l_one");
val _ = Concept_Import_Cache.reset ();
\<close>


section \<open>A hundred rules with names at one site\<close>

text \<open>each of \<open>k1\<close> to \<open>k100\<close> has a copy with a name at \<open>zq\<close>, so the trigger offers none of
  them, whether the pool has those copies or not; \<open>k0\<close>, which has no declaration and no copy
  there, is offered\<close>

consts sc :: "nat \<Rightarrow> 'a \<Rightarrow> 'a"
definition qf :: "int \<Rightarrow> int \<Rightarrow> int" where "qf x y = x + y + 1"
definition qe :: int where "qe = -1"

concept 'a pm = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a

concept_instance zq: pm
  where carrier = "UNIV :: int set" (transparent)  mult = qf (transparent)  one = qe (transparent)
  sorry

lemma (in pm) k0: "pm.mult \<S> (sc 0 x) (pm.one \<S>) = sc 0 x" sorry
lemma (in pm) k1 [simp]: "pm.mult \<S> (sc 1 x) (pm.one \<S>) = sc 1 x" sorry
lemma (in pm) k2 [simp]: "pm.mult \<S> (sc 2 x) (pm.one \<S>) = sc 2 x" sorry
lemma (in pm) k3 [simp]: "pm.mult \<S> (sc 3 x) (pm.one \<S>) = sc 3 x" sorry
lemma (in pm) k4 [simp]: "pm.mult \<S> (sc 4 x) (pm.one \<S>) = sc 4 x" sorry
lemma (in pm) k5 [simp]: "pm.mult \<S> (sc 5 x) (pm.one \<S>) = sc 5 x" sorry
lemma (in pm) k6 [simp]: "pm.mult \<S> (sc 6 x) (pm.one \<S>) = sc 6 x" sorry
lemma (in pm) k7 [simp]: "pm.mult \<S> (sc 7 x) (pm.one \<S>) = sc 7 x" sorry
lemma (in pm) k8 [simp]: "pm.mult \<S> (sc 8 x) (pm.one \<S>) = sc 8 x" sorry
lemma (in pm) k9 [simp]: "pm.mult \<S> (sc 9 x) (pm.one \<S>) = sc 9 x" sorry
lemma (in pm) k10 [simp]: "pm.mult \<S> (sc 10 x) (pm.one \<S>) = sc 10 x" sorry
lemma (in pm) k11 [simp]: "pm.mult \<S> (sc 11 x) (pm.one \<S>) = sc 11 x" sorry
lemma (in pm) k12 [simp]: "pm.mult \<S> (sc 12 x) (pm.one \<S>) = sc 12 x" sorry
lemma (in pm) k13 [simp]: "pm.mult \<S> (sc 13 x) (pm.one \<S>) = sc 13 x" sorry
lemma (in pm) k14 [simp]: "pm.mult \<S> (sc 14 x) (pm.one \<S>) = sc 14 x" sorry
lemma (in pm) k15 [simp]: "pm.mult \<S> (sc 15 x) (pm.one \<S>) = sc 15 x" sorry
lemma (in pm) k16 [simp]: "pm.mult \<S> (sc 16 x) (pm.one \<S>) = sc 16 x" sorry
lemma (in pm) k17 [simp]: "pm.mult \<S> (sc 17 x) (pm.one \<S>) = sc 17 x" sorry
lemma (in pm) k18 [simp]: "pm.mult \<S> (sc 18 x) (pm.one \<S>) = sc 18 x" sorry
lemma (in pm) k19 [simp]: "pm.mult \<S> (sc 19 x) (pm.one \<S>) = sc 19 x" sorry
lemma (in pm) k20 [simp]: "pm.mult \<S> (sc 20 x) (pm.one \<S>) = sc 20 x" sorry
lemma (in pm) k21 [simp]: "pm.mult \<S> (sc 21 x) (pm.one \<S>) = sc 21 x" sorry
lemma (in pm) k22 [simp]: "pm.mult \<S> (sc 22 x) (pm.one \<S>) = sc 22 x" sorry
lemma (in pm) k23 [simp]: "pm.mult \<S> (sc 23 x) (pm.one \<S>) = sc 23 x" sorry
lemma (in pm) k24 [simp]: "pm.mult \<S> (sc 24 x) (pm.one \<S>) = sc 24 x" sorry
lemma (in pm) k25 [simp]: "pm.mult \<S> (sc 25 x) (pm.one \<S>) = sc 25 x" sorry
lemma (in pm) k26 [simp]: "pm.mult \<S> (sc 26 x) (pm.one \<S>) = sc 26 x" sorry
lemma (in pm) k27 [simp]: "pm.mult \<S> (sc 27 x) (pm.one \<S>) = sc 27 x" sorry
lemma (in pm) k28 [simp]: "pm.mult \<S> (sc 28 x) (pm.one \<S>) = sc 28 x" sorry
lemma (in pm) k29 [simp]: "pm.mult \<S> (sc 29 x) (pm.one \<S>) = sc 29 x" sorry
lemma (in pm) k30 [simp]: "pm.mult \<S> (sc 30 x) (pm.one \<S>) = sc 30 x" sorry
lemma (in pm) k31 [simp]: "pm.mult \<S> (sc 31 x) (pm.one \<S>) = sc 31 x" sorry
lemma (in pm) k32 [simp]: "pm.mult \<S> (sc 32 x) (pm.one \<S>) = sc 32 x" sorry
lemma (in pm) k33 [simp]: "pm.mult \<S> (sc 33 x) (pm.one \<S>) = sc 33 x" sorry
lemma (in pm) k34 [simp]: "pm.mult \<S> (sc 34 x) (pm.one \<S>) = sc 34 x" sorry
lemma (in pm) k35 [simp]: "pm.mult \<S> (sc 35 x) (pm.one \<S>) = sc 35 x" sorry
lemma (in pm) k36 [simp]: "pm.mult \<S> (sc 36 x) (pm.one \<S>) = sc 36 x" sorry
lemma (in pm) k37 [simp]: "pm.mult \<S> (sc 37 x) (pm.one \<S>) = sc 37 x" sorry
lemma (in pm) k38 [simp]: "pm.mult \<S> (sc 38 x) (pm.one \<S>) = sc 38 x" sorry
lemma (in pm) k39 [simp]: "pm.mult \<S> (sc 39 x) (pm.one \<S>) = sc 39 x" sorry
lemma (in pm) k40 [simp]: "pm.mult \<S> (sc 40 x) (pm.one \<S>) = sc 40 x" sorry
lemma (in pm) k41 [simp]: "pm.mult \<S> (sc 41 x) (pm.one \<S>) = sc 41 x" sorry
lemma (in pm) k42 [simp]: "pm.mult \<S> (sc 42 x) (pm.one \<S>) = sc 42 x" sorry
lemma (in pm) k43 [simp]: "pm.mult \<S> (sc 43 x) (pm.one \<S>) = sc 43 x" sorry
lemma (in pm) k44 [simp]: "pm.mult \<S> (sc 44 x) (pm.one \<S>) = sc 44 x" sorry
lemma (in pm) k45 [simp]: "pm.mult \<S> (sc 45 x) (pm.one \<S>) = sc 45 x" sorry
lemma (in pm) k46 [simp]: "pm.mult \<S> (sc 46 x) (pm.one \<S>) = sc 46 x" sorry
lemma (in pm) k47 [simp]: "pm.mult \<S> (sc 47 x) (pm.one \<S>) = sc 47 x" sorry
lemma (in pm) k48 [simp]: "pm.mult \<S> (sc 48 x) (pm.one \<S>) = sc 48 x" sorry
lemma (in pm) k49 [simp]: "pm.mult \<S> (sc 49 x) (pm.one \<S>) = sc 49 x" sorry
lemma (in pm) k50 [simp]: "pm.mult \<S> (sc 50 x) (pm.one \<S>) = sc 50 x" sorry
lemma (in pm) k51 [simp]: "pm.mult \<S> (sc 51 x) (pm.one \<S>) = sc 51 x" sorry
lemma (in pm) k52 [simp]: "pm.mult \<S> (sc 52 x) (pm.one \<S>) = sc 52 x" sorry
lemma (in pm) k53 [simp]: "pm.mult \<S> (sc 53 x) (pm.one \<S>) = sc 53 x" sorry
lemma (in pm) k54 [simp]: "pm.mult \<S> (sc 54 x) (pm.one \<S>) = sc 54 x" sorry
lemma (in pm) k55 [simp]: "pm.mult \<S> (sc 55 x) (pm.one \<S>) = sc 55 x" sorry
lemma (in pm) k56 [simp]: "pm.mult \<S> (sc 56 x) (pm.one \<S>) = sc 56 x" sorry
lemma (in pm) k57 [simp]: "pm.mult \<S> (sc 57 x) (pm.one \<S>) = sc 57 x" sorry
lemma (in pm) k58 [simp]: "pm.mult \<S> (sc 58 x) (pm.one \<S>) = sc 58 x" sorry
lemma (in pm) k59 [simp]: "pm.mult \<S> (sc 59 x) (pm.one \<S>) = sc 59 x" sorry
lemma (in pm) k60 [simp]: "pm.mult \<S> (sc 60 x) (pm.one \<S>) = sc 60 x" sorry
lemma (in pm) k61 [simp]: "pm.mult \<S> (sc 61 x) (pm.one \<S>) = sc 61 x" sorry
lemma (in pm) k62 [simp]: "pm.mult \<S> (sc 62 x) (pm.one \<S>) = sc 62 x" sorry
lemma (in pm) k63 [simp]: "pm.mult \<S> (sc 63 x) (pm.one \<S>) = sc 63 x" sorry
lemma (in pm) k64 [simp]: "pm.mult \<S> (sc 64 x) (pm.one \<S>) = sc 64 x" sorry
lemma (in pm) k65 [simp]: "pm.mult \<S> (sc 65 x) (pm.one \<S>) = sc 65 x" sorry
lemma (in pm) k66 [simp]: "pm.mult \<S> (sc 66 x) (pm.one \<S>) = sc 66 x" sorry
lemma (in pm) k67 [simp]: "pm.mult \<S> (sc 67 x) (pm.one \<S>) = sc 67 x" sorry
lemma (in pm) k68 [simp]: "pm.mult \<S> (sc 68 x) (pm.one \<S>) = sc 68 x" sorry
lemma (in pm) k69 [simp]: "pm.mult \<S> (sc 69 x) (pm.one \<S>) = sc 69 x" sorry
lemma (in pm) k70 [simp]: "pm.mult \<S> (sc 70 x) (pm.one \<S>) = sc 70 x" sorry
lemma (in pm) k71 [simp]: "pm.mult \<S> (sc 71 x) (pm.one \<S>) = sc 71 x" sorry
lemma (in pm) k72 [simp]: "pm.mult \<S> (sc 72 x) (pm.one \<S>) = sc 72 x" sorry
lemma (in pm) k73 [simp]: "pm.mult \<S> (sc 73 x) (pm.one \<S>) = sc 73 x" sorry
lemma (in pm) k74 [simp]: "pm.mult \<S> (sc 74 x) (pm.one \<S>) = sc 74 x" sorry
lemma (in pm) k75 [simp]: "pm.mult \<S> (sc 75 x) (pm.one \<S>) = sc 75 x" sorry
lemma (in pm) k76 [simp]: "pm.mult \<S> (sc 76 x) (pm.one \<S>) = sc 76 x" sorry
lemma (in pm) k77 [simp]: "pm.mult \<S> (sc 77 x) (pm.one \<S>) = sc 77 x" sorry
lemma (in pm) k78 [simp]: "pm.mult \<S> (sc 78 x) (pm.one \<S>) = sc 78 x" sorry
lemma (in pm) k79 [simp]: "pm.mult \<S> (sc 79 x) (pm.one \<S>) = sc 79 x" sorry
lemma (in pm) k80 [simp]: "pm.mult \<S> (sc 80 x) (pm.one \<S>) = sc 80 x" sorry
lemma (in pm) k81 [simp]: "pm.mult \<S> (sc 81 x) (pm.one \<S>) = sc 81 x" sorry
lemma (in pm) k82 [simp]: "pm.mult \<S> (sc 82 x) (pm.one \<S>) = sc 82 x" sorry
lemma (in pm) k83 [simp]: "pm.mult \<S> (sc 83 x) (pm.one \<S>) = sc 83 x" sorry
lemma (in pm) k84 [simp]: "pm.mult \<S> (sc 84 x) (pm.one \<S>) = sc 84 x" sorry
lemma (in pm) k85 [simp]: "pm.mult \<S> (sc 85 x) (pm.one \<S>) = sc 85 x" sorry
lemma (in pm) k86 [simp]: "pm.mult \<S> (sc 86 x) (pm.one \<S>) = sc 86 x" sorry
lemma (in pm) k87 [simp]: "pm.mult \<S> (sc 87 x) (pm.one \<S>) = sc 87 x" sorry
lemma (in pm) k88 [simp]: "pm.mult \<S> (sc 88 x) (pm.one \<S>) = sc 88 x" sorry
lemma (in pm) k89 [simp]: "pm.mult \<S> (sc 89 x) (pm.one \<S>) = sc 89 x" sorry
lemma (in pm) k90 [simp]: "pm.mult \<S> (sc 90 x) (pm.one \<S>) = sc 90 x" sorry
lemma (in pm) k91 [simp]: "pm.mult \<S> (sc 91 x) (pm.one \<S>) = sc 91 x" sorry
lemma (in pm) k92 [simp]: "pm.mult \<S> (sc 92 x) (pm.one \<S>) = sc 92 x" sorry
lemma (in pm) k93 [simp]: "pm.mult \<S> (sc 93 x) (pm.one \<S>) = sc 93 x" sorry
lemma (in pm) k94 [simp]: "pm.mult \<S> (sc 94 x) (pm.one \<S>) = sc 94 x" sorry
lemma (in pm) k95 [simp]: "pm.mult \<S> (sc 95 x) (pm.one \<S>) = sc 95 x" sorry
lemma (in pm) k96 [simp]: "pm.mult \<S> (sc 96 x) (pm.one \<S>) = sc 96 x" sorry
lemma (in pm) k97 [simp]: "pm.mult \<S> (sc 97 x) (pm.one \<S>) = sc 97 x" sorry
lemma (in pm) k98 [simp]: "pm.mult \<S> (sc 98 x) (pm.one \<S>) = sc 98 x" sorry
lemma (in pm) k99 [simp]: "pm.mult \<S> (sc 99 x) (pm.one \<S>) = sc 99 x" sorry
lemma (in pm) k100 [simp]: "pm.mult \<S> (sc 100 x) (pm.one \<S>) = sc 100 x" sorry

ML \<open>
val _ =
  let
    val ctxt = Config.put Concept_Import_Cache.enabled false \<^context>;
    fun thms prefix = map (fn i => Proof_Context.get_thm ctxt (prefix ^ string_of_int i));
    val ks = thms "pm.k" (0 upto 100);
    val named = thms "zq.k" (1 upto 100);
    val goal = ["qf (sc 1 x) qe = y"];
  in
    check "a hundred rules: each has the name at zq"
      (map (fn i => Concept_Import.name_of_copy \<^theory> (nth ks i) \<^prop>\<open>pm zq\<close>) (1 upto 100) =
        map (fn i => SOME ("Dynamic_Import_Test.zq.pm.k" ^ string_of_int i, 0)) (1 upto 100));
    check_offered "a hundred rules, the copies with the names not in the pool" ctxt ks goal
      [("k0", "pm zq")];
    check_offered "a hundred rules and their copies with the names" ctxt (ks @ named) goal
      [("k0", "pm zq")]
  end;
\<close>

section \<open>A variable of the rule with the name of the parameter of the instance\<close>

text \<open>the copy at \<open>cnd ?n\<close> says nothing new, whatever the variable of the rule is called\<close>

lemma (in monoid) plain_n: "good \<S> \<Longrightarrow> good (n::nat)" sorry
lemma (in monoid) plain_m: "good \<S> \<Longrightarrow> good (m::nat)" sorry

ML \<open>
val _ = check "no copy at cnd ?n"
  (forall (fn rule =>
    is_none (Concept_Import_Trigger.copy_at \<^context>
      {rule = rule, concept_fact = \<^prop>\<open>\<And>n. concept (cnd n) \<Longrightarrow> monoid (cnd n)\<close>}))
    @{thms monoid.plain_m monoid.plain_n});
\<close>

end
