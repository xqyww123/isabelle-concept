(*What a tool asks of a lemma before it declares it: which of the attributes concept_intro and
  concept_extraction declares it (Concept_Reasoner.rule_attribute), and whether the rules already
  there cover it (Concept_Fact.covering); and the names recorded of introduction rules, of
  entailments and of extraction rules, which the second hands out.  The lemmas of the first part
  have the shapes of the table F15 of TAT's plan (ATTRIBUTE_PLAN.md); those on center and subgroup
  in the second are the example F30 there.  Each check is an assertion; what is checked goes to
  covering_test.out next to this theory*)
theory Covering_Test
  imports Concept.Concept
begin

ML_file "../thread_messages.ML"

concept 'a mon = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a cmon = "'a mon"
concept 'a grp = "'a mon" + inv :: "'a \<Rightarrow> 'a"
concept 'a cgrp = "'a grp" + assumes cm: "cmon (grp.mon \<S>)"
concept 'a agrp = "'a grp" + assumes agrp_triv: "True"
concept 'a rng = "'a mon" + add: "'a cgrp" where carrier = carrier
concept 'a crng = "'a rng" + assumes crng_cm: "cmon (rng.mon \<S>)"
concept 'a domain = "'a crng" + assumes nontrivial: "carrier \<noteq> {}"
concept 'a field = "'a domain" + assumes one_in: "one \<in> carrier"

consts
  center :: "'a grp \<Rightarrow> 'a grp"
  normal :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
  subgroup :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> bool"
  quot :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
  ideal :: "'a set \<Rightarrow> 'a rng \<Rightarrow> bool"
  gprod :: "'a grp \<Rightarrow> 'b grp \<Rightarrow> ('a \<times> 'b) grp"
  gpair :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
  gpi :: "nat set \<Rightarrow> (nat \<Rightarrow> 'a grp) \<Rightarrow> 'a grp"
  tw :: "'a grp \<Rightarrow> 'a grp"
  hw :: "'a grp \<Rightarrow> 'a grp"
  pw :: "'a grp \<Rightarrow> bool"
  relc :: "'a grp \<Rightarrow> bool"
  fam :: "(nat \<Rightarrow> 'a grp) \<Rightarrow> nat \<Rightarrow> bool"
  zc :: "int grp"
  zd :: "int grp"
  rr :: "'a rng \<Rightarrow> bool"
  mkr :: "'a mon \<Rightarrow> 'a rng"
  gz :: "nat \<Rightarrow> 'a grp"
  gk :: "nat \<Rightarrow> nat"

text \<open>The lemmas, none of them declared: each test declares those that it names in a theory of
  its own.\<close>

lemma center_comm: "grp G \<Longrightarrow> cgrp (center G)" sorry
lemma quot_grp: "normal N G \<Longrightarrow> grp (quot G N)" sorry
lemma ideal_add: "ideal I R \<Longrightarrow> cgrp (rng.add R)" sorry
lemma fin_domain:
  "domain R \<Longrightarrow> finite (mon.carrier (rng.mon R)) \<Longrightarrow> field R" sorry
lemma cgrp_agrp: "cgrp S \<Longrightarrow> agrp S" sorry
lemma sub_grp: "subgroup H G \<Longrightarrow> grp H" sorry
lemma prod_fst: "grp (gprod G H) \<Longrightarrow> grp G" sorry
lemma normal_sub: "normal N G \<Longrightarrow> subgroup N G" sorry
lemma cgrp_grp: "cgrp G \<Longrightarrow> grp G" sorry
lemma stray: "relc G \<Longrightarrow> grp H" sorry

lemma center_sub: "grp G \<Longrightarrow> subgroup (center G) G" sorry
lemma sub_center: "subgroup (center G) G \<Longrightarrow> grp (center G)" sorry
lemma tw_grp: "pw G \<Longrightarrow> grp (tw G)" sorry
lemma tw_hyp: "(\<And>H. subgroup H G \<Longrightarrow> pw H) \<Longrightarrow> grp (tw G)" sorry
lemma pw_grp: "grp H \<Longrightarrow> pw H" sorry
lemma pw_center: "grp (center G) \<Longrightarrow> pw (center G)" sorry
lemma sub_tw: "subgroup (center G) G \<Longrightarrow> grp (tw (center G))" sorry
lemma grp_tw: "grp (center G) \<Longrightarrow> grp (tw (center G))" sorry
lemma cgrp_tw: "cgrp (center G) \<Longrightarrow> grp (tw (center G))" sorry
lemma tw_eq: "pw (gz m :: 'a grp) \<Longrightarrow> gk n = m \<Longrightarrow> grp (tw (gz (gk n) :: 'a grp))" sorry

lemma sub_grp2: "subgroup K L \<Longrightarrow> grp K" sorry
lemma prod_fst2: "grp (gprod K L) \<Longrightarrow> grp K" sorry
lemma center_comm2: "grp K \<Longrightarrow> cgrp (center K)" sorry
lemma center_comm3: "grp G \<Longrightarrow> cgrp (center G)" sorry
lemma center_more: "grp G \<Longrightarrow> relc G \<Longrightarrow> cgrp (center G)" sorry
lemma hw_rel: "grp G \<Longrightarrow> relc G \<Longrightarrow> grp (hw G)" sorry
lemma hw_all: "grp G \<Longrightarrow> grp (hw G)" sorry
lemma gpair_grp: "grp G \<Longrightarrow> grp H \<Longrightarrow> grp (gpair G H)" sorry
lemma gpair_center: "grp G \<Longrightarrow> grp (gpair (center G) (center G))" sorry
lemma gpi_grp: "(\<And>i. i \<in> I \<Longrightarrow> grp (F i)) \<Longrightarrow> grp (gpi I F)"
  sorry
lemma gpi_grp2: "(\<And>i. i \<in> J \<Longrightarrow> grp (E i)) \<Longrightarrow> grp (gpi J E)"
  sorry

lemma mon_view: "cgrp G \<Longrightarrow> mon (grp.mon G)" sorry
lemma add_view: "rng R \<Longrightarrow> grp (rng.add R)" sorry

lemma cgrp_agrp2: "cgrp K \<Longrightarrow> agrp K" sorry
lemma center_agrp: "grp G \<Longrightarrow> agrp (center G)" sorry
lemma agrp_hw: "agrp G \<Longrightarrow> grp (hw G)" sorry
lemma cgrp_hw: "cgrp G \<Longrightarrow> grp (hw G)" sorry

lemma grp_agrp: "grp S \<Longrightarrow> agrp S" sorry
lemma grp_cgrp: "grp S \<Longrightarrow> cgrp S" sorry

lemma sub_agrp: "subgroup H G \<Longrightarrow> agrp H" sorry
lemma rel_sub: "relc H \<Longrightarrow> subgroup H G \<Longrightarrow> grp H" sorry
lemma rel_agrp: "cgrp S \<Longrightarrow> relc S \<Longrightarrow> agrp S" sorry
lemma fam_agrp: "fam K i \<Longrightarrow> cgrp (K i) \<Longrightarrow> relc (K i) \<Longrightarrow>
    agrp (K i)" sorry
lemma fam_grp: "fam K i \<Longrightarrow> cgrp (K i) \<Longrightarrow> grp (K i)" sorry
lemma fam_fact: "fam K i \<Longrightarrow> agrp (K i)" sorry
lemma fam_sum: "fam K i \<Longrightarrow> grp (K (0 + 0))" sorry
lemma fam_zero: "fam K i \<Longrightarrow> grp (K 0)" sorry

consts
  famr :: "(nat \<Rightarrow> 'a rng) \<Rightarrow> nat \<Rightarrow> bool"
  qr :: "'a rng \<Rightarrow> bool"
lemma famr_qr: "famr K i \<Longrightarrow> qr (K i)" sorry
lemma qr_rng: "qr R \<Longrightarrow> cgrp (rng.add R) \<Longrightarrow> mon (rng.mon R) \<Longrightarrow> rng R" sorry
lemma famr_rng: "famr K i \<Longrightarrow> cgrp (rng.add (K i)) \<Longrightarrow> mon (rng.mon (K i)) \<Longrightarrow> rng (K i)"
  sorry

lemma normal_grp: "normal N G \<Longrightarrow> grp N" sorry
lemma normal_grp2: "normal K L \<Longrightarrow> grp K" sorry
lemma normal_cgrp: "normal N G \<Longrightarrow> cgrp N" sorry
lemma sub_big: "subgroup H G \<Longrightarrow> grp G" sorry
lemma sub_cm: "subgroup H G \<Longrightarrow> cmon (grp.mon H)" sorry
lemma cm_cgrp: "grp S \<Longrightarrow> cmon (grp.mon S) \<Longrightarrow> cgrp S" sorry
lemma rel_grp: "relc H \<Longrightarrow> grp H" sorry
lemma rel_mon: "relc H \<Longrightarrow> mon (grp.mon H)" sorry
lemma rel_concept: "relc H \<Longrightarrow> concept H" sorry

lemma rel_prod: "relc H \<Longrightarrow> grp (gprod zc zd)" sorry
lemma zc_cgrp: "grp S \<Longrightarrow> grp zc \<Longrightarrow> cgrp S" sorry
lemma rel_cgrp: "relc H \<Longrightarrow> cgrp H" sorry

lemma rr_rng: "rr R \<Longrightarrow> rng R" sorry
lemma rr_crng: "rr R \<Longrightarrow> crng R" sorry
lemma rng_crng: "rng S \<Longrightarrow> crng S" sorry
lemma rng_crng2: "rng S \<Longrightarrow> mon (rng.mon S) \<Longrightarrow> crng S" sorry
lemma rr_cm: "rr (mkr M) \<Longrightarrow> cmon M" sorry
lemma rr_cm2: "rr (mkr M) \<Longrightarrow> crng (mkr M) \<Longrightarrow> cmon M" sorry

concept 'a amon = "'a mon" + assumes amon_triv: "True"

lemma cm_amon: "cmon S \<Longrightarrow> crng (mkr S) \<Longrightarrow> amon S" sorry
lemma rr_amon: "rr (mkr M) \<Longrightarrow> amon M" sorry

lemma normal_rel: "normal N G \<Longrightarrow> relc N \<Longrightarrow> cgrp N" sorry
lemma normal_rel2: "normal K L \<Longrightarrow> relc K \<Longrightarrow> cgrp K" sorry

concept_instance zg: "int grp"
  where carrier = "UNIV" (transparent) mult = "(+)" (transparent) one = "0" (transparent) inv = "uminus" (transparent)
  sorry

lemma center_zg: "cgrp (center zg)" sorry
lemma zg_cm: "cmon (grp.mon zg)" sorry
lemma tw_zg: "grp (tw zg)" sorry

concept_instance (in grp) opp: "'a grp"
  where carrier = "mon.carrier (grp.mon \<S>)" (transparent)
    mult = "\<lambda>x y. mon.mult (grp.mon \<S>) y x" (transparent)
    one = "mon.one (grp.mon \<S>)" (transparent)
    inv = "grp.inv \<S>" (transparent)
  sorry

lemma rel_opp: "relc (grp.opp G) \<Longrightarrow> grp G" sorry

text \<open>The selector Simpset rewrites the view rng.mon of mkr M to M.  So of the structure mkr M
  an activation puts the item cmon (rng.mon S) of crng as cmon M, which no item rule gives.\<close>

lemma mkr_mon: "rng.mon (mkr M) = M" sorry

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms mkr_mon}))\<close>

ML \<open>
structure CV =
struct

structure R = Concept_Reasoner;
val out = \<^master_dir> + \<^path>\<open>covering_test.out\<close>;
val _ = File.write out "";
fun note s = File.append out (s ^ "\n");
fun check_is name actual expected =
  (note ((if actual = expected then "PASS " else "FAIL ") ^ name ^ ": " ^ actual);
   if actual = expected then ()
   else error ("covering test, " ^ name ^ ": " ^ quote actual ^ ", expected " ^ quote expected));

(*the theory with none of the lemmas declared, and its lemmas*)
val base = \<^theory>;
fun thm name = Global_Theory.get_thm base name;

(*the theory that the attribute text, as "concept_intro" or "simp", gives on th*)
fun declared text th thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val toks =
      Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
    val src =
      Attrib.check_src ctxt (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
  in #2 (Thm.theory_attributes [Attrib.attribute_global thy src] th thy) end;

(*base with these lemmas declared in this order, each given with its attribute*)
fun with_rules rules =
  fold (fn (name, text) => declared text (thm name)) rules base |> Proof_Context.init_global;

(*f (): its result, with whatever it prints in this thread*)
fun said shown f =
  let
    val (((x, warnings), traces), writelns) =
      Thread_Messages.writelns (fn () => Thread_Messages.tracing (fn () =>
        Thread_Messages.warnings f));
  in
    shown x ^
      (case warnings @ traces @ writelns of
        [] => ""
      | messages => "; printed: " ^ commas messages)
  end;


(* which attribute *)

(*as a tool asks: only where the conclusion is a concept fact*)
fun attribute ctxt name =
  if is_none (Concept_Package.dest_fact (Proof_Context.theory_of ctxt) (Thm.concl_of (thm name)))
  then "not asked"
  else
    said
      (fn SOME R.Concept_Intro => "concept_intro"
        | SOME R.Concept_Extraction => "concept_extraction"
        | NONE => "neither")
      (fn () => R.rule_attribute ctxt (thm name));


(* covering *)

(*a rule by its name, or by the lemma among stated that it states where it has none; and whether
  the lemma of that name states what it states*)
fun rule stated {thm = th, name} =
  let fun states a = R.rule_prop th aconv R.rule_prop (thm a) in
    if Thm_Name.is_empty name then
      "a rule without a name that states " ^ the_default "no lemma" (find_first states stated)
    else
      let val a = Long_Name.base_name (Thm_Name.print name)
      in if states a then a else a ^ ", which states something else" end
  end;

fun covering stated ctxt name =
  let fun by rules = "by " ^ commas (map (rule stated) rules) in
    said
      (fn Concept_Fact.Not_Covered => "not covered"
        | Concept_Fact.No_Rule => "no rule"
        | Concept_Fact.By_Rules rules => by rules)
      (fn () => Concept_Fact.covering ctxt (thm name))
  end;

(*a check of a lemma in the context that declares these rules*)
fun check what rules name expected =
  let
    val by =
      if null rules then "no rule declared"
      else commas (map (fn (a, text) => a ^ " [" ^ text ^ "]") rules);
  in
    check_is (what ^ ": " ^ name ^ " under " ^ by)
      (covering (map #1 rules) (with_rules rules) name) expected
  end;

(*whether the method concept_fact, which takes every premise apart, proves the lemma*)
fun proved rules name =
  let
    val ctxt = with_rules rules;
    val ((_, [th]), ctxt') = Variable.import true [Thm.transfer' ctxt (thm name)] ctxt;
    val tac =
      Concept_Fact.concept_fact_tac
        {instantiate = false, conditions = false, max_distance = NONE, warn_goal_limit = false}
        ctxt' 1;
  in
    if is_some (Seq.pull (tac (Goal.init (Thm.cprop_of th)))) then "proved" else "not proved"
  end;

(*a lemma with the attribute that declares it*)
fun intro name = (name, "concept_intro");
fun extraction name = (name, "concept_extraction");
fun simp name = (name, "simp");

end
\<close>


section \<open>Which attribute declares a lemma\<close>

text \<open>The rows of F15 in their order, then a lemma that the definitions give, and one that
  neither attribute takes.  The answer is the same in strict mode.\<close>

ML \<open>
  val _ = CV.note "== rule_attribute";
  val _ = [false, true] |> List.app (fn strict =>
    let
      val ctxt =
        Config.put Concept_Package.strict_mode strict (Proof_Context.init_global CV.base);
      fun check name expected =
        CV.check_is (name ^ (if strict then ", strict mode" else ", flex mode"))
          (CV.attribute ctxt name) expected;
    in
      check "center_comm" "concept_intro";
      check "quot_grp" "concept_intro";
      check "ideal_add" "concept_intro";
      check "fin_domain" "concept_intro";
      check "cgrp_agrp" "concept_intro";
      check "sub_grp" "concept_extraction";
      check "prod_fst" "concept_extraction";
      check "normal_sub" "not asked";
      check "cgrp_grp" "concept_intro";
      check "stray" "neither"
    end);
\<close>


section \<open>The premises of a lemma used backwards are no facts at hand\<close>

text \<open>F30: sub_grp, acting forwards on the premise of sub_center, would give its
  conclusion, as it does for the method.  The lemma is of use: backwards, its premise is closed
  by the simplifier.  In sub_tw the rule tw_grp leaves the condition pw (center G), whose closing
  assumes the premise again: there sub_grp must not act on it either.  In grp_tw and cgrp_tw the
  premise is what closes that condition, as a rewrite rule of the simplifier and as a concept
  fact for its solver.  In tw_eq the rule of the premise gk n = m, an equation on nat, makes the
  condition pw (gz (gk n)) the other premise: the simplifier of the closing makes that rule
  from the subgoal, where the premise is no premise of its simpset (were it one, the arithmetic
  of HOL would prove it True from that copy, and it would make no rule).  tw_zg has no premise:
  there sub_grp does act on the hypothesis of the condition of tw_hyp, as in every
  closing.\<close>

ML \<open>
  val _ = CV.note "== premises only given";
  local
    open CV;
    val forwards = [extraction "sub_grp", simp "center_sub"];
    val through_condition = [extraction "sub_grp", intro "tw_grp", simp "pw_center"];
  in
    val _ = check "the extraction rule first" forwards "sub_center" "not covered";
    val _ = check "the extraction rule last" (rev forwards) "sub_center" "not covered";
    val _ = check_is "the method proves sub_center" (proved forwards "sub_center") "proved";
    val _ = check "in the closing of a condition" through_condition "sub_tw" "not covered";
    val _ = check_is "the method proves sub_tw" (proved through_condition "sub_tw") "proved";
    val _ = check "a premise that closes a condition" through_condition "grp_tw" "by tw_grp";
    val _ = check "a premise that gives what a condition needs" through_condition "cgrp_tw"
      "by tw_grp";
    val _ = check "an equation among the premises that a closing needs" [intro "tw_grp"]
      "tw_eq" "by tw_grp";
    val _ = check "a hypothesis of a condition, no premise given"
      [extraction "sub_grp", intro "tw_hyp", simp "pw_grp"] "tw_zg" "by tw_hyp";
  end
\<close>


section \<open>The first premise of a lemma used forwards is taken apart\<close>

text \<open>In sub_agrp the rule grp_agrp gives the conclusion from what sub_grp has made of the
  premise.  In rel_sub the premise on which sub_grp could act is the second, which is only
  given.  The conclusions of fam_agrp and fam_grp are about a variable applied to a term, so
  they are declared concept_extraction; with every premise only given, rel_agrp gives the first
  of them and the definitions the second.  The first premise is then not taken apart, although
  fam_fact would give the conclusion of fam_agrp from it.
  fam_sum puts grp (K (0 + 0)), and beside it its simplified shape, the conclusion of
  fam_zero.\<close>

ML \<open>
  val _ = CV.note "== a lemma written concept_extraction";
  local
    open CV;
  in
    val _ = check "a relation, a second time" [extraction "sub_grp"] "sub_grp2" "by sub_grp";
    val _ = check "a concept fact, a second time" [extraction "prod_fst"] "prod_fst2"
      "by prod_fst";
    val _ = check "nothing declared" [] "sub_grp2" "not covered";
    val _ = check "a rule after the rule that took the premise apart"
      [extraction "sub_grp", intro "grp_agrp"] "sub_agrp" "by grp_agrp, sub_grp";
    val _ = check "a later premise is only given" [extraction "sub_grp"] "rel_sub"
      "not covered";
    val _ = check_is "the attribute of fam_agrp"
      (attribute (Proof_Context.init_global base) "fam_agrp") "concept_extraction";
    val _ = check "the conclusion by a rule used backwards" [intro "rel_agrp"] "fam_agrp"
      "by rel_agrp";
    val _ = check "the same, with a rule that acts on the first premise"
      [intro "rel_agrp", extraction "fam_fact"] "fam_agrp" "by rel_agrp";
    val _ = check "a parent of a given premise" [] "fam_grp" "no rule";
    val _ = check "the simplified shape of what a rule gives" [extraction "fam_sum"] "fam_zero"
      "by fam_sum";
    (*famr_qr makes the relation qr (K i) of the first premise, and qr_rng filled by it is put
      (B 31.2): the way to it names both*)
    val _ = check "the product of a relation that a rule makes of the first premise"
      [extraction "famr_qr", extraction "qr_rng"] "famr_rng" "by qr_rng, famr_qr";
  end
\<close>


section \<open>The rules on the way to a fact at hand\<close>

text \<open>They come after the rules that the search applies, the one applied last first.  From
  normal N G, normal_sub makes subgroup N G, and sub_grp makes grp N of that; for cgrp N,
  cm_cgrp needs two facts, and normal_sub is on the ways to both.  sub_big acts on subgroup K L
  too, but what it gives is not used.  normal_grp2 gives grp N before sub_grp does: what is
  made of normal N G itself comes first.
  The condition grp G of the instance grp.opp, and the base fact concept H beside
  mon (grp.mon H), have the way of the fact that gives them.
  The item cmon M of crng (mkr M) is put where the activation reaches crng (mkr M): by rr_crng;
  or by rng_crng, an introduction rule that acts forwards on rng (mkr M) and so is on the way.
  rng_crng2 has a further premise: the item is put under the premise crng (mkr M), and the
  search proves that with rng_crng2; of rr_cm2, whose second premise it is, the proof takes no
  rule.  For rr_amon the search applies rng_crng, and it is on the way to cmon M too.
  normal_rel keeps its premise relc N on what it gives.\<close>

ML \<open>
  val _ = CV.note "== the ways to facts at hand";
  local
    open CV;
    val normal_sub_grp = [extraction "normal_sub", extraction "sub_grp"];
  in
    val _ =
      ["normal_grp", "normal_cgrp", "normal_rel2", "rel_opp", "rel_concept", "rr_cm", "rr_cm2",
       "rr_amon", "rel_cgrp"]
      |> List.app (fn name =>
        check_is ("the attribute of " ^ name)
          (attribute (Proof_Context.init_global base) name) "concept_extraction");
    val _ = check "two rules in a row" normal_sub_grp "normal_grp" "by sub_grp, normal_sub";
    val _ = check "one rule on the ways to two facts"
      (normal_sub_grp @ [extraction "sub_cm", intro "cm_cgrp"]) "normal_cgrp"
      "by cm_cgrp, sub_grp, normal_sub, sub_cm";
    val _ = check "a rule that is not on the way" [extraction "sub_grp", extraction "sub_big"]
      "sub_grp2" "by sub_grp";
    val _ = check "a fact reached by two ways" (normal_sub_grp @ [extraction "normal_grp2"])
      "normal_grp" "by normal_grp2";
    val _ = check "a condition of an instance" [extraction "rel_grp"] "rel_opp" "by rel_grp";
    val _ = check "a base fact" [extraction "rel_mon"] "rel_concept" "by rel_mon";
    val _ = check "an item of an activation" [extraction "rr_crng"] "rr_cm" "by rr_crng";
    val _ = check "an item by an introduction rule that acts forwards"
      [extraction "rr_rng", intro "rng_crng"] "rr_cm" "by rng_crng, rr_rng";
    val _ = check "an item under the conclusion of such a rule"
      [extraction "rr_rng", intro "rng_crng2"] "rr_cm" "by rng_crng2, rr_rng";
    val _ = check "such an item, its premise given" [extraction "rr_rng", intro "rng_crng2"]
      "rr_cm2" "no rule";
    val _ = check "a rule that the search applies and that is on a way"
      [extraction "rr_rng", intro "rng_crng", intro "cm_amon"] "rr_amon"
      "by cm_amon, rng_crng, rr_rng";
    val _ = check "a copy of an extraction rule with a further premise" [extraction "normal_rel"]
      "normal_rel2" "by normal_rel";
  end
\<close>

text \<open>In the context the limit has stopped prod_fst at grp (gprod zc zd), which rel_prod gives of
  the fact relc Ho (at the fact itself prod_fst would begin whatever the limit).  Taking the
  premise of rel_cgrp apart comes to that node by rel_prod, and the work goes on: so grp zc is
  at hand, by prod_fst from the fact that the context had.\<close>

ML \<open>
  local
    open CV;
    val ctxt =
      with_rules [extraction "rel_grp", extraction "rel_prod", extraction "prod_fst",
        intro "zc_cgrp"]
      |> Config.put R.extraction_limit 1 |> Context_Position.set_visible false;
    val (facts, ctxt') =
      Assumption.add_assumes
        [Thm.cterm_of ctxt (Syntax.read_prop ctxt "relc Ho")] ctxt;
    val stopped = R.extract_concepts facts ctxt';
  in
    val _ = check_is "the limit has stopped work in the context"
      (string_of_int (length (#stopped (R.destruction_state stopped)))) "1";
    val _ = check_is "a fact that stopped work gives: rel_cgrp"
      (covering ["rel_grp", "rel_prod", "prod_fst", "zc_cgrp"] stopped "rel_cgrp")
      "by zc_cgrp, rel_grp, prod_fst";
  end
\<close>


section \<open>The rules that cover a lemma\<close>

text \<open>hw_rel has a condition that hw_all lacks.  gpair_center needs gpair_grp and, for both
  premises of that, center_comm.  The definitions give the last three conclusions: the views of
  structures are parent edges.\<close>

ML \<open>
  val _ = CV.note "== rules and definitions";
  local
    open CV;
    val two = [intro "center_comm", intro "gpair_grp"];
  in
    val _ = check "a copy" [intro "center_comm"] "center_comm2" "by center_comm";
    val _ = check "a copy of a rule with a premise under !!" [intro "gpi_grp"] "gpi_grp2"
      "by gpi_grp";
    val _ = check "a copy with a condition more" [intro "center_comm"] "center_more"
      "by center_comm";
    val _ = check "a copy with a condition less" [intro "hw_rel"] "hw_all" "not covered";
    val _ = check "two rules" two "gpair_center" "by gpair_grp, center_comm";
    val _ = check "one rule of the two" [intro "gpair_grp"] "gpair_center" "not covered";
    val _ = check "a rule without premises, of an instance" [intro "center_comm"] "center_zg"
      "by center_comm, zg";
    val _ = check "a parent" [] "cgrp_grp" "no rule";
    val _ = check "the view of the major parent" [] "mon_view" "no rule";
    val _ = check "a view with a qualifier" [] "add_view" "no rule";
    (*the second goal is refused: the search stops, and says nothing*)
    val _ =
      check_is "the goal limit reached: gpair_center"
        (covering [] (Config.put Concept_Search.goal_limit 1 (with_rules two)) "gpair_center")
        "not covered";
  end
\<close>


section \<open>Entailments that the user registered\<close>

text \<open>cgrp_agrp is used from a fact at hand to the top goal, from a rule to a goal, and from
  a fact at hand to a premise; then after grp_cgrp, from a fact at hand to the top goal.\<close>

ML \<open>
  val _ = CV.note "== registered entailments";
  local
    open CV;
  in
    val _ = check "a copy" [intro "cgrp_agrp"] "cgrp_agrp2" "by cgrp_agrp";
    val _ = check "after a rule" [intro "cgrp_agrp", intro "center_comm"] "center_agrp"
      "by cgrp_agrp, center_comm";
    val _ = check "before a premise" [intro "cgrp_agrp", intro "agrp_hw"] "cgrp_hw"
      "by agrp_hw, cgrp_agrp";
    val _ = check "two in one step" [intro "cgrp_agrp", intro "grp_cgrp"] "grp_agrp"
      "by cgrp_agrp, grp_cgrp";
  end
\<close>


section \<open>The recorded names\<close>

text \<open>The name is the full name of the fact at the registration; a theorem without a name
  hint has none.  Of two rules of one proposition the entry keeps the lesser theorem with its
  name, whatever the order: center_comm, whose variable is G, and not center_comm2, whose
  variable is K; where the theorems are the same, as that of center_comm3, the first.  An entry
  without a name takes the name of the other: strengthening makes grp zg of zg_cm, as the entry
  of a user, and without a name; the entry that stays has the name of the instance.\<close>

ML \<open>
  val _ = CV.note "== names";
  local
    open CV;
    fun full a = (Facts.intern (Global_Theory.facts_of base) a, 0);
    (*the names that covering hands out of one lemma*)
    fun names ctxt name =
      (case Concept_Fact.covering ctxt (thm name) of
        Concept_Fact.By_Rules rules => map #name rules
      | _ => []);
    fun check_names what ctxt name expected =
      check_is what (commas (map Thm_Name.print (names ctxt name)))
        (commas (map Thm_Name.print expected));
    fun unnamed text a = declared text (Thm.untag_rule Markup.nameN (thm a));
  in
    val _ = check_names "the full names of a rule and of an instance"
      (with_rules [intro "center_comm"]) "center_zg" [full "center_comm", full "zg"];
    val _ = check_names "the name of an instance whose fact a rule gives by strengthening too"
      (with_rules [intro "zg_cm", intro "center_comm"]) "center_zg"
      [full "center_comm", full "zg"];
    val _ = check_names "the full name of an extraction rule"
      (with_rules [extraction "sub_grp"]) "sub_grp2" [full "sub_grp"];
    val _ = check_names "the full name of an entailment"
      (with_rules [intro "cgrp_agrp"]) "cgrp_agrp2" [full "cgrp_agrp"];
    val _ = check_is "a rule without a name hint"
      (covering ["center_comm"]
        (Proof_Context.init_global (unnamed "concept_intro" "center_comm" base)) "center_comm2")
      "by a rule without a name that states center_comm";
    val _ = check_is "an entailment without a name hint"
      (covering ["cgrp_agrp"]
        (Proof_Context.init_global (unnamed "concept_intro" "cgrp_agrp" base)) "cgrp_agrp2")
      "by a rule without a name that states cgrp_agrp";
    val _ = check_is "an extraction rule without a name hint"
      (covering ["sub_grp"]
        (Proof_Context.init_global (unnamed "concept_extraction" "sub_grp" base)) "sub_grp2")
      "by a rule without a name that states sub_grp";
    val _ = check "the lesser theorem, first"
      [intro "center_comm", intro "center_comm2"] "center_more" "by center_comm";
    val _ = check "the lesser theorem, last"
      [intro "center_comm2", intro "center_comm"] "center_more" "by center_comm";
    val _ = check "one theorem twice" [intro "center_comm", intro "center_comm3"] "center_more"
      "by center_comm";
    val _ = check "one theorem twice, the other way round"
      [intro "center_comm3", intro "center_comm"] "center_more" "by center_comm3";
  end
\<close>

end
