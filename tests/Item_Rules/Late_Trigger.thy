(*The rule at the put in the theory (block_deletion_plan.md 4.0 and 6, the tests of section 9 of
  fable_deletion_order.md and of section 10 of fable_deletion_order_followup.md; 25 and 32.8 of
  CONCEPT_DESIGN_B_REASONING.md): an entry handed over that the table has only by rules of the
  two kinds, directly or through completions, is activated as a new entry is.  Each pair makes
  two theories below Late_Put_World, the rule first and the fact first, and checks that they have
  the same table before the deletion of the rule and after it.  The checks by the limit hand over
  a conjunction whose second fact has a counted step after the entry of the first: that step
  begins at the same limit as in a theory where the first is activated, or where it is not, as
  stated*)
theory Late_Trigger
  imports Late_Put_World
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>
local
  val out = \<^theory>;
  val world =
    the (find_first (fn a => Context.theory_base_name a = "Late_Put_World")
      (Theory.ancestors_of out));
  (*the theorems of world: an antiquotation here gives them as theorems of this theory, which
    is no ancestor of the theories made below world*)
  val world_thm = Global_Theory.get_thm world;
  val ecg = world_thm "Ecg" and ecg_int = world_thm "Ecg_int" and lcg = world_thm "Lcg"
  and lt = world_thm "Lt" and fu = world_thm "fu";
  val cmun = world_thm "cmun" and gt = world_thm "gt" and cmzu = world_thm "cmzu"
  and cmzv = world_thm "cmzv" and msub_zm = world_thm "msub_zm" and cg_zgp = world_thm "cg_zgp"
  and pr_zmp = world_thm "pr_zmp";
  val cj_un = world_thm "cj_un" and cj_zu = world_thm "cj_zu" and cj_mixed = world_thm "cj_mixed"
  and cj_pr = world_thm "cj_pr";
  val lk = world_thm "Lk" and cm_zmk = world_thm "cm_zmk" and h_ki = world_thm "h_ki";
  val uz = Global_Theory.get_thms world "uz" and vz = Global_Theory.get_thms world "vz";
  val intro = Put.declared "concept_intro";
  val deleted = Put.declared "concept_intro del";
  val extracted = Put.extracted;
  fun fed name ths = S1.feed (Concept_Reasoner.Concept_Definition name) ths;
  fun fed_apart name ths = S1.feed (Concept_Reasoner.Instance name) ths;

  (*the pair: each order made, checked before the deletions and after each*)
  fun pair label (first, last) deletions shown =
    let
      val t1 = Put.made world (label ^ "_First") first;
      val t2 = Put.made world (label ^ "_Last") last;
      fun stage name (t1, t2) =
        (Late.note_entries_of out t1 (label ^ ", rule first, " ^ name) shown;
         Put.check_alike out (label ^ ", " ^ name) ("rule first", t1) ("fact first", t2));
      val _ = stage "before the deletion" (t1, t2);
    in
      fold (fn (name, deletion) => fn (t1, t2) =>
          let val ts = (deletion t1, deletion t2) in stage name ts; ts end)
        deletions (t1, t2)
      |> ignore
    end;

  (*a check of the fixture: the theory made by steps has the entries given as text, and those
    given as text in items, which an activation of the first stores, it has not under what was
    given*)
  fun fixture label steps present items =
    let
      val thy = Put.made world (label ^ "_Fixture") steps;
      val ctxt = Proof_Context.init_global thy;
      fun has s = member (op aconv) (Concept_Reasoner.theory_propositions thy) (S1.prop ctxt s);
      fun given s =
        (case Concept_Reasoner.entry_sources thy (S1.prop ctxt s) of
          SOME {given, ...} => given
        | NONE => false);
    in
      S1.pass out (forall has present andalso not (exists given items))
        [label, "the fixture: the theory has " ^ commas present ^
          ", and not under what was given " ^ commas items]
    end;

  (*a check that in the theory made by steps the entry given as text has a completion among its
    sources, so that a pair through it is not equal for want of one*)
  fun completed label steps s =
    let
      val thy = Put.made world (label ^ "_Completed") steps;
      val ctxt = Proof_Context.init_global thy;
      val p = S1.prop ctxt s;
      val ok =
        (case Concept_Reasoner.entry_sources thy p of
          SOME {completions_of, ...} => not (null completions_of)
        | NONE => false);
    in S1.pass out ok [label, "fact first: a completion is a source", Late.entry_line ctxt p] end;

  val on_zm = ["comm_monoid (un zm)", "semigroup zs"];
in

(*cmun declared concept_intro: a rule of the table equal to what Ecg stored is activated (24)*)
val _ =
  pair "Rule"
    ([intro ecg, intro cmun], [intro cmun, intro ecg])
    [("after the deletion of Ecg", deleted ecg)] on_zm;

(*two rules of the two kinds store comm_monoid (un zm) and semigroup zs at cg zq*)
val _ =
  pair "Two_Rules"
    ([intro ecg, intro ecg_int, extracted cmun],
     [extracted cmun, intro ecg, intro ecg_int])
    [("after the deletion of Ecg", deleted ecg),
     ("after the deletion of Ecg_int too", deleted ecg_int)] on_zm;

(*comm_monoid (un zm) arrives as a part of the instance comm_monoid.msub (un zm) Hm*)
val _ =
  pair "Part"
    ([intro ecg, extracted msub_zm], [extracted msub_zm, intro ecg])
    [("after the deletion of Ecg", deleted ecg)] on_zm;

(*comm_monoid (un zmp) arrives as the product of fu at monoid (pr (un zmp) znp), after Ecg
  stored it at cg zgp in an earlier hand-over*)
val with_fu = Put.declared "concept_extraction" fu;
val _ =
  pair "Product"
    ([with_fu, intro ecg, extracted cg_zgp, extracted pr_zmp],
     [with_fu, extracted pr_zmp, extracted cg_zgp, intro ecg])
    [("after the deletion of Ecg", deleted ecg)]
    ["comm_monoid (un zmp)", "semigroup zsp"];

(*the same in one hand-over, cj_pr: Ecg stores comm_monoid (un zmp) in the activation of cg zgp,
  and fu's product reaches it in a later round of the same traversal, where only the sources
  that the traversal has put give Rule Ecg*)
val _ =
  let val thy = Put.made world "Product_One_Fixture" [with_fu, intro ecg] in
    S1.pass out
      (not (member (op aconv) (Concept_Reasoner.theory_propositions thy)
        (S1.prop (Proof_Context.init_global thy) "comm_monoid (un zmp)")))
      ["Product_One", "the fixture: before the hand-over the theory has no comm_monoid (un zmp)"]
  end;
val _ =
  pair "Product_One"
    ([with_fu, intro ecg, extracted cj_pr], [with_fu, extracted cj_pr, intro ecg])
    [("after the deletion of Ecg", deleted ecg)]
    ["comm_monoid (un zmp)", "semigroup zsp"];

(*A companion from strengthening, judged by its own sources: Lk stores kt zmk \<Longrightarrow> ka ki at
  comm_monoid zmk, and strengthening puts the companion kt zmk \<Longrightarrow> kb ki in its place; h_ki,
  kt zmk \<Longrightarrow> ka ki handed over, gets the same companion, there only by Lk, which is activated.
  Its activation stores the item of ka without a mark under what was given: an entry with
  premises that concludes cmy zsk*)
local
  val companion = "kt zmk \<Longrightarrow> kb ki";
  val replaced = "kt zmk \<Longrightarrow> ka ki";
  val item = "kt zmk \<Longrightarrow> cmy zsk";
  fun has thy s =
    member (op aconv) (Concept_Reasoner.theory_propositions thy)
      (S1.prop (Proof_Context.init_global thy) s);
  (*the entries with premises under what was given that conclude cmy zsk*)
  fun given_items thy =
    let val c = S1.prop (Proof_Context.init_global thy) "cmy zsk" in
      Concept_Reasoner.theory_propositions thy |> filter (fn p =>
        Logic.count_prems p > 0 andalso Logic.strip_imp_concl p aconv c andalso
        (case Concept_Reasoner.entry_sources thy p of
          SOME {given, ...} => given
        | NONE => false))
    end;
  fun show thy = commas o map (S1.show (Proof_Context.init_global thy));
  val thy0 = Put.made world "Companion_Fixture" [intro lk, extracted cm_zmk];
  val only_lk =
    (case Concept_Reasoner.entry_sources thy0
        (S1.prop (Proof_Context.init_global thy0) companion) of
      SOME {rules, given, completions_of} =>
        eq_list (op aconv) (rules, [Concept_Reasoner.rule_prop lk]) andalso not given andalso
        null completions_of
    | NONE => false);
  val _ =
    S1.pass out (only_lk andalso not (has thy0 replaced) andalso null (given_items thy0))
      ["Companion", "the fixture: the companion is there only by Lk, in place of the item, and " ^
        "no entry with premises that concludes cmy zsk is under what was given",
       Late.entry_line (Proof_Context.init_global thy0)
         (S1.prop (Proof_Context.init_global thy0) companion),
       "given: " ^ show thy0 (given_items thy0)];
  val thy1 = extracted h_ki thy0;
in
val _ =
  S1.pass out (not (has thy1 replaced) andalso not (null (given_items thy1)))
    ["Companion", "h_ki handed over: it has no entry, and the companion is activated",
     "given: " ^ show thy1 (given_items thy1)];
val _ =
  pair "Companion"
    ([intro lk, extracted cm_zmk, extracted h_ki], [extracted cm_zmk, extracted h_ki, intro lk])
    [("after the deletion of Lk", deleted lk)] [companion, replaced, item];
end;

(*Through a completion stored alone: Lt stores cmt (group.monoid ?x) \<Longrightarrow> cmu (tz (group.monoid ?x))
  and the item of cmu below it, which zq completes to G and G'; G handed over is activated, and
  stores its item G' (item_thm) under what was given*)
local
  val g = "cmt zm \<Longrightarrow> cmu (tz zm)";
  val g' = "cmu (tz zm) \<Longrightarrow> csg (sy (tz zm))";
in
val _ = fixture "Completion" [intro lt] [g] [g'];
val _ =
  pair "Completion"
    ([intro lt, extracted gt], [extracted gt, intro lt])
    [("after the deletion of Lt", deleted lt)] [g, g'];
end;

(*The same on a closed entry: uz, fed as the equations of a concept, completes
  comm_monoid (un zm) to comm_monoid zu.  In both orders the equations come after the rule and
  only the hand-over moves: equations fed before the rule have it store its items already
  rewritten, another table (B 32.1)*)
val closed = [intro ecg, fed "uz" uz];
val _ = fixture "Closed" closed ["comm_monoid zu"] ["semigroup zsu"];
val _ = completed "Closed" (extracted cmzu :: closed) "comm_monoid zu";
val _ =
  pair "Closed" (closed @ [extracted cmzu], extracted cmzu :: closed)
    [("after the deletion of Ecg", deleted ecg)]
    ["comm_monoid zu", "semigroup zsu"];

(*a chain of two completions: vz completes comm_monoid zu to comm_monoid zv*)
val chain = [intro ecg, fed "uz" uz, fed "vz" vz];
val _ = fixture "Chain" chain ["comm_monoid zv"] ["semigroup zsv"];
val _ = completed "Chain" (extracted cmzv :: chain) "comm_monoid zv";
val _ =
  pair "Chain" (chain @ [extracted cmzv], extracted cmzv :: chain)
    [("after the deletion of Ecg", deleted ecg)]
    ["comm_monoid zv", "semigroup zsv"];

(*a completion taken apart, uz fed as the rewrites of an instance, again after the rule in both
  orders: handed over, it is activated once more, which adds no entry
  (fable_deletion_order_followup.md 5)*)
val apart = [intro ecg, fed_apart "uz" uz];
val _ =
  let
    val thy = Put.made world "Apart_Before" apart;
    val props = Concept_Reasoner.theory_propositions thy;
    val props' = Concept_Reasoner.theory_propositions (extracted cmzu thy);
  in
    S1.pass out (eq_set (op aconv) (props, props'))
      ["Apart", "the hand-over of comm_monoid zu adds no entry",
       "added: " ^
         commas (map (S1.show (Proof_Context.init_global thy)) (subtract (op aconv) props props'))]
  end;
val _ = completed "Apart" (extracted cmzu :: apart) "comm_monoid zu";
val _ =
  pair "Apart" (apart @ [extracted cmzu], extracted cmzu :: apart)
    [("after the deletion of Ecg", deleted ecg)]
    ["comm_monoid zu", "semigroup zsu"];

(* by the limit *)

fun least name steps th = Put.least_limit (Put.made world name steps) th;
fun limit_text n = the_default "none" (Option.map string_of_int n);
fun same label (name, n) (name', n') =
  S1.pass out (is_some n andalso n = n')
    [label,
     "the step begins at the limit " ^ limit_text n ^ " " ^ name ^ ", " ^ limit_text n' ^ " " ^
       name'];
val given = least "Limit_Given" [extracted cmun] cj_un;
val new = least "Limit_New" [] cj_un;

val _ =
  S1.pass out (is_some given andalso is_some new andalso the given < the new)
    ["by the limit", "an entry activated moves the limit: " ^ limit_text given ^
      " where comm_monoid (un zm) was given before, " ^ limit_text new ^ " where it is new"];

(*not activated: comm_monoid (un zm) has what was given, beside Ecg*)
val _ =
  same "already given"
    ("with Ecg", least "Limit_Already" [extracted cmun, intro ecg] cj_un)
    ("given alone", given);

(*not activated: a second hand-over, the first activated it*)
val _ =
  same "a second hand-over"
    ("after the first",
     least "Limit_Second" [intro ecg, extracted cmun] cj_un)
    ("given alone", given);

(*activated, as estimated: there only by Ecg, as where it is new*)
val _ =
  same "only by Ecg"
    ("with Ecg alone", least "Limit_Trigger" [intro ecg] cj_un)
    ("new", new);

(*control, q stays: comm_monoid zu completed from comm_monoid (un zm), which was given, is not
  activated (B 32.4, cost 38).  Lt, first in both, arms the trigger, a rule of the two kinds
  recorded, and gives neither entry a source*)
val _ =
  same "a completion whose entry stays"
    ("completed", least "Limit_Stays" [intro lt, extracted cmun, fed "uz" uz] cj_zu)
    ("given", least "Limit_Stays_Given" [intro lt, extracted cmzu] cj_zu);

(*control, mixed sources: cgu zq \<Longrightarrow> comm_monoid (un zm) from Lcg and from the completion of the
  item rule of cgu, whose entry stays, is not activated*)
val _ =
  same "mixed sources"
    ("with Lcg", least "Limit_Mixed" [intro lcg] cj_mixed)
    ("without", least "Limit_Mixed_Without" [] cj_mixed);

end
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
