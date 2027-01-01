(*Test 11 of the plan of part c (32.7 of CONCEPT_DESIGN_B_REASONING.md; D 11.4): a rule about an
  arbitrary structure registered inside a block completes the layers of the block whose bottom
  target is no locale or class, from the concept facts of their contextual parts.  Lc at a fact
  comm_monoid X of a layer stores the item of cmc there, cmc X \<Longrightarrow> cmy zs.  Each case declares
  Lc and deletes it after the block.  A block with assumptions gives the theory Lc with them as
  premises (32.7), and the layer is completed for that rule: it is deleted inside the block.  The
  block in a locale comes last, for the theory keeps the form of Lc that the interpretation gives
  it.  Before it, the deletion inside a block (32.7; block_deletion_plan.md 4.3 and 6): each
  layer takes back what the rule put there, and keeps what its own facts give, by the rule at
  the put (4.0)*)
theory Late_Blocks
  imports Late_World
begin

ML \<open>S1.start \<^theory>\<close>

concept 'a cmc = "'a comm_monoid" + assumes cc: "cmy zs"

axiomatization where Lc: "comm_monoid M \<Longrightarrow> Q M \<Longrightarrow> cmc M"

locale LL = fixes x :: nat
interpretation LL 0 .

concept_instance zcm: comm_monoid where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  sorry

bundle Lc_bundle = Lc [concept_intro]

ML \<open>
structure Blocks =
struct

(*Lc's product on the structure x of a layer, given as text: cmc x \<Longrightarrow> cmy zs*)
fun in_layer ctxt x =
  let val product = S1.prop ctxt ("cmc " ^ x ^ " \<Longrightarrow> cmy zs")
  in
    Concept_Reasoner.entries_for ctxt (S1.prop ctxt "cmy zs")
    |> filter (fn {rule, ...} => Thm.prop_of rule aconv product)
  end;

fun check ctxt x label expected =
  let val found = not (null (in_layer ctxt x)) in
    S1.pass (Proof_Context.theory_of ctxt) (found = expected)
      [label, "the layer has Lc's product on " ^ x ^ ": " ^ Value.print_bool found,
       "expected " ^ Value.print_bool expected]
  end;

(*whether the theory has recorded a rule concluding cmc: Lc, in any form*)
fun recorded ctxt =
  exists (fn {rule, ...}: Concept_Reasoner.entry =>
      (case Logic.strip_imp_concl (Thm.prop_of rule) of
        \<^Const_>\<open>Trueprop for \<open>Const (\<^const_name>\<open>cmc\<close>, _) $ _\<close>\<close> => true
      | _ => false))
    (Concept_Reasoner.arbitrary_structure_rules
      (Proof_Context.init_global (Proof_Context.theory_of ctxt)));

(*Of an entry given as text on the level ctxt: its proposition; whether the part of the theory
  has it; whether entries_for finds it, which reads the part of the theory and the contextual
  part; whether the concept facts of the context have it, stated or given (an entry with
  premises is never one)*)
fun on_level ctxt s =
  let
    val thy = Proof_Context.theory_of ctxt;
    val p = S1.prop ctxt s;
    val goal = Logic.strip_imp_concl p;
    val (C, _, _) = the (Concept_Reasoner.dest_fact thy goal);
  in
    {prop = p,
     in_theory = member (op aconv) (Concept_Reasoner.theory_propositions thy) p,
     found =
       Concept_Reasoner.entries_for ctxt goal
       |> exists (fn {rule, ...} => Thm.prop_of rule aconv p),
     filed =
       (Concept_Reasoner.context_facts {stated = true, premises = false} ctxt C @
         Concept_Reasoner.context_facts {stated = false, premises = false} ctxt C)
       |> exists (fn (q, _) => q aconv p)}
  end;

(*a note, which fails nothing, of each entry given as text on the level ctxt (on_level)*)
fun note_level ctxt label ss =
  ss |> List.app (fn s =>
    let val {prop, in_theory, found, filed} = on_level ctxt s in
      Late.note_line (Proof_Context.theory_of ctxt)
        [label, S1.show ctxt prop, "the theory has it: " ^ Value.print_bool in_theory,
         "entries_for finds it: " ^ Value.print_bool found,
         "a concept fact of the context: " ^ Value.print_bool filed]
    end);

(*a check of each entry given as text on the level ctxt: whether entries_for finds it and whether
  the concept facts of the context have it (on_level), as expected*)
fun check_level ctxt label (found, filed) ss =
  ss |> List.app (fn s =>
    let val {prop, found = found', filed = filed', ...} = on_level ctxt s in
      S1.pass (Proof_Context.theory_of ctxt) (found' = found andalso filed' = filed)
        [label, S1.show ctxt prop, "entries_for finds it: " ^ Value.print_bool found',
         "a concept fact of the context: " ^ Value.print_bool filed',
         "expected " ^ Value.print_bool found ^ ", " ^ Value.print_bool filed]
    end);

(*a check of each entry given as text that the level ctxt holds and the part of the theory has
  not: entries_for finds it, and the concept facts of the context have it where filed holds*)
fun check_held ctxt label filed ss =
  ss |> List.app (fn s =>
    let val {prop, in_theory, found, filed = filed'} = on_level ctxt s in
      S1.pass (Proof_Context.theory_of ctxt) (not in_theory andalso found andalso filed' = filed)
        [label, S1.show ctxt prop, "the theory has it: " ^ Value.print_bool in_theory,
         "entries_for finds it: " ^ Value.print_bool found,
         "a concept fact of the context: " ^ Value.print_bool filed',
         "expected false, true, " ^ Value.print_bool filed]
    end);

(*a check that the index within each key of the contextual part is exact*)
fun check_index ctxt label =
  S1.pass (Proof_Context.theory_of ctxt) (Concept_Reasoner.context_index_agrees ctxt)
    [label, "the index of the contextual part agrees"];

(*the mark, the user flag and the name of the entry given as text that entries_for finds on the
  level ctxt; none where it finds none*)
fun marks ctxt s =
  let val p = S1.prop ctxt s in
    Concept_Reasoner.entries_for ctxt (Logic.strip_imp_concl p)
    |> find_first (fn {rule, ...} => Thm.prop_of rule aconv p)
    |> Option.map (fn {safety, user, name, ...} => (safety, user, name))
  end;

(*A check of what concept_fact makes of a goal given as text on the level ctxt, its schematic
  variables instantiated where it can: proved as the goal given as expected text, or, for none,
  not proved*)
fun check_goal ctxt label s expected =
  let
    val st =
      Concept_Fact.concept_fact_tac
        {instantiate = true, conditions = true, max_distance = NONE, warn_goal_limit = false}
        ctxt 1 (S1.init ctxt (S1.prop ctxt s));
    val (proved, observed) =
      (case Seq.pull st of
        SOME (st', _) =>
          if Thm.no_prems st' then
            let val p = Thm.prop_of (Goal.conclude st')
            in (SOME p, "proved: " ^ S1.show ctxt p) end
          else (NONE, "left: " ^ commas (map (S1.show ctxt) (Thm.prems_of st')))
      | NONE => (NONE, "not proved"))
      handle ERROR msg => (NONE, "error: " ^ S1.clean msg);
    val ok =
      (case (proved, expected) of
        (SOME p, SOME e) => p aconv S1.prop ctxt e
      | (NONE, NONE) => observed = "not proved"
      | _ => false);
  in
    S1.pass (Proof_Context.theory_of ctxt) ok
      [label, s, observed,
       "expected " ^ (case expected of SOME e => "proved: " ^ e | NONE => "not proved")]
  end;

(*the marks seen before a deletion, for the check after it*)
val marks_before =
  Unsynchronized.ref (NONE: (Concept_Reasoner.safety * bool * Thm_Name.T) option);

fun print_marks NONE = "absent"
  | print_marks (SOME (safety, user, name)) =
      (case safety of
        Concept_Reasoner.Safe_By_User => "safe by the user"
      | Concept_Reasoner.Safe_By_System => "safe by the system"
      | Concept_Reasoner.Unsafe => "unsafe") ^
      (if user then ", the user's" else "") ^ ", named " ^ quote (Thm_Name.short name);

(*what Ecg stores in the theory at cg zq*)
val on_zq = ["comm_monoid (un zm)", "semigroup zs"];

(*what Ecg and Lcg store on a level whose fact is cg zk*)
val of_Ecg = ["comm_monoid (un zkm)", "semigroup zks"];
val of_Lcg =
  ["cgu zk \<Longrightarrow> comm_monoid (un zkm)", "monoid (un zkm) \<Longrightarrow> semigroup zks"];

end
\<close>

text \<open>A concept's block: the layer has comm_monoid \<S>\<close>

context comm_monoid
begin
ML \<open>Blocks.check \<^context> "\<S>" "concept's block, before Lc" false\<close>
declare Lc [concept_intro]
ML \<open>Blocks.check \<^context> "\<S>" "concept's block, after Lc" true\<close>
end
declare Lc [concept_intro del]

text \<open>An unnamed block nested in a concept's block: the declaration in the nested block
  completes both layers at once\<close>

context comm_monoid
begin
context fixes N :: "int monoid"
begin
declare Lc [concept_intro]
ML \<open>Blocks.check \<^context> "\<S>" "unnamed block in a concept's block, after Lc" true\<close>
end
ML \<open>Blocks.check \<^context> "\<S>" "the concept's block, after the nested block ended" true\<close>
end
declare Lc [concept_intro del]

text \<open>An unnamed block over the theory that takes its assumption apart\<close>

context notes [[auto_concept_extraction]] fixes M :: "int monoid" assumes m: "comm_monoid M"
begin
declare Lc [concept_intro]
ML \<open>Blocks.check \<^context> "M" "unnamed block over the theory, after Lc" true\<close>
declare Lc [concept_intro del]
end

text \<open>An instance context: its bottom target is no locale; the goal holds there\<close>

context zcm
begin
declare Lc [concept_intro]
ML \<open>
  val _ = S1.pass \<^theory> (S1.proves \<^context> "Q zcm \<Longrightarrow> cmy zs" = "proved")
    ["instance context", "Q zcm \<Longrightarrow> cmy zs"];
\<close>
end
declare Lc [concept_intro del]

text \<open>The same, deleted inside the instance context: the goal holds there no more\<close>

context zcm
begin
declare Lc [concept_intro]
declare Lc [concept_intro del]
ML \<open>
  val observed = S1.proves \<^context> "Q zcm \<Longrightarrow> cmy zs";
  val _ = S1.pass \<^theory> (observed <> "proved")
    ["instance context, deleted there", "Q zcm \<Longrightarrow> cmy zs: " ^ observed];
\<close>
end

text \<open>A bundle brought into a block speaks: a warning only, the theory has no form of Lc and the
  layer is not completed\<close>

context includes Lc_bundle
  notes [[auto_concept_extraction]] fixes M :: "int monoid" assumes m: "comm_monoid M"
begin
ML \<open>
  val _ = S1.pass \<^theory> (not (Blocks.recorded \<^context>)) ["bundle", "the theory has no Lc"];
  val _ = Blocks.check \<^context> "M" "bundle in a block" false;
\<close>
end

text \<open>concept_extraction completes a layer as concept_intro does\<close>

context comm_monoid
begin
declare Lc [concept_extraction]
ML \<open>Blocks.check \<^context> "\<S>" "concept's block, Lc by concept_extraction" true\<close>
end
declare Lc [concept_extraction del]

text \<open>A deletion inside a block takes back on the layer what Lc completed there (32.7)\<close>

context comm_monoid
begin
declare Lc [concept_intro]
declare Lc [concept_intro del]
ML \<open>
  val _ = S1.pass \<^theory> (not (Blocks.recorded \<^context>)) ["deletion in a block", "the theory has no Lc"];
  val _ = Blocks.check \<^context> "\<S>" "deletion in a block, the layer takes Lc's item back" false;
  val _ = Blocks.check_index \<^context> "deletion in a block";
\<close>
end

text \<open>A deletion in a block nested in a concept's block takes back what Lc completed on both
  layers: the concept's block has it no more after the nested block ended\<close>

context comm_monoid
begin
context fixes N :: "int monoid"
begin
declare Lc [concept_intro]
declare Lc [concept_intro del]
ML \<open>Blocks.check \<^context> "\<S>" "deletion in the nested block, its layer" false\<close>
end
ML \<open>Blocks.check \<^context> "\<S>" "deletion in the nested block, the concept's block after it" false\<close>
end

text \<open>The deletion of the two kinds inside a block (block_deletion_plan.md 4.3, 6).  Ecg
  (Late_World), an entailment, and Lcg, an introduction rule about an arbitrary structure, each
  act at a fact cg t.  At cg zq Ecg stores comm_monoid (un zm) and semigroup zs in the theory.
  At the fact cg zk of a level Ecg stores comm_monoid (un zkm) and semigroup zks there, Lcg
  cgu zk \<Longrightarrow> comm_monoid (un zkm) and monoid (un zkm) \<Longrightarrow> semigroup zks.  The fact of a level
  comes by notes of a theorem that the theory does not take in, so that a deletion in the block
  names the rule as the theory records it\<close>

concept_instance zq: cg where monoid = zm (transparent)  inv = "uminus" (transparent) sorry

axiomatization zk :: "int group" and zkm :: "int monoid" and zks :: "int semigroup"
  where gzk: "group.monoid zk = zkm" and uzk: "monoid.semigroup (un zkm) = zks"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms gzk uzk}))\<close>

lemma cgu_zq: "cgu zq" sorry
lemma cg_zk: "cg zk" sorry
lemma cmuk: "comm_monoid (un zkm)" sorry

text \<open>G1 (plan 3; fixture (a) of 6): the theory has comm_monoid (un zm) and semigroup zs from
  Ecg alone, so it does not cover them on a level (4.0).  The level's fact cgu zq reaches both,
  and the level writes them, not new.  Ecg deleted in the block: the level keeps them, and the
  concept facts of the context filed for them\<close>

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes zq_fact = cgu_zq
begin
ML \<open>Blocks.check_level \<^context> "G1, before the deletion" (true, true) Blocks.on_zq\<close>
declare Ecg [concept_intro del]
ML \<open>Blocks.check_held \<^context> "G1, after the deletion" true Blocks.on_zq\<close>
end

text \<open>Both kinds, each declared before the block and in it, and deleted in it, Lcg by
  concept_extraction: the level takes back what the rule stored there, and the concept facts of
  the context filed for its entries without premises\<close>

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk
begin
ML \<open>Blocks.check_level \<^context> "Ecg before the block, before the deletion" (true, true) Blocks.of_Ecg\<close>
declare Ecg [concept_intro del]
ML \<open>
  val _ = Blocks.check_level \<^context> "Ecg before the block, after the deletion" (false, false) Blocks.of_Ecg;
  val _ = Blocks.check_index \<^context> "Ecg before the block, after the deletion";
\<close>
end

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk
begin
declare Ecg [concept_intro]
ML \<open>Blocks.check_level \<^context> "Ecg in the block, before the deletion" (true, true) Blocks.of_Ecg\<close>
declare Ecg [concept_intro del]
ML \<open>Blocks.check_level \<^context> "Ecg in the block, after the deletion" (false, false) Blocks.of_Ecg\<close>
end

declare Lcg [concept_extraction]

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk
begin
ML \<open>Blocks.check_level \<^context> "Lcg before the block, before the deletion" (true, false) Blocks.of_Lcg\<close>
declare Lcg [concept_extraction del]
ML \<open>Blocks.check_level \<^context> "Lcg before the block, after the deletion" (false, false) Blocks.of_Lcg\<close>
end

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk
begin
declare Lcg [concept_extraction]
ML \<open>Blocks.check_level \<^context> "Lcg in the block, before the deletion" (true, false) Blocks.of_Lcg\<close>
declare Lcg [concept_extraction del]
ML \<open>Blocks.check_level \<^context> "Lcg in the block, after the deletion" (false, false) Blocks.of_Lcg\<close>
end

text \<open>G2 on a level (plan 3 and 6): Ecg, declared before the block, stores comm_monoid (un zkm)
  and semigroup zks at the level's fact cg zk; then comm_monoid (un zkm) itself comes in, by a
  later notes.  It is not new on the level, but there only by Ecg, so its list is activated
  (4.0) and semigroup zks is given too.  Ecg deleted in the block: what was given keeps both.
  Then the other order: the fact first, which gives semigroup zks; Ecg declared in the block;
  after the deletion what was given keeps both\<close>

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk notes un_fact = cmuk
begin
ML \<open>Blocks.check_level \<^context> "G2, Ecg first, before the deletion" (true, true) Blocks.of_Ecg\<close>
declare Ecg [concept_intro del]
ML \<open>Blocks.check_level \<^context> "G2, Ecg first, after the deletion" (true, true) Blocks.of_Ecg\<close>
end

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk notes un_fact = cmuk
begin
declare Ecg [concept_intro]
ML \<open>Blocks.check_level \<^context> "G2, Ecg last, before the deletion" (true, true) Blocks.of_Ecg\<close>
declare Ecg [concept_intro del]
ML \<open>Blocks.check_level \<^context> "G2, Ecg last, after the deletion" (true, true) Blocks.of_Ecg\<close>
end

text \<open>A block with an assumption: Ecg, declared before it, is deleted in it by its exported
  form, which the theory has not.  The theory keeps Ecg, and so does the level\<close>

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] fixes M :: "int monoid" assumes m: "comm_monoid M"
  notes zk_fact = cg_zk
begin
declare Ecg [concept_intro del]
ML \<open>Blocks.check_level \<^context> "a block with an assumption, Ecg before it" (true, true) Blocks.of_Ecg\<close>
end

text \<open>Nested blocks: Ecg, which the theory keeps from the block above, deleted in the inner
  block.  The outer level, a stored target meanwhile, takes back too\<close>

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk
begin
context fixes N :: "int monoid"
begin
declare Ecg [concept_intro del]
ML \<open>Blocks.check_level \<^context> "nested blocks, the inner level" (false, false) Blocks.of_Ecg\<close>
end
ML \<open>Blocks.check_level \<^context> "nested blocks, the outer level after the inner block" (false, false) Blocks.of_Ecg\<close>
end

text \<open>Ecg declared again after its deletion in the block completes the level again\<close>

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk
begin
declare Ecg [concept_intro del]
ML \<open>Blocks.check_level \<^context> "Ecg deleted in the block" (false, false) Blocks.of_Ecg\<close>
declare Ecg [concept_intro]
ML \<open>Blocks.check_level \<^context> "Ecg declared again in the block" (true, true) Blocks.of_Ecg\<close>
end

declare Ecg [concept_intro del]

text \<open>Two forward-acting rules that store the same entries, Lcg and Lcg2, declared before the
  block: Lcg deleted in it, Lcg2 keeps them; Lcg2 deleted too, they go\<close>

declare Lcg [concept_intro] and Lcg2 [concept_intro]

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk
begin
ML \<open>Blocks.check_level \<^context> "Lcg and Lcg2, before the deletions" (true, false) Blocks.of_Lcg\<close>
declare Lcg [concept_intro del]
ML \<open>Blocks.check_level \<^context> "Lcg and Lcg2, Lcg deleted" (true, false) Blocks.of_Lcg\<close>
declare Lcg2 [concept_intro del]
ML \<open>
  val _ = Blocks.check_level \<^context> "Lcg and Lcg2, both deleted" (false, false) Blocks.of_Lcg;
  val _ = Blocks.check_index \<^context> "Lcg and Lcg2, both deleted";
\<close>
end

text \<open>An item rule of cgu reaches comm_monoid (un (group.monoid zn)) from the level's fact cgu zn:
  the item is not stored, only filed as a concept fact of the context.  The deletion of another
  rule, Ecg, writes nothing there\<close>

axiomatization zn :: "int group"
lemma cgu_zn: "cgu zn" sorry

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes zn_fact = cgu_zn
begin
ML \<open>Blocks.check_level \<^context> "an item rule's filing, before a deletion" (false, true)
  ["comm_monoid (un (group.monoid zn))"]\<close>
declare Ecg [concept_intro del]
ML \<open>Blocks.check_level \<^context> "an item rule's filing, after the deletion of Ecg" (false, true)
  ["comm_monoid (un (group.monoid zn))"]\<close>
end

text \<open>A rule of the table declared concept_intro! by a notes of the block, and Lcg declared in
  the block, which stores the same entry there: after Lcg is deleted the entry keeps the marks of
  the declaration, which is filed under what was given (block_deletion_plan.md 4.2)\<close>

lemma cgu_zk_cm: "cgu zk \<Longrightarrow> comm_monoid (un zkm)" sorry

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk
  notes cm_rule = cgu_zk_cm [concept_intro!]
begin
declare Lcg [concept_extraction]
ML \<open>
  val s = "cgu zk \<Longrightarrow> comm_monoid (un zkm)";
  val seen = Blocks.marks \<^context> s;
  val _ = Blocks.marks_before := seen;
  val _ = S1.pass \<^theory>
    (case seen of SOME (Concept_Reasoner.Safe_By_User, true, _) => true | _ => false)
    ["the marks of a declaration, before the deletion of Lcg", s, Blocks.print_marks seen];
\<close>
declare Lcg [concept_extraction del]
ML \<open>
  val s = "cgu zk \<Longrightarrow> comm_monoid (un zkm)";
  val seen = Blocks.marks \<^context> s;
  val _ = S1.pass \<^theory> (is_some seen andalso seen = ! Blocks.marks_before)
    ["the marks of a declaration, after the deletion of Lcg", s, Blocks.print_marks seen];
\<close>
end

text \<open>A fact capped on a level and taken in again at a higher limit (block_deletion_plan.md 4.2,
  4.3).  The instance su of group in cgu takes the fact group (cgu.su zk Hk) apart into cgu zk,
  whose list reaches what Ecg stores at cg zk.  That fact is a node below the fact handed over,
  the relation rgr (cgu.su zk Hk), for at the fact itself the taking apart begins whatever the
  limit.  At the limit 1 it is refused and the fact handed over is capped, after Ecg stored
  them.  Taken in again at the limit 100 in a nested block before Ecg is deleted there, the fact
  reaches them by what was given, which keeps them.  Taken in again only after the deletion, it
  puts them anew: they have left its snapshot too\<close>

concept_instance (in cgu) su: group
  where carrier = "H" (transparent)
    mult = "semigroup.mult (monoid.semigroup (group.monoid \<S>))" (transparent)
    one = "monoid.one (group.monoid \<S>)" (transparent)
    inv = "group.inv \<S>" (transparent)
  for H :: "'a set"
  sorry

axiomatization Hk :: "int set" and rgr :: "'a group \<Rightarrow> bool"
  where rgr_group: "rgr G \<Longrightarrow> group G"
lemma gsu: "rgr (cgu.su zk Hk)" sorry
lemma gsu_any: "rgr (cgu.su zk H)" for H :: "int set" sorry

declare rgr_group [concept_extraction]

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk
  notes [[concept_extraction_limit = 1]] notes su_fact = gsu
begin
ML \<open>Blocks.note_level \<^context> "a capped fact, at the limit 1" ["cgu zk"]\<close>
context notes [[concept_extraction_limit = 100]] notes su_again = gsu
begin
ML \<open>Blocks.check_level \<^context> "a capped fact taken in again, before the deletion" (true, true)
  ("cgu zk" :: Blocks.of_Ecg)\<close>
declare Ecg [concept_intro del]
ML \<open>Blocks.check_level \<^context> "a capped fact taken in again, after the deletion" (true, true)
  Blocks.of_Ecg\<close>
end
end

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk
  notes [[concept_extraction_limit = 1]] notes su_fact = gsu
begin
declare Ecg [concept_intro del]
ML \<open>Blocks.check_level \<^context> "a capped fact, the deletion before it is taken in again"
  (false, false) Blocks.of_Ecg\<close>
context notes [[concept_extraction_limit = 100]] notes su_again = gsu
begin
ML \<open>Blocks.check_level \<^context> "a capped fact taken in again after the deletion" (true, true)
  Blocks.of_Ecg\<close>
end
end

text \<open>The snapshot of a capped fact has the notes of the facts capped before it, each with its own
  snapshot.  The deletion reads the snapshot of each fact once; were those inside a snapshot
  read too, these thirty facts would take 2^30 steps.  The last fact taken in again puts the
  entries anew, as above\<close>

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk
  notes [[concept_extraction_limit = 1]] notes su_facts =
    gsu_any[of "{0}"] gsu_any[of "{1}"] gsu_any[of "{2}"] gsu_any[of "{3}"]
    gsu_any[of "{4}"] gsu_any[of "{5}"] gsu_any[of "{6}"] gsu_any[of "{7}"]
    gsu_any[of "{8}"] gsu_any[of "{9}"] gsu_any[of "{10}"] gsu_any[of "{11}"]
    gsu_any[of "{12}"] gsu_any[of "{13}"] gsu_any[of "{14}"] gsu_any[of "{15}"]
    gsu_any[of "{16}"] gsu_any[of "{17}"] gsu_any[of "{18}"] gsu_any[of "{19}"]
    gsu_any[of "{20}"] gsu_any[of "{21}"] gsu_any[of "{22}"] gsu_any[of "{23}"]
    gsu_any[of "{24}"] gsu_any[of "{25}"] gsu_any[of "{26}"] gsu_any[of "{27}"]
    gsu_any[of "{28}"] gsu_any[of "{29}"]
begin
ML \<open>\<^assert> (length (#capped (Concept_Reasoner.destruction_state \<^context>)) = 30)\<close>
declare Ecg [concept_intro del]
ML \<open>Blocks.check_level \<^context> "thirty capped facts, after the deletion" (false, false)
  Blocks.of_Ecg\<close>
context notes [[concept_extraction_limit = 100]] notes su_again = gsu_any[of "{29}"]
begin
ML \<open>Blocks.check_level \<^context> "the last of thirty capped facts taken in again" (true, true)
  Blocks.of_Ecg\<close>
end
end

text \<open>Requirement 3 of block_deletion_plan.md 1 where the theory covers the entries (fixture (c)
  of 6): cmuk gives the theory comm_monoid (un zkm) and semigroup zks.  At the level's fact cg zk
  Ecg alone puts them, covered: the level writes no entry, but files them as concept facts of the
  context.  After Ecg is deleted in the block those rows go, though the theory keeps the entries:
  a goal with a schematic variable, of the type of zkm, gets its value from them before the
  deletion and none after it.  Last but for the locale, for the theory keeps what cmuk gives\<close>

declare cmuk [extract_concepts]
declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes zk_fact = cg_zk
begin
ML \<open>
  val _ = Blocks.check_level \<^context> "covered by the theory, before the deletion" (true, true)
    Blocks.of_Ecg;
  val _ = Blocks.check_goal \<^context> "covered by the theory, before the deletion"
    "comm_monoid (un (?M :: int monoid))" (SOME "comm_monoid (un zkm)");
\<close>
declare Ecg [concept_intro del]
ML \<open>
  val _ = Blocks.check_level \<^context> "covered by the theory, after the deletion" (true, false)
    Blocks.of_Ecg;
  val _ = Blocks.check_goal \<^context> "covered by the theory, after the deletion"
    "comm_monoid (un (?M :: int monoid))" NONE;
\<close>
end

text \<open>A block in a locale: its working level speaks, for the declaration reaches the theory
  only through the interpretation of LL, as a rule with the block's assumption as a premise
  (32.7); a warning only, and the layer is not completed\<close>

context LL
begin
context notes [[auto_concept_extraction]] fixes M :: "int monoid" assumes m: "comm_monoid M"
begin
declare Lc [concept_intro]
ML \<open>Blocks.check \<^context> "M" "block in a locale" false\<close>
end
end

ML \<open>S1.finish \<^theory>\<close>

end
