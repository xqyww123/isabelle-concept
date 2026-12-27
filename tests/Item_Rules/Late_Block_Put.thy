(*The rule at the put on the levels of a block (block_deletion_plan.md 4.0, 4.2 and 6; 32.7 of
  CONCEPT_DESIGN_B_REASONING.md): the part of the theory does not cover an entry that it has
  only by rules of the two kinds, directly or through completions, so a level writes it, and a
  fact of the first stage among such entries is activated as a new entry is.  What a level's own
  facts give then stays where such a rule is deleted in the block, declared before the block or
  in it, and a newly opened block holds no more.  With the checks of a level of Late_Blocks*)
theory Late_Block_Put
  imports Late_Put_World
begin

ML \<open>S1.start \<^theory>\<close>

ML \<open>
structure Put_Blocks =
struct

(*the entries of the contextual part of the level ctxt and the rows of its concept facts, each
  with whether it is the row of a stated fact, sorted*)
fun all_contents ctxt =
  let val {entries, facts} = Concept_Reasoner.contextual_contents ctxt in
    (sort Term_Ord.fast_term_ord entries,
     sort (prod_ord bool_ord (prod_ord Term_Ord.fast_term_ord Term_Ord.fast_term_ord)) facts)
  end;

fun eq_row ((stated, (F, W)), (stated', (F', W'))) =
  stated = stated' andalso F aconv F' andalso W aconv W';

(*the same with the rows that context_facts offers: not a given row whose key has a stated row
  (the facts given, less those whose key has a usable stated row; no masks here)*)
fun contents ctxt =
  let val (es, fs) = all_contents ctxt in
    (es, fs |> filter_out (fn (stated, key) => not stated andalso member eq_row fs (true, key)))
  end;

(*the contents of a level, for a check in another block*)
val seen = Unsynchronized.ref ([]: term list, []: (bool * (term * term)) list);

(*the contents in the first and not in the second, as text*)
fun apart ctxt (es, fs) (es', fs') =
  commas (map (S1.show ctxt) (subtract (op aconv) es' es)) ^ "; rows " ^
  commas (fs |> filter_out (member eq_row fs') |> map (fn (stated, (F, W)) =>
    (if stated then "stated " else "given ") ^ S1.show ctxt F ^ " at " ^ S1.show ctxt W));

(*the marks of the entry given as text on the level ctxt, noted before a deletion and kept for
  check_marks*)
fun note_marks ctxt label s =
  let val seen = Blocks.marks ctxt s in
    Blocks.marks_before := seen;
    Late.note_line (Proof_Context.theory_of ctxt) [label, s, Blocks.print_marks seen]
  end;

(*the marks of the entry given as text on several levels, each under its label, for one check*)
val marks_seen =
  Unsynchronized.ref ([]: (string * (Concept_Reasoner.safety * bool * Thm_Name.T) option) list);
fun see_marks ctxt label s =
  Unsynchronized.change marks_seen (fn seen => seen @ [(label, Blocks.marks ctxt s)]);

(*a check that the entry given as text has on the level ctxt the marks noted before, those of a
  declaration by the user, and the mark expected where one is*)
fun check_marks ctxt label s expected =
  let val seen = Blocks.marks ctxt s in
    S1.pass (Proof_Context.theory_of ctxt)
      (is_some seen andalso seen = ! Blocks.marks_before andalso
        (case seen of
          SOME (safety, user, _) => user andalso forall (fn e => e = safety) (the_list expected)
        | NONE => false))
      [label, s, Blocks.print_marks seen, "before: " ^ Blocks.print_marks (! Blocks.marks_before)]
  end;

end
\<close>

text \<open>G1 (b) (plan 6): the level's fact is comm_monoid (un zm) itself, which the theory has only
  by Ecg.  The level writes it, not new, and activates it as a new entry (4.0): semigroup zs, an
  item of its list that the theory has only by Ecg too, is written under what was given.  After
  Ecg is deleted in the block the level holds both\<close>

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes un_fact = cmun
begin
ML \<open>Blocks.check_level \<^context> "G1 (b), before the deletion" (true, true) Blocks.on_zq\<close>
declare Ecg [concept_intro del]
ML \<open>Blocks.check_held \<^context> "G1 (b), after the deletion" true Blocks.on_zq\<close>
end

text \<open>Relations whose extraction rules give the facts of three tests below as nodes below the fact
  handed over, where the limit can stop work: at the fact itself every step begins whatever the
  limit\<close>

axiomatization rmo :: "'a monoid \<Rightarrow> bool" and rcm :: "'a monoid \<Rightarrow> bool"
  where rmo_monoid: "rmo M \<Longrightarrow> monoid M" and rcm_cm: "rcm M \<Longrightarrow> comm_monoid M"

axiomatization where rmo_zm: "rmo (comm_monoid.msub (un zm) Hm)" and rcm_zm: "rcm (un zm)"

declare rmo_monoid [concept_extraction] and rcm_cm [concept_extraction]

text \<open>A fact capped on a level whose fact comes by notes, Ecg declared before the block, taken in
  again at a higher limit (4.2): rmo_zm, whose product is monoid (comm_monoid.msub (un zm) Hm).
  Its continuation takes the instance term of that product apart into comm_monoid (un zm), a
  fact of the first stage that the theory has only by Ecg, written and activated with
  semigroup zs.  The merge takes in what the run added; after Ecg is deleted in the block the
  level holds both\<close>

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes [[concept_extraction_limit = 1]]
  notes msub_fact = rmo_zm
begin
ML \<open>
  val key = S1.prop \<^context> "rmo (comm_monoid.msub (un zm) Hm)";
  val {capped, ...} = Concept_Reasoner.destruction_state \<^context>;
  val _ = S1.pass \<^theory> (exists (fn (key', n) => key' aconv key andalso n = 1) capped)
    ["a capped fact taken in again", "the fact is capped at the limit 1",
     "capped: " ^
       commas (map (fn (key', n) => S1.show \<^context> key' ^ " at " ^ string_of_int n) capped)];
\<close>
context notes [[concept_extraction_limit = 100]] notes msub_again = rmo_zm
begin
ML \<open>Blocks.check_level \<^context> "a capped fact taken in again, before the deletion"
  (true, true) Blocks.on_zq\<close>
declare Ecg [concept_intro del]
ML \<open>Blocks.check_held \<^context> "a capped fact taken in again, after the deletion" true
  Blocks.on_zq\<close>
end
end

text \<open>register_rule's marks in a block whose facts come by notes (4.2): cmun noted
  concept_intro!, whose own entry the theory has only by Ecg, declared before the block.  After
  Ecg is deleted in the block the entry keeps the marks it had before: the fact has no premises,
  so the row of its taking in, safe by the system, joins the declaration's and is the stronger\<close>

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes un_rule = cmun [concept_intro!]
begin
ML \<open>Put_Blocks.note_marks \<^context> "the marks of a declaration, before the deletion of Ecg"
  "comm_monoid (un zm)"\<close>
declare Ecg [concept_intro del]
ML \<open>Put_Blocks.check_marks \<^context> "the marks of a declaration, after the deletion of Ecg"
  "comm_monoid (un zm)" NONE\<close>
end

text \<open>Requirement 4 of block_deletion_plan.md 1, as contents: with Ecg declared before the block
  and in it, the level whose fact is cgu zq holds after the deletion the same entries and
  concept facts.  Requirement 5: a block opened after the deletion with the same notes holds
  nothing that the level does not hold\<close>

declare Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes zq_fact = cgu_zq
begin
declare Ecg [concept_intro del]
ML \<open>Put_Blocks.seen := Put_Blocks.contents \<^context>\<close>
end

context notes [[auto_concept_extraction]] notes zq_fact = cgu_zq
begin
declare Ecg [concept_intro]
declare Ecg [concept_intro del]
ML \<open>
  val seen as (es, fs) = ! Put_Blocks.seen;
  val now as (es', fs') = Put_Blocks.contents \<^context>;
  val _ = S1.pass \<^theory>
    (eq_list (op aconv) (es, es') andalso eq_list Put_Blocks.eq_row (fs, fs'))
    ["requirement 4", "with Ecg in the block, the contents of the level with Ecg before it",
     "only here: " ^ Put_Blocks.apart \<^context> now seen,
     "only there: " ^ Put_Blocks.apart \<^context> seen now];
\<close>
end

context notes [[auto_concept_extraction]] notes zq_fact = cgu_zq
begin
ML \<open>
  val seen as (es, fs) = ! Put_Blocks.seen;
  val now as (es', fs') = Put_Blocks.contents \<^context>;
  val _ = S1.pass \<^theory>
    (subset (op aconv) (es', es) andalso subset Put_Blocks.eq_row (fs', fs))
    ["requirement 5", "a block opened after the deletion holds nothing that the level does not",
     "only here: " ^ Put_Blocks.apart \<^context> now seen];
  val _ = Late.note_line \<^theory>
    ["requirement 5", "only in the level: " ^ Put_Blocks.apart \<^context> seen now];
\<close>
end

text \<open>The case of a rule of the table, listed (block_deletion_plan.md 6 and 8; B 32.7 and item 35
  of B 39), pinned: cgu_zk_cm, declared concept_intro in the theory, covers its own entry where a
  level puts the same fact, which a block notes; the level never writes it, so after cgu_zk_cm
  is deleted in the block entries_for finds no entry for it there.  Handing the fact over again
  does nothing: the level has it in its set of facts taken in.  A block opened after the deletion
  with the same notes has the entry\<close>

declare cgu_zk_cm [concept_intro]

context notes [[auto_concept_extraction]] notes zk_rule = cgu_zk_cm
begin
ML \<open>Blocks.check_level \<^context> "a rule of the table, before its deletion" (true, false)
  ["cgu zk \<Longrightarrow> comm_monoid (un zkm)"]\<close>
declare cgu_zk_cm [concept_intro del]
ML \<open>
  val s = "cgu zk \<Longrightarrow> comm_monoid (un zkm)";
  val _ = Blocks.check_level \<^context> "a rule of the table, after its deletion" (false, false) [s];
  val again = Concept_Reasoner.extract_concepts [@{thm cgu_zk_cm}] \<^context>;
  val _ = Blocks.check_level again "a rule of the table, handed over again" (false, false) [s];
\<close>
end

context notes [[auto_concept_extraction]] notes zk_rule = cgu_zk_cm
begin
ML \<open>Blocks.check_level \<^context> "a rule of the table, a block opened after the deletion"
  (true, false) ["cgu zk \<Longrightarrow> comm_monoid (un zkm)"]\<close>
end

text \<open>Through a completion (Late_Put_World): Lt stores
  cmt (group.monoid ?x) \<Longrightarrow> cmu (tz (group.monoid ?x)) and the item of cmu below it, which zq
  completes to G, cmt zm \<Longrightarrow> cmu (tz zm), and G', cmu (tz zm) \<Longrightarrow> csg (sy (tz zm)), the item
  that an activation of G stores.  The theory has G only by Lt, so it does not cover it on a
  level\<close>

declare Lt [concept_intro]

ML \<open>
  val through_completion = ["cmt zm \<Longrightarrow> cmu (tz zm)", "cmu (tz zm) \<Longrightarrow> csg (sy (tz zm))"];
  val _ =
    let
      val ctxt = Proof_Context.init_global \<^theory>;
      val p = S1.prop ctxt (hd through_completion);
      val lt = Concept_Reasoner.rule_prop @{thm Lt};
      val only_lt =
        (case Concept_Reasoner.entry_sources \<^theory> p of
          SOME {rules, given, completions_of} =>
            not given andalso forall (fn r => r aconv lt) rules andalso
            not (null rules andalso null completions_of)
        | NONE => false);
    in
      S1.pass \<^theory> only_lt
        ["through a completion", "the theory has G only by Lt, directly or through completions",
         Late.entry_line ctxt p]
    end;
\<close>

text \<open>register_rule's marks as the plan names them (6): G, a fact with a premise, whose own
  entry the theory has only from Lt, noted concept_intro!, Lt declared before the block.  The row
  of its taking in is unsafe, so safe by the user is what survives the deletion of Lt\<close>

context notes [[auto_concept_extraction]] notes g_rule = gt [concept_intro!]
begin
ML \<open>Put_Blocks.note_marks \<^context> "the marks of a declaration, before the deletion of Lt"
  (hd through_completion)\<close>
declare Lt [concept_intro del]
ML \<open>Put_Blocks.check_marks \<^context> "the marks of a declaration, after the deletion of Lt"
  (hd through_completion) (SOME Concept_Reasoner.Safe_By_User)\<close>
end

text \<open>G1 through a completion, and the level's trigger through it (plan 6; O2 section 10): the
  level's fact is G, written and activated, which writes G'.  With Lt declared before the block
  and in it, after the deletion the level holds both\<close>

declare Lt [concept_intro]

context notes [[auto_concept_extraction]] notes g_fact = gt
begin
ML \<open>Blocks.check_level \<^context> "through a completion, Lt before the block, before the deletion"
  (true, false) through_completion\<close>
declare Lt [concept_intro del]
ML \<open>Blocks.check_held \<^context> "through a completion, Lt before the block, after the deletion"
  false through_completion\<close>
end

context notes [[auto_concept_extraction]] notes g_fact = gt
begin
declare Lt [concept_intro]
declare Lt [concept_intro del]
ML \<open>Blocks.check_held \<^context> "through a completion, Lt in the block, after the deletion"
  false through_completion\<close>
end

text \<open>A mark that the theory has only by a rule of the two kinds does not cover a put (code review
  ruling 5; 4.0; B 32.7 as amended).  cmun declared concept_intro, unsafe, and Ecg, which gives
  comm_monoid (un zm) safe by the system, declared before the block whose notes give cmun: the
  joined mark is as strong as the put's only by Ecg, so the level writes the entry.  After Ecg is
  deleted in the block, the level holds it safe by the system, as a level where Ecg is declared
  and deleted inside the block does, and a newly opened one\<close>

declare cmun [concept_intro] and Ecg [concept_intro]

context notes [[auto_concept_extraction]] notes un_fact = cmun
begin
declare Ecg [concept_intro del]
ML \<open>Put_Blocks.see_marks \<^context> "Ecg before the block" "comm_monoid (un zm)"\<close>
end

context notes [[auto_concept_extraction]] notes un_fact = cmun
begin
declare Ecg [concept_intro]
declare Ecg [concept_intro del]
ML \<open>Put_Blocks.see_marks \<^context> "Ecg in the block" "comm_monoid (un zm)"\<close>
end

context notes [[auto_concept_extraction]] notes un_fact = cmun
begin
ML \<open>
  val _ = Put_Blocks.see_marks \<^context> "a block opened after" "comm_monoid (un zm)";
  val seen = ! Put_Blocks.marks_seen;
  val _ = S1.pass \<^theory>
    (forall (fn (_, marks) =>
        (case marks of SOME (Concept_Reasoner.Safe_By_System, _, _) => true | _ => false))
      seen)
    ("the mark of comm_monoid (un zm) after the deletion of Ecg, safe by the system in each" ::
      map (fn (label, marks) => label ^ ": " ^ Blocks.print_marks marks) seen);
\<close>
end

declare cmun [concept_intro del]

text \<open>The again path through the rule at the put (code review ruling 1; 4.2): Ecg, Lt and the
  forward-use rule fv declared before the block.  rcm_zm handed over at a low limit: its first
  run finds comm_monoid (un zm), its product, which the theory has only by Ecg, and activates it
  (4.0).  There fv makes the batch of the activation counted, and the limit refuses the batch,
  Lt's rows with it, work named under comm_monoid (un zm); the fact handed over is capped.
  Taken in again at the limit 100, the private run starts from the rows of the snapshot, so that
  it activates the entry again and the batch is done: the level then holds what a level that
  takes the fact in at 100 holds, among it Lt's product on un zm.  The setup is found by the
  limit and checked\<close>

declare Ecg [concept_intro] and Lt [concept_intro] and fv [concept_extraction]

context notes [[auto_concept_extraction]]
begin
ML \<open>
  local
    val ctxt0 = \<^context>;
    val entry = S1.prop ctxt0 "comm_monoid (un zm)";
    val fact = S1.prop ctxt0 "rcm (un zm)";
    fun at n = Concept_Reasoner.extract_concepts @{thms rcm_zm} o
      Config.put Concept_Reasoner.extraction_limit n;
    (*the fact capped, with work stopped under the entry*)
    fun set_up ctxt =
      let val {capped, stopped} = Concept_Reasoner.destruction_state ctxt in
        exists (fn (key, _) => key aconv fact) capped andalso
        exists (fn (_, names) => member (op aconv) names entry) stopped
      end;
    val first =
      (1 upto 10) |> get_first (fn n =>
        let val ctxt = at n ctxt0 in if set_up ctxt then SOME (n, ctxt) else NONE end);
    val label = "the again path through the rule at the put";
  in
    val _ = S1.pass \<^theory> (is_some first)
      [label, "the setup: rcm (un zm) capped, with work stopped under comm_monoid (un zm), " ^
        "at the limit " ^
        (case first of SOME (n, _) => string_of_int n | NONE => "none up to 10")];
    val _ = first |> Option.app (fn (_, capped) =>
      let
        val again = at 100 capped;
        val (a, f) = (Put_Blocks.contents again, Put_Blocks.contents (at 100 ctxt0));
        val product = S1.prop ctxt0 "cmu (tz (un zm))";
        val written =
          #entries (Concept_Reasoner.contextual_contents again)
          |> filter (fn p => Logic.strip_imp_concl p aconv product);
        val found =
          Concept_Reasoner.entries_for again product
          |> exists (fn {rule, ...} => member (op aconv) written (Thm.prop_of rule));
      in
        S1.pass \<^theory>
          (eq_list (op aconv) (#1 a, #1 f) andalso eq_list Put_Blocks.eq_row (#2 a, #2 f))
          [label, "taken in again at 100, the contents of a level that takes it in at 100",
           "only again: " ^ Put_Blocks.apart ctxt0 a f,
           "only at 100: " ^ Put_Blocks.apart ctxt0 f a];
        S1.pass \<^theory> found
          [label, "Lt's product on un zm is written on the level and entries_for finds it",
           commas (map (S1.show ctxt0) written)]
      end);
  end;
\<close>
end

text \<open>The snapshot of a capped fact at a deletion (code review, re-review of ruling 1; 4.3):
  the level's activation of cg zgp has Ecg store comm_monoid (un zmp) and semigroup zsp there,
  with Rule Ecg as their only rows.  cm_zmp, handed over at the limit 1, gives
  comm_monoid (un zmp), writes Given there, activates it by the trigger, and the limit refuses
  the batch of fv and Lt; the fact handed over is capped.  Ecg deleted in the block: the level
  keeps both places by Given, and they leave the rows and the contextual part of the snapshot,
  which was taken before.  Taken in again at the limit 100, the private run finds
  comm_monoid (un zmp) new and does the batch: the level holds what a block opened at 100 after
  the deletion holds\<close>

lemma cm_zmp: "rcm (un zmp)" sorry

context notes [[auto_concept_extraction]] notes zgp_fact = cg_zgp
  notes [[concept_extraction_limit = 1]] notes zmp_fact = cm_zmp
begin
ML \<open>
  val entry = S1.prop \<^context> "comm_monoid (un zmp)";
  val fact = S1.prop \<^context> "rcm (un zmp)";
  val {capped, stopped} = Concept_Reasoner.destruction_state \<^context>;
  val _ = S1.pass \<^theory>
    (exists (fn (key, _) => key aconv fact) capped andalso
      exists (fn (_, names) => member (op aconv) names entry) stopped)
    ["the snapshot at a deletion",
     "the setup: rcm (un zmp) capped at the limit 1, with work stopped under " ^
       "comm_monoid (un zmp)"];
\<close>
declare Ecg [concept_intro del]
ML \<open>Blocks.check_level \<^context> "the snapshot at a deletion, after the deletion of Ecg"
  (true, true) ["comm_monoid (un zmp)", "semigroup zsp"]\<close>
context notes [[concept_extraction_limit = 100]] notes zmp_again = cm_zmp
begin
ML \<open>
  val _ = Put_Blocks.seen := Put_Blocks.contents \<^context>;
  (*Ecg's put in the activation of cg zgp filed a given row at comm_monoid (un zmp), which its
    place keeps; no stated row stands beside it, cm_zmp being the relation, so it is offered*)
  val _ = Late.note_line \<^theory>
    ["the snapshot at a deletion", "the rows of the level that context_facts does not offer: " ^
      Put_Blocks.apart \<^context> (Put_Blocks.all_contents \<^context>) (! Put_Blocks.seen)];
  val product = S1.prop \<^context> "cmu (tz (un zmp))";
  val written =
    #entries (Concept_Reasoner.contextual_contents \<^context>)
    |> filter (fn p => Logic.strip_imp_concl p aconv product);
  val found =
    Concept_Reasoner.entries_for \<^context> product
    |> exists (fn {rule, ...} => member (op aconv) written (Thm.prop_of rule));
  val _ = S1.pass \<^theory> found
    ["the snapshot at a deletion", "Lt's product on un zmp is written on the level and " ^
      "entries_for finds it", commas (map (S1.show \<^context>) written)];
\<close>
end
end

context notes [[auto_concept_extraction]] notes zgp_fact = cg_zgp
  notes [[concept_extraction_limit = 100]] notes zmp_fact = cm_zmp
begin
ML \<open>
  val seen as (es, fs) = ! Put_Blocks.seen;
  val now as (es', fs') = Put_Blocks.contents \<^context>;
  val _ = S1.pass \<^theory>
    (eq_list (op aconv) (es, es') andalso eq_list Put_Blocks.eq_row (fs, fs'))
    ["the snapshot at a deletion",
     "taken in again at 100 after the deletion, the contents of a block opened at 100",
     "only again: " ^ Put_Blocks.apart \<^context> seen now,
     "only in the block: " ^ Put_Blocks.apart \<^context> now seen];
\<close>
end

declare Lt [concept_intro del] and fv [concept_extraction del]

text \<open>Control: a completion of an entry that has what was given stays covered.  cmun handed
  over in the theory, uz fed as a concept's equation: the theory has comm_monoid zu as the
  completion of comm_monoid (un zm), which stays; a level whose fact is comm_monoid zu writes no
  entry for it.  Last, for the theory keeps what cmun gives\<close>

declare Ecg [concept_intro]
declare cmun [extract_concepts]
setup \<open>S1.feed (Concept_Reasoner.Concept_Definition "uz") @{thms uz}\<close>

context notes [[auto_concept_extraction]] notes zu_fact = cmzu
begin
ML \<open>
  val p = S1.prop \<^context> "comm_monoid zu";
  val {entries, ...} = Concept_Reasoner.contextual_contents \<^context>;
  val _ = S1.pass \<^theory>
    (member (op aconv) (Concept_Reasoner.theory_propositions \<^theory>) p andalso
      not (member (op aconv) entries p))
    ["a completion of an entry that stays", "comm_monoid zu",
     "the theory has it, the level writes no entry"];
\<close>
end

ML \<open>S1.finish \<^theory>\<close>

end
