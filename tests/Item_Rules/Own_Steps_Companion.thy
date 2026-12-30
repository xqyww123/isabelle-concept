(*A stated fact whose key has premises and is not its entry (CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md
  3.2 and 4, place 4): the item kt zmk \<Longrightarrow> ka ki of Late_Put_World, whose entry is its companion
  kt zmk \<Longrightarrow> kb ki.  A stored item is strengthened first (CONCEPT_STRENGTHEN_FIRST_PLAN.md 1.1,
  OS12): the batch at the item and its further work are at the entry that the table holds in its
  place, the companion, and the limit stops them at the companion's stand-in kb ki \<Longrightarrow> kb ki and
  at the companion.  Place 4 takes the key of a stated fact, its entries and the stand-in of any of
  these with premises: the item and the companion handed over continue both.  The companion's own
  batch, a step at the fact itself, begins whatever the limit (3.2 item 3).  The other effects of
  OS12: first, before Lk and fk, a fact that a rule gives, in whose place the companion is; after
  them, at the level of a theory; one stopped batch for the item; a stronger fact below a view; a
  forward-use rule not applied where the table has the stronger fact*)
theory Own_Steps_Companion
  imports Late_Put_World
begin

ML_file "../thread_messages.ML"

ML \<open>S1.start \<^theory>\<close>

ML \<open>
structure Comp =
struct

(*s handed over in ctxt at the limit n, under the trace: the context, the entries that the
  hand-over adds, and its warnings*)
fun at n s ctxt =
  let
    val ctxt1 =
      ctxt |> Config.put Concept_Reasoner.extraction_limit n
      |> Config.put Concept_Reasoner.extraction_trace true;
    val (ths, ctxt2) = Assumption.add_assumes [Thm.cterm_of ctxt1 (S1.prop ctxt1 s)] ctxt1;
    val earlier = #entries (Concept_Reasoner.contextual_contents ctxt2);
    val (ctxt3, said) =
      Thread_Messages.warnings (fn () => Concept_Reasoner.extract_concepts ths ctxt2);
    val new = subtract (op aconv) earlier (#entries (Concept_Reasoner.contextual_contents ctxt3));
  in (ctxt3, new, said) end;
fun pieces ctxt = #stopped (Concept_Reasoner.destruction_state ctxt);
fun piece_at key ctxt =
  exists (fn (key', _) => key' aconv S1.prop ctxt key) (pieces ctxt);
fun named_under name ctxt =
  forall (fn (_, names) => member (op aconv) names (S1.prop ctxt name)) (pieces ctxt);
fun capped s ctxt =
  is_some
    (AList.lookup (op aconv) (#capped (Concept_Reasoner.destruction_state ctxt)) (S1.prop ctxt s));
fun said prefix ws = exists (String.isPrefix prefix) ws;
val line = "concept extraction stopped at its limit";
fun adds ctxt new s =
  let val q = Concept_Reasoner.canonical (S1.prop ctxt s)
  in exists (fn p => Concept_Reasoner.canonical p aconv q) new end;
fun print_pieces ctxt =
  "pieces: " ^ commas (map (fn (key, names) =>
    S1.show ctxt key ^ " under " ^ commas (map (S1.show ctxt) names)) (pieces ctxt));
fun print_new ctxt new = "new entries: " ^ commas (map (S1.show ctxt) new);
val (item, companion, stand_in) =
  ("kt zmk \<Longrightarrow> ka ki", "kt zmk \<Longrightarrow> kb ki", "kb ki \<Longrightarrow> kb ki");
val kb_item = "kt zmk \<Longrightarrow> csg zsk";

(*the lines of the trace among the warnings ws that begin so; and that line on s, as the trace
  prints it*)
fun trace_lines prefix ws = filter (String.isPrefix prefix) (maps split_lines ws);
fun trace_line ctxt prefix s =
  prefix ^ Protocol_Message.clean_output (Syntax.string_of_term ctxt (S1.prop ctxt s));

(*In a theory: the theorem of this name handed over to thy at the limit n, under the trace: the
  theory and its warnings; the pieces of work that the theory keeps and those begun, by their
  kinds and keys*)
fun declare n name thy =
  let
    val thy1 =
      thy |> Config.put_global Concept_Reasoner.extraction_limit n
      |> Config.put_global Concept_Reasoner.extraction_trace true;
  in Thread_Messages.warnings (fn () => Put.extracted (Global_Theory.get_thm thy1 name) thy1) end;
fun kept thy =
  map (fn {kind, key, ...} => (kind, key)) (#pieces (Concept_Reasoner.stored_work thy));
fun begun thy = #begun (Concept_Reasoner.stored_work thy);
(*every piece that the theory keeps is begun*)
fun all_begun thy = subset (eq_pair (op =) (op aconv)) (kept thy, begun thy);
fun kept_at thy kind s =
  member (eq_pair (op =) (op aconv)) (kept thy)
    (kind, Concept_Reasoner.canonical (S1.prop (Proof_Context.init_global thy) s));
fun print_kept thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val print = commas o map (fn (k, key) => string_of_int k ^ " " ^ S1.show ctxt key);
  in "kept: " ^ print (kept thy) ^ " | begun: " ^ print (begun thy) end;
fun below thy name = Theory.begin_theory (name, Position.none) [thy];

end
\<close>

section \<open>A fact that a rule gives, in whose place the companion is (OS12)\<close>

text \<open>rsx_c gives semigroup (monoid.semigroup X) of rsx X; on the instance
  comm_monoid.msub (un zm) Hm, declared as monoid, strengthening puts in its place the companion
  monoid (comm_monoid.msub (un zm) Hm).  At the limits where rsx (comm_monoid.msub (un zm) Hm)
  leaves the taking apart of the instance term, the piece is at the companion: the trace names
  it, and the companion handed over continues it; so does the product handed over.  At the level
  of a theory: the companion declared continues the piece, and nothing is kept that is not
  begun\<close>

axiomatization rsx :: "'a monoid \<Rightarrow> bool"
  where rsx_c: "rsx X \<Longrightarrow> semigroup (monoid.semigroup X)"
axiomatization where rsx_zm: "rsx (comm_monoid.msub (un zm) Hm)"
declare rsx_c [concept_extraction]

lemma True
proof -
  ML_val \<open>
    local
      open Comp;
      val rel = "rsx (comm_monoid.msub (un zm) Hm)";
      val product = "semigroup (monoid.semigroup (comm_monoid.msub (un zm) Hm))";
      val companion' = "monoid (comm_monoid.msub (un zm) Hm)";
      val not_apart = "  instance not taken apart: ";
    in
    val _ = [0, 1] |> List.app (fn n =>
      let
        val label = "a rule's product, in a proof, at the limit " ^ string_of_int n;
        val (r, _, r_said) = at n rel \<^context>;
        val (by_companion, _, c_said) = at n companion' r;
        val (_, _, p_said) = at n product r;
      in
        S1.pass \<^theory>
          (trace_lines not_apart r_said = [trace_line r not_apart companion'])
          [label, "the instance of the product not taken apart: the trace names the companion",
           commas (trace_lines not_apart r_said)];
        S1.pass \<^theory>
          (said "concept extraction continued 1 piece" c_said andalso
            not (said "concept extraction did not continue" c_said) andalso
            null (pieces by_companion) andalso not (said line c_said))
          [label, "the companion then: it continues the piece, none is left, no line",
           print_pieces by_companion];
        S1.pass \<^theory> (said "concept extraction continued 1 piece" p_said)
          [label, "the product then: it continues the piece"]
      end);
    end
  \<close>
  show True ..
qed

ML \<open>
local
  open Comp;
  val thy0 = \<^theory>;
in
val _ = [0, 1] |> List.app (fn n =>
  let
    val label = "a rule's product, a theory, at the limit " ^ string_of_int n;
    val (t1, _) = declare n "rsx_zm" (below thy0 ("Own_Steps_Companion_R" ^ string_of_int n));
    val (t2, said2) = declare n "msub_zm" t1;
  in
    S1.pass thy0 (kept_at t1 1 "monoid (comm_monoid.msub (un zm) Hm)")
      [label, "rsx_zm declared: the taking apart kept at the companion", print_kept t1];
    S1.pass thy0
      (said "concept extraction continued" said2 andalso
        not (said "concept extraction did not continue" said2) andalso not (said line said2) andalso
        all_begun t2)
      [label, "the companion declared then: it continues the piece, every piece is begun, no line",
       print_kept t2]
  end);
end
\<close>


section \<open>The item of Lk, in whose place the companion is\<close>

axiomatization rk :: "'a semigroup \<Rightarrow> bool" where fk: "ka X \<Longrightarrow> rk X"

declare Lk [concept_intro] and fk [concept_extraction]

text \<open>With Lk and the forward-use rule fk, comm_monoid zmk stores the item kt zmk \<Longrightarrow> ka ki, in whose
  place strengthening puts the companion, and the limit leaves two pieces, both named under the
  companion and both at the companion (OS12): the batch at its stand-in kb ki \<Longrightarrow> kb ki, and the
  further work, keyed by the companion.  The item handed over continues both: none is left, it is
  not capped and no line is printed.  The companion handed over continues both too: the keys are
  its own and the stand-in of its own.  The item handed over first: its companion is a new entry,
  activated, and the batch at it, fk at kb ki \<Longrightarrow> kb ki, begins whatever the limit.  Its product
  has a premise, so it is in no lookup table (lookup_parts)\<close>

ML \<open>
local
  open Comp;
  val thy = \<^theory>;
  val ctxt0 = \<^context>;
in

val _ = [0, 1, 2, 3] |> List.app (fn n =>
  let
    val label = "at the limit " ^ string_of_int n;
    val (fact, _, _) = at n "comm_monoid zmk" ctxt0;
    val (by_item, _, item_said) = at n item fact;
    val (by_companion, _, companion_said) = at n companion fact;
  in
    (*OS12: the pieces are at the companion's stand-in and at the companion, where they were at
      the item's*)
    S1.pass thy
      (piece_at stand_in fact andalso piece_at companion fact andalso named_under companion fact)
      [label, "comm_monoid zmk: the pieces at the companion's stand-in and at the companion, " ^
        "both named under the companion", print_pieces fact];
    S1.pass thy
      (said "concept extraction continued 2 pieces" item_said andalso
        not (said "concept extraction did not continue" item_said) andalso
        null (pieces by_item) andalso not (capped item by_item) andalso
        not (said line item_said))
      [label, "the item handed over: it continues the piece at its entry and the one at " ^
        "the stand-in of its entry; none is left, not capped, no line", print_pieces by_item];
    (*OS12: the companion continues both, where it continued neither*)
    S1.pass thy
      (said "concept extraction continued 2 pieces" companion_said andalso
        not (said "concept extraction did not continue" companion_said) andalso
        null (pieces by_companion) andalso not (capped companion by_companion) andalso
        not (said line companion_said))
      [label, "the companion handed over: it continues both; none is left, not capped, no line",
       print_pieces by_companion]
  end);

val _ = [0, 1] |> List.app (fn n =>
  let
    val label = "at the limit " ^ string_of_int n;
    val (first, new, first_said) = at n item ctxt0;
  in
    Late.note_line thy
      [label, "the item handed over first", print_new first new, print_pieces first,
       space_implode " / " first_said];
    S1.pass thy
      (adds first new companion andalso not (piece_at "kb ki \<Longrightarrow> kb ki" first) andalso
        not (capped item first) andalso not (said line first_said))
      [label, "the item handed over first: the companion a new entry, no piece at " ^
        "kb ki \<Longrightarrow> kb ki; not capped, no line"]
  end);

end
\<close>

text \<open>In a proof: the companion handed over after comm_monoid zmk continues the work and adds kb's
  item kt zmk \<Longrightarrow> csg zsk, as the item does, at the limits 0 to 3 (OS12); with nothing stopped
  before, the same statement gives that item at the limit 0\<close>

lemma True
proof -
  ML_val \<open>
    local open Comp in
    val _ = [0, 1, 2, 3] |> List.app (fn n =>
      let
        val label = "in a proof, at the limit " ^ string_of_int n;
        val (fact, _, _) = at n "comm_monoid zmk" \<^context>;
        val (by_companion, new, said') = at n companion fact;
      in
        (*OS12: the companion adds kb's item, where it added nothing and printed the line*)
        S1.pass \<^theory>
          (adds by_companion new kb_item andalso not (capped companion by_companion) andalso
            not (said line said'))
          [label, "the companion after comm_monoid zmk: " ^ kb_item ^ "; not capped, no line",
           print_new by_companion new]
      end);
    val (fresh, new, _) = at 0 companion \<^context>;
    val _ =
      S1.pass \<^theory> (adds fresh new kb_item)
        ["in a proof, at the limit 0", "the companion with nothing stopped before: " ^ kb_item,
         print_new fresh new];
    end
  \<close>
  show True ..
qed


section \<open>At the level of a theory (OS12)\<close>

text \<open>As in a proof: cm_zmk declared at the limits 0 to 3 keeps the two pieces at the companion;
  the companion declared then continues them, and so does the companion handed over in a proof of
  that theory, which adds kt zmk \<Longrightarrow> csg zsk.  No line\<close>

axiomatization where h_kb: "kt zmk \<Longrightarrow> kb ki"

ML \<open>
local
  open Comp;
  val thy0 = \<^theory>;
in
val _ = [0, 1, 2, 3] |> List.app (fn n =>
  let
    val label = "a theory, at the limit " ^ string_of_int n;
    val (t1, _) = declare n "cm_zmk" (below thy0 ("Own_Steps_Companion_T" ^ string_of_int n));
    val (t2, said2) = declare n "h_kb" t1;
    val ctxt = Proof_Context.init_global t1 |> Variable.set_body true;
    val (by_companion, new, said3) = at n companion ctxt;
  in
    S1.pass thy0 (kept_at t1 2 companion andalso kept_at t1 3 stand_in)
      [label, "cm_zmk declared: the further work at the companion, the batch at its stand-in",
       print_kept t1];
    S1.pass thy0
      (said "concept extraction continued" said2 andalso
        not (said "concept extraction did not continue" said2) andalso not (said line said2) andalso
        all_begun t2)
      [label, "the companion declared then: it continues them, every piece is begun, no line",
       print_kept t2];
    S1.pass thy0
      (said "concept extraction continued" said3 andalso
        not (said "concept extraction did not continue" said3) andalso not (said line said3) andalso
        adds by_companion new kb_item)
      [label, "in a proof of the theory, the companion: it continues them, " ^ kb_item ^
        ", no line", print_new by_companion new]
  end);
end
\<close>


section \<open>The batches, below a view, and where the table has the stronger fact (OS12)\<close>

text \<open>rk_c turns fk's product into an entry, and so does rg_c the product of fg, so that "the rule
  was applied" shows in the table.  V: the item kt2 zmk2 \<Longrightarrow> monoid (group.monoid gi) of
  comm_monoid zmk2, whose companion kt2 zmk2 \<Longrightarrow> group gi is below a view; fg on the monoid view\<close>

consts wk :: "'a semigroup \<Rightarrow> 'a semigroup"
  tw2 :: "'a monoid \<Rightarrow> 'a monoid" tz2 :: "'a monoid \<Rightarrow> 'a monoid"
  wg :: "'a group \<Rightarrow> 'a semigroup"

axiomatization where rk_c: "rk X \<Longrightarrow> csg (wk X)"

concept_instance gi: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)
    one = "0" (transparent)  inv = "uminus" (transparent)
  sorry

concept 'a kt2 = "'a comm_monoid" + assumes kt2_c: "monoid (tw2 \<S>)"

axiomatization zmk2 :: "int monoid" and rg :: "'a group \<Rightarrow> bool"
  where twz2: "tw2 M = tz2 M" and tzk2: "tz2 zmk2 = group.monoid gi"
    and fg: "monoid (group.monoid G) \<Longrightarrow> rg G" and rg_c: "rg G \<Longrightarrow> csg (wg G)"
    and Lk2: "comm_monoid M \<Longrightarrow> Q M \<Longrightarrow> kt2 M"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms twz2 tzk2}))\<close>

declare rk_c [concept_extraction]
declare Lk2 [concept_intro] and fg [concept_extraction] and rg_c [concept_extraction]

text \<open>At the limit 6, comm_monoid zmk leaves one batch for its item, at the companion, where there
  were two, at the item and at the companion.  At the limit 100, comm_monoid zmk2 and the item of V
  handed over itself give the same: the companion and group gi \<Longrightarrow> csg (wg gi), not
  kt2 zmk2 \<Longrightarrow> csg (wg gi) (the cost of 1.1).  ki is an instance of kb, so the theory has kb ki,
  and fk was declared before rk_c: kt zmk gives no csg (wk ki), as the table has the companion
  kb ki of its item ka ki; ka ki handed over gives it (the cost of 1.1).  At the limit 4, in a
  theory where the row Lk is deleted, so that kt's work on zmk2 does not fill the count before the
  companion's further work, comm_monoid zmk2 leaves a piece at
  monoid (group.monoid gi) \<Longrightarrow> monoid (group.monoid gi) that the item of V handed over continues
  and the companion does not: a guard of OS10's clause of own_keys, the stand-in of a stated key
  that is not its entry, and of the reason that section 6 of CONCEPT_STRENGTHEN_FIRST_PLAN.md
  gives for it\<close>

lemma True
proof -
  ML_val \<open>
    local
      open Comp;
      val further = "  not taken further: ";
      fun has ctxt s =
        let val q = Concept_Reasoner.canonical (S1.prop ctxt s) in
          exists (fn p => Concept_Reasoner.canonical p aconv q)
            (#entries (Concept_Reasoner.contextual_contents ctxt))
        end;
    in
    val (e6, _, e6_said) = at 6 "comm_monoid zmk" \<^context>;
    val _ =
      S1.pass \<^theory>
        (length (pieces e6) = 1 andalso piece_at stand_in e6 andalso
          trace_lines further e6_said = [trace_line e6 further "kb ki"] andalso
          not (exists (String.isSubstring "ka ki") (maps split_lines e6_said)))
        ["E, at the limit 6", "comm_monoid zmk: one batch stopped, at kb ki; the trace names " ^
          "kb ki once and never ka ki", print_pieces e6, commas (trace_lines further e6_said)];
    val _ =
      [("the fact", "comm_monoid zmk2"), ("the item", "kt2 zmk2 \<Longrightarrow> monoid (group.monoid gi)")]
      |> List.app (fn (route, s) =>
        let val (v, new, _) = at 100 s \<^context> in
          S1.pass \<^theory>
            (has v "kt2 zmk2 \<Longrightarrow> group gi" andalso has v "group gi \<Longrightarrow> csg (wg gi)" andalso
              not (has v "kt2 zmk2 \<Longrightarrow> csg (wg gi)"))
            ["V, at the limit 100", route ^ " " ^ s ^ ": kt2 zmk2 \<Longrightarrow> group gi and " ^
              "group gi \<Longrightarrow> csg (wg gi), not kt2 zmk2 \<Longrightarrow> csg (wg gi)", print_new v new]
        end);
    (*OS10: the stand-in of a stated key that is not its entry (own_keys); Lk deleted*)
    val v_stand_in = "monoid (group.monoid gi) \<Longrightarrow> monoid (group.monoid gi)";
    val no_lk =
      let val thy = below \<^theory> "Own_Steps_Companion_V" in
        #2 (Thm.theory_attributes
          (map (Attrib.attribute_global thy) @{attributes [concept_intro del]}) @{thm Lk} thy)
        |> Proof_Context.init_global |> Variable.set_body true
      end;
    val (v4, _, _) = at 4 "comm_monoid zmk2" no_lk;
    val (by_item, _, item_said) = at 4 "kt2 zmk2 \<Longrightarrow> monoid (group.monoid gi)" v4;
    val (by_companion, _, companion_said) = at 4 "kt2 zmk2 \<Longrightarrow> group gi" v4;
    val _ =
      S1.pass \<^theory> (piece_at v_stand_in v4)
        ["V, at the limit 4", "comm_monoid zmk2: a piece at " ^ v_stand_in, print_pieces v4];
    val _ =
      S1.pass \<^theory>
        (said "concept extraction continued 1 piece" item_said andalso
          not (said "concept extraction did not continue" item_said) andalso
          not (piece_at v_stand_in by_item))
        ["V, at the limit 4", "the item handed over: it continues the piece at the stand-in of " ^
          "its own key, none is left there", print_pieces by_item];
    val _ =
      S1.pass \<^theory>
        (said "concept extraction did not continue 1 piece" companion_said andalso
          piece_at v_stand_in by_companion andalso said line companion_said)
        ["V, at the limit 4", "the companion handed over: it does not continue the piece, " ^
          "which stays; the line", print_pieces by_companion];
    val (e0, e0_new, _) = at 100 "kt zmk" \<^context>;
    val (k0, k0_new, _) = at 100 "ka ki" \<^context>;
    val _ =
      S1.pass \<^theory> (not (has e0 "csg (wk ki)") andalso has k0 "csg (wk ki)")
        ["the stronger fact in the table, at the limit 100",
         "kt zmk: no csg (wk ki); ka ki: csg (wk ki)", print_new e0 e0_new, print_new k0 k0_new];
    end
  \<close>
  show True ..
qed

ML \<open>S1.finish \<^theory>\<close>

end
