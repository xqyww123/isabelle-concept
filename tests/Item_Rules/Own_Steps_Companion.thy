(*A stated fact whose key has premises and is not its entry (CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md
  3.2 and 4, place 4): the item kt zmk \<Longrightarrow> ka ki of Late_Put_World, whose entry is its companion
  kt zmk \<Longrightarrow> kb ki.  Place 4 takes the key of a stated fact, its entries and the stand-in of any of
  these with premises: the batch at the stored item was stopped at the stand-in of the fact's own
  key, ka ki \<Longrightarrow> ka ki.  The companion's own batch, a step at the fact itself, begins whatever the
  limit (3.2 item 3)*)
theory Own_Steps_Companion
  imports Late_Put_World
begin

ML_file "../thread_messages.ML"

ML \<open>S1.start \<^theory>\<close>

axiomatization rk :: "'a semigroup \<Rightarrow> bool" where fk: "ka X \<Longrightarrow> rk X"

declare Lk [concept_intro] and fk [concept_extraction]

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
  ("kt zmk \<Longrightarrow> ka ki", "kt zmk \<Longrightarrow> kb ki", "ka ki \<Longrightarrow> ka ki");
val kb_item = "kt zmk \<Longrightarrow> csg zsk";

end
\<close>

text \<open>With Lk and the forward-use rule fk, comm_monoid zmk stores the item kt zmk \<Longrightarrow> ka ki, in whose
  place strengthening puts the companion, and the limit leaves two pieces, both named under the
  companion: the batch at the item's stand-in ka ki \<Longrightarrow> ka ki, and its further work, keyed by the
  item.  The item handed over continues both: none is left, it is not capped and no line is
  printed.  The companion handed over continues neither: neither key is its own or the stand-in
  of its own; the pieces are the item's.  The item handed over first: its companion is a new
  entry, activated, and the batch at it, fk at kb ki \<Longrightarrow> kb ki, begins whatever the limit.  Its
  product has a premise, so it is in no lookup table (lookup_parts)\<close>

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
    S1.pass thy
      (piece_at stand_in fact andalso piece_at item fact andalso named_under companion fact)
      [label, "comm_monoid zmk: the pieces at the item's stand-in and at the item, both named " ^
        "under the companion", print_pieces fact];
    S1.pass thy
      (said "concept extraction continued 2 pieces" item_said andalso
        not (said "concept extraction did not continue" item_said) andalso
        null (pieces by_item) andalso not (capped item by_item) andalso
        not (said line item_said))
      [label, "the item handed over: it continues the piece at its own key and the one at " ^
        "the stand-in of its key; none is left, not capped, no line", print_pieces by_item];
    S1.pass thy
      (said "concept extraction did not continue 2 pieces" companion_said andalso
        piece_at stand_in by_companion andalso piece_at item by_companion andalso
        capped companion by_companion andalso said line companion_said)
      [label, "the companion handed over: it continues neither; capped, the line",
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

text \<open>In a proof: the companion handed over after comm_monoid zmk adds nothing, kb's item
  kt zmk \<Longrightarrow> csg zsk included, is noted as stopped and prints the line, at the limits 0 to 3; with
  nothing stopped before, the same statement gives that item at the limit 0\<close>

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
        S1.pass \<^theory>
          (null new andalso capped companion by_companion andalso said line said')
          [label, "the companion after comm_monoid zmk: nothing added, not " ^ kb_item ^
            "; capped, the line", print_new by_companion new]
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

ML \<open>S1.finish \<^theory>\<close>

end
