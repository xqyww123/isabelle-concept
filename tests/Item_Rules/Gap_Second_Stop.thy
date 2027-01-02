(*Work stopped twice below an item that an activation does not store (13.3, 25, 31.5 and 34 of
  CONCEPT_DESIGN_B_REASONING.md).  An item passed over, or reached by an item rule, meets its
  entries at a node made as a stored item's node is made (activate, item_node), whose chain has
  the entries of the activation's fact.  So work continued at the meeting and stopped again is
  named under the fact, which is capped, and handed over again at a higher limit reaches that
  work.  gnest has one, which the gate passes over; gmove, whose item is stored, is the control.
  Both are checked in a proof and in the theory; the warnings of each hand-over are checked,
  but for those of the setup and at the limit 1, which are noted*)
theory Gap_Second_Stop
  imports S4_World
begin

ML_file "../thread_messages.ML"

ML \<open>S1.start \<^theory>\<close>

text \<open>Two nested subgroups.  nested_zx, a relation of which rgr_group makes a fact, handed over at
  the limit 1, gives group (group.sub (group.sub zx hn1) hn2), whose instance term is not taken
  apart: piece 1, named under that entry (at the fact handed over itself the step would begin
  whatever the limit).  Continued, it gives group (group.sub zx hn1), whose instance term the
  limit may refuse in turn: piece 2.  gnest has that product as an item, which its activation on
  zx does not store; gmove has an item that the selector Simpset moves onto it (mv to group.sub),
  which its activation stores: the control\<close>

consts hn1 :: "'a set" hn2 :: "'a set" mv :: "'a group \<Rightarrow> 'a group"

concept 'a gnest = "'a group" + assumes gn: "group (group.sub (group.sub \<S> hn1) hn2)"
concept 'a gmove = "'a group" + assumes gm: "group (mv \<S>)"

axiomatization rgr :: "'a group \<Rightarrow> bool"
  where mvs: "mv G = group.sub (group.sub G hn1) hn2"
    and rgr_group: "rgr G \<Longrightarrow> group G"
axiomatization zx :: "int group"
  where nested_zx: "rgr (group.sub (group.sub zx hn1) hn2)"
    and gnest_zx: "gnest zx"
    and gmove_zx: "gmove zx"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms mvs}))\<close>

declare rgr_group [concept_extraction]

ML \<open>
structure Gap =
struct

(*the keys of the two pieces: the facts whose instance terms the limit refuses; the fact
  handed over that gives the first*)
val outer = "group (group.sub (group.sub zx hn1) hn2)";
val inner = "group (group.sub zx hn1)";
val nested = "rgr (group.sub (group.sub zx hn1) hn2)";

(*the warnings of a hand-over, each on one line*)
fun print_said [] = "none"
  | print_said ws = space_implode " | " (map (space_implode " / " o split_lines) ws);

(*the warnings of a hand-over that the limit stopped at n: its limit line alone*)
fun limit_line_alone n [w] =
      String.isPrefix
        ("concept extraction stopped at its limit (concept_extraction_limit = " ^
          string_of_int n ^ ")") w
  | limit_line_alone _ _ = false;

fun note_line thy words = S1.note thy (space_implode " | " ("NOTE" :: words));

(*whether entries_for finds the entry given as text on the level ctxt*)
fun finds ctxt s =
  let val p = S1.prop ctxt s in
    Concept_Reasoner.entries_for ctxt (Logic.strip_imp_concl p)
    |> exists (fn {rule, ...} => Thm.prop_of rule aconv p)
  end;

fun eq_row ((stated, (F, W)), (stated', (F', W'))) =
  stated = stated' andalso F aconv F' andalso W aconv W';

(*the entries of the contextual part of ctxt and the rows of its concept facts that
  context_facts offers: not a given row whose key has a stated row*)
fun contents ctxt =
  let val {entries, facts} = Concept_Reasoner.contextual_contents ctxt in
    (entries,
     facts |> filter_out (fn (stated, key) => not stated andalso member eq_row facts (true, key)))
  end;

(*the contents in the first and not in the second, as text*)
fun apart ctxt (es, fs) (es', fs') =
  commas (map (S1.show ctxt) (subtract (op aconv) es' es)) ^ "; rows " ^
  commas (fs |> filter_out (member eq_row fs') |> map (fn (stated, (F, W)) =>
    (if stated then "stated " else "given ") ^ S1.show ctxt F ^ " at " ^ S1.show ctxt W));

end
\<close>

context notes [[auto_concept_extraction]]
begin
ML \<open>
local
  val ctxt0 = \<^context>;
  val thy = \<^theory>;
  val show = S1.show ctxt0;
  val prop = S1.prop ctxt0;
  val note = Gap.note_line thy;
  (*the context that ths, handed over at the limit n, give, with the warnings of the hand-over*)
  fun at n ths ctxt =
    Thread_Messages.warnings (fn () =>
      Concept_Reasoner.extract_concepts ths (Config.put Concept_Reasoner.extraction_limit n ctxt));

  val outer = prop Gap.outer;
  val inner = prop Gap.inner;

  fun pieces ctxt = #stopped (Concept_Reasoner.destruction_state ctxt);
  fun pieces_at key ctxt = filter (fn (key', _) => key' aconv key) (pieces ctxt);
  fun named_under fact key ctxt =
    exists (fn (_, names) => member (op aconv) names fact) (pieces_at key ctxt);
  fun capped_at fact ctxt =
    AList.lookup (op aconv) (#capped (Concept_Reasoner.destruction_state ctxt)) fact;
  fun print_capped fact ctxt =
    (case capped_at fact ctxt of
      SOME n => "capped at " ^ string_of_int n
    | NONE => "not capped");
  fun print_pieces ctxt =
    (case pieces ctxt of
      [] => "none"
    | ps =>
        space_implode "; "
          (map (fn (key, names) => show key ^ " under " ^ commas (map show names)) ps));
  (*the work of both pieces done: neither is stopped*)
  fun done ctxt = null (pieces_at outer ctxt) andalso null (pieces_at inner ctxt);

  (*piece 1*)
  val (stated, stated_said) = at 1 @{thms nested_zx} ctxt0;

  (*the least limit up to 60 at which th, handed over after nested_zx, begins piece 1 at a
    meeting and leaves piece 2*)
  fun stopped_twice th =
    (1 upto 60) |> get_first (fn n =>
      let val (ctxt, said) = at n [th] stated in
        if null (pieces_at outer ctxt) andalso not (null (pieces_at inner ctxt))
        then SOME (n, ctxt, said) else NONE
      end);

  (*A case: whether its activation stores the item, as stored says; the reference, the fact
    handed over once at 100 after nested_zx; the fact stopped twice, then handed over again at
    100; and at the limit 1, where the meeting cannot begin piece 1, then again at 100*)
  fun report label th s stored =
    let
      val fact = prop s;
      val found = Gap.finds (#1 (at 100 [th] ctxt0)) Gap.outer;
      val _ =
        S1.pass thy (found = stored)
          [label, "the setup", "taken in at 100 without nested_zx, the item is " ^
            (if stored then "stored" else "not stored"),
           "entries_for finds it: " ^ Value.print_bool found];
      val reference = #1 (at 100 [th] stated);
      val _ =
        S1.pass thy (is_none (capped_at fact reference) andalso done reference)
          [label, "taken in once at 100 after nested_zx (the reference): the work done",
           "the fact " ^ print_capped fact reference, "pieces: " ^ print_pieces reference];
      val _ =
        (case stopped_twice th of
          NONE => S1.pass thy false [label, "not stopped twice at any limit up to 60"]
        | SOME (n, ctxt, said) =>
            let
              val under_fact = named_under fact inner ctxt;
              val (again, again_said) = at 100 [th] ctxt;
              val (a, r) = (Gap.contents again, Gap.contents reference);
              val alike =
                eq_set (op aconv) (#1 a, #1 r) andalso eq_set Gap.eq_row (#2 a, #2 r);
            in
              S1.pass thy (capped_at fact ctxt = SOME n andalso under_fact)
                [label, "stopped twice at the limit " ^ string_of_int n ^
                  ": the fact capped, piece 2 named under it",
                 "the fact " ^ print_capped fact ctxt,
                 "piece 2 named under the fact: " ^ Value.print_bool under_fact,
                 "pieces: " ^ print_pieces ctxt];
              S1.pass thy (Gap.limit_line_alone n said)
                [label, "stopped twice: the hand-over prints one limit line",
                 Gap.print_said said];
              S1.pass thy (is_none (capped_at fact again) andalso done again)
                [label, "handed over again at 100: the work of piece 2 done",
                 "the fact " ^ print_capped fact again, "pieces: " ^ print_pieces again];
              S1.pass thy (null again_said)
                [label, "handed over again at 100: no warning", Gap.print_said again_said];
              S1.pass thy alike
                [label, "handed over again at 100: the contents of the reference",
                 "only again: " ^ Gap.apart ctxt0 a r,
                 "only in the reference: " ^ Gap.apart ctxt0 r a]
            end);
      val (low, low_said) = at 1 [th] stated;
      val (low_again, low_again_said) = at 100 [th] low;
    in
      S1.pass thy (capped_at fact low = SOME 1)
        [label, "at the limit 1, where the meeting cannot begin piece 1: the fact capped",
         "the fact " ^ print_capped fact low, "pieces: " ^ print_pieces low];
      note [label, "at the limit 1, the warnings of the hand-over", Gap.print_said low_said];
      S1.pass thy (is_none (capped_at fact low_again) andalso done low_again)
        [label, "at the limit 1, then handed over again at 100: the work of piece 1 done",
         "the fact " ^ print_capped fact low_again, "pieces: " ^ print_pieces low_again];
      note [label, "at the limit 1, then again at 100, the warnings",
        Gap.print_said low_again_said]
    end;
in

val _ =
  S1.pass thy (capped_at (prop Gap.nested) stated = SOME 1 andalso named_under outer outer stated)
    ["the setup", "piece 1: nested_zx at the limit 1 is capped, the instance term of its " ^
      "product not taken apart, with work named under the product's entry",
     "pieces: " ^ print_pieces stated];
val _ = note ["the setup", "nested_zx at the limit 1, the warnings", Gap.print_said stated_said];

val _ = report "gnest, the item not stored" @{thm gnest_zx} "gnest zx" false;
val _ = report "gmove, the item stored (control)" @{thm gmove_zx} "gmove zx" true;

end
\<close>
end

text \<open>The same in a theory below this one: nested_zx declared at the limit 1 leaves piece 1,
  which the theory keeps (stored_work); the declaration of the fact begins it at a meeting and
  leaves piece 2, which the theory keeps named under the fact; declared again at 100, the fact
  meets its own entry, and piece 2 is begun\<close>

ML \<open>
local
  val world = \<^theory>;
  val ctxt0 = \<^context>;
  val show = S1.show ctxt0;
  val prop = S1.prop ctxt0;
  val note = Gap.note_line world;
  (*the theory that th, declared extract_concepts at the limit n, gives, with the warnings*)
  fun declared n th thy =
    Thread_Messages.warnings (fn () =>
      S1.declared "extract_concepts" th
        (Config.put_global Concept_Reasoner.extraction_limit n thy));

  val outer = prop Gap.outer;
  val inner = prop Gap.inner;

  (*the pieces that the theory keeps at the fact key; whether it has begun a piece there*)
  fun kept_at key thy =
    filter (fn {key = key', ...} => key' aconv key) (#pieces (Concept_Reasoner.stored_work thy));
  fun begun_at key thy =
    exists (fn (_, key') => key' aconv key) (#begun (Concept_Reasoner.stored_work thy));

  (*piece 1*)
  val (stated, stated_said) =
    declared 1 @{thm nested_zx}
      (Theory.begin_theory ("Gap_Second_Stop_Theory", Position.none) [world]);

  (*A case: the least limit up to 60 at which the declaration of th begins piece 1 and leaves
    piece 2; then th declared again at 100*)
  fun report label th s =
    let
      val fact = prop s;
      val twice =
        (1 upto 60) |> get_first (fn n =>
          let val (thy, said) = declared n th stated in
            if begun_at outer thy andalso not (null (kept_at inner thy)) andalso
              not (begun_at inner thy)
            then SOME (n, thy, said) else NONE
          end);
    in
      (case twice of
        NONE =>
          S1.pass world false [label, "in the theory: not stopped twice at any limit up to 60"]
      | SOME (n, thy, said) =>
          let
            val names = maps #names (kept_at inner thy);
            val (again, again_said) = declared 100 th thy;
          in
            S1.pass world (member (op aconv) names fact)
              [label, "in the theory, stopped twice at the limit " ^ string_of_int n ^
                ": piece 2 named under the fact",
               "the names of piece 2: " ^ commas (map show names)];
            S1.pass world (Gap.limit_line_alone n said)
              [label, "in the theory, stopped twice: the declaration prints one limit line",
               Gap.print_said said];
            S1.pass world (begun_at inner again)
              [label, "in the theory, declared again at 100: piece 2 begun"];
            S1.pass world (null again_said)
              [label, "in the theory, declared again at 100: no warning",
               Gap.print_said again_said]
          end)
    end;
in

val _ =
  S1.pass world
    (exists (fn {names, ...} => member (op aconv) names outer) (kept_at outer stated) andalso
      not (begun_at outer stated))
    ["the setup, in the theory", "piece 1: nested_zx declared at the limit 1, the instance " ^
      "term of its product not taken apart: the theory keeps the piece, named under the " ^
      "product's entry"];
val _ =
  note ["the setup, in the theory", "nested_zx declared at the limit 1, the warnings",
    Gap.print_said stated_said];

val _ = report "gnest, the item not stored" @{thm gnest_zx} "gnest zx";
val _ = report "gmove, the item stored (control)" @{thm gmove_zx} "gmove zx";

end
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
