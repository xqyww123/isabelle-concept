(*Work that the limit stops below an item of an activation that a relation fact handed over begins
  through a row (13.3, 31.2, 31.3 and 34 of CONCEPT_DESIGN_B_REASONING.md).  qmove, a rule about
  an arbitrary structure whose premise 1 is the relation qx, is read at qx zx and gives gmove zx,
  whose activation, with premises, stores the item that the selector Simpset moves (mv to
  group.sub); the limit refuses the taking apart of its instance term.  No fact on zx is walked on
  this route: the entries of the product put, monoid (group.monoid zx) \<Longrightarrow> gmove zx, and of the
  stand-in gmove zx \<Longrightarrow> gmove zx head the chain of the activation, at a place below the relation
  (run_extra), so that the work is named under them and reaches the fact.  For a relation root
  and a relation part of a conjunction, checked: in a block, (a) the fact capped, (b) one limit
  line, (c) handed over again at 100, the work done, the contents of the fact handed over once
  at 100, and no warning; the other fact, which walks the same gmove zx, meets the piece at the
  product put and continues it; in a theory, the piece kept, under the entries of the item and
  of the product put, one limit line, and declared again at 100, the work begun, the table of
  the fact declared once at 100, and no warning.  Noted: the warnings of the setup,
  and the other fact at the limit 1 (34: a full count may meet the piece)*)
theory Gap_Relation
  imports Gap_Second_Stop
begin

ML \<open>S1.start \<^theory>\<close>

axiomatization qx :: "'a group \<Rightarrow> bool" and pz :: "'a group \<Rightarrow> bool"
  where qmove: "qx G \<Longrightarrow> monoid (group.monoid G) \<Longrightarrow> gmove G"

axiomatization where qx_zx: "qx zx" and qx_pz: "qx zx \<and> pz zx"

declare qmove [concept_extraction]

ML \<open>
structure Rel =
struct

(*each case: its label, the fact, the fact as text*)
val cases =
  [("a relation root", @{thm qx_zx}, "qx zx"),
   ("a relation part of a conjunction", @{thm qx_pz}, "qx zx \<and> pz zx")];

(*whether a proposition concludes the item, outer: the key of the work below the item; or what
  that work gives, inner*)
fun concludes ctxt s p = Logic.strip_imp_concl p aconv S1.prop ctxt s;

end
\<close>

text \<open>In a block: the fact handed over at the least limit that refuses the work below the item,
  then again at 100, against the fact handed over once at 100; and after it the other fact\<close>

context notes [[auto_concept_extraction]]
begin
ML \<open>
local
  val ctxt0 = \<^context>;
  val thy = \<^theory>;
  val show = S1.show ctxt0;
  val prop = S1.prop ctxt0;
  val note = Late.note_line thy;
  (*the context that ths, handed over at the limit n, give, with the warnings of the hand-over*)
  fun at n ths ctxt =
    Thread_Messages.warnings (fn () =>
      Concept_Reasoner.extract_concepts ths (Config.put Concept_Reasoner.extraction_limit n ctxt));

  fun pieces ctxt = #stopped (Concept_Reasoner.destruction_state ctxt);
  fun item_pieces ctxt = filter (Rel.concludes ctxt0 Gap.outer o #1) (pieces ctxt);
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
  (*the entries of the context that the work below the item gives*)
  fun products ctxt = filter (Rel.concludes ctxt0 Gap.inner) (#1 (Put_Blocks.contents ctxt));
  fun found ctxt p =
    Concept_Reasoner.entries_for ctxt (Logic.strip_imp_concl p)
    |> exists (fn {rule, ...} => Thm.prop_of rule aconv p);
  fun print_found _ [] = "no product"
    | print_found ctxt ps =
        commas (map (fn p => show p ^ ": " ^ Value.print_bool (found ctxt p)) ps);
  val rows = length (Concept_Reasoner.activation_rules ctxt0 \<^const_name>\<open>qx\<close>);
  fun traced ctxt = Config.put Concept_Reasoner.extraction_trace true ctxt;
  (*the product put monoid (group.monoid zx) \<Longrightarrow> gmove zx, as the trace prints an entry; whether
    the trace of a hand-over says that it continued one piece met at the product put*)
  val product_put =
    Protocol_Message.clean_output
      (Syntax.string_of_term ctxt0 (prop "monoid (group.monoid zx) \<Longrightarrow> gmove zx"));
  fun met_at_product_put said =
    exists (fn w =>
      String.isSubstring "continued 1 piece of work" w andalso
      String.isSubstring ("entry: " ^ product_put) w) said;

  (*the setup, then at the least limit (a), (b), and (c) against the reference; then the other
    fact after it*)
  fun report ((label, th, s), (_, other, other_s)) =
    let
      val fact = prop s;
      val (reference, reference_said) = at 100 [th] ctxt0;
      val made = products reference;
      val _ =
        S1.pass thy (null (item_pieces reference) andalso not (null made))
          [label, "the setup: handed over once at 100 (the reference), the work below the item " ^
            "is done", "products: " ^ print_found reference made,
           "pieces: " ^ print_pieces reference];
      val _ = note [label, "the reference, the warnings", Gap.print_said reference_said];
      val least =
        (1 upto 60) |> get_first (fn n =>
          let val (ctxt, said) = at n [th] ctxt0 in
            if null (item_pieces ctxt) then NONE else SOME (n, ctxt, said)
          end);
      val _ =
        S1.pass thy (is_some least)
          (label ::
            (case least of
              SOME (n, ctxt, _) =>
                ["the setup: the least limit that refuses work below the item: " ^
                  string_of_int n, "pieces: " ^ print_pieces ctxt]
            | NONE =>
                ["the setup: no limit up to 60 refuses work below the item",
                 "rows under qx: " ^ string_of_int rows]));
    in
      least |> Option.app (fn (n, ctxt, said) =>
        let
          val at_n = "at the limit " ^ string_of_int n;
          val (again, again_said) = at 100 [th] ctxt;
          val (a, r) = (Put_Blocks.contents again, Put_Blocks.contents reference);
          val alike =
            eq_list (op aconv) (#1 a, #1 r) andalso eq_list Put_Blocks.eq_row (#2 a, #2 r);
          val (later, later_said) = at 100 [other] (traced ctxt);
          val (low, low_said) = at 1 [other] (traced ctxt);
        in
          S1.pass thy (capped_at fact ctxt = SOME n)
            [label, "(a) " ^ at_n ^ ": the fact capped", "the fact " ^ print_capped fact ctxt,
             "pieces: " ^ print_pieces ctxt];
          S1.pass thy (Gap.limit_line_alone n said)
            [label, "(b) " ^ at_n ^ ": the hand-over prints one limit line", Gap.print_said said];
          S1.pass thy
            (is_none (capped_at fact again) andalso null (item_pieces again) andalso
              forall (found again) made)
            [label, "(c) handed over again at 100: the work below the item done",
             "the fact " ^ print_capped fact again, "pieces: " ^ print_pieces again,
             "entries_for finds the products of the reference: " ^ print_found again made];
          S1.pass thy alike
            [label, "(c) handed over again at 100: the contents of the reference",
             "only again: " ^ Put_Blocks.apart ctxt0 a r,
             "only in the reference: " ^ Put_Blocks.apart ctxt0 r a];
          S1.pass thy (null again_said)
            [label, "(c) handed over again at 100: no warning", Gap.print_said again_said];
          S1.pass thy (met_at_product_put later_said andalso null (item_pieces later))
            [label, "the other fact, which walks the same gmove zx, handed over at 100 after " ^
              "it: it meets the piece at the product put and continues it",
             "pieces: " ^ print_pieces later, Gap.print_said later_said];
          note [label, "the other fact handed over at the limit 1 after it, with the trace " ^
              "(34: a full count may meet the piece and not begin it): the other fact " ^
              print_capped (prop other_s) low,
            "pieces: " ^ print_pieces low, Gap.print_said low_said]
        end)
    end;
in

(*each case with the other*)
val _ = List.app report (Rel.cases ~~ rev Rel.cases);

end
\<close>
end

text \<open>In a theory below this one: the fact declared at the least limit that refuses the work below
  the item, then declared again at 100, against the fact declared once at 100\<close>

ML \<open>
local
  val world = \<^theory>;
  val ctxt0 = \<^context>;
  val show = S1.show ctxt0;
  val note = Late.note_line world;
  (*the theory that th, declared extract_concepts at the limit n, gives, with the warnings*)
  fun declared n th thy =
    Thread_Messages.warnings (fn () =>
      Put.extracted th (Config.put_global Concept_Reasoner.extraction_limit n thy));

  val base = Put.made world "Gap_Relation_Theory" [];
  val product_put = S1.prop ctxt0 "monoid (group.monoid zx) \<Longrightarrow> gmove zx";

  (*the pieces that the theory keeps and base does not; those below the item*)
  fun ids thy =
    map (fn {kind, key, ...} => (kind, key)) (#pieces (Concept_Reasoner.stored_work thy));
  fun new_pieces thy =
    #pieces (Concept_Reasoner.stored_work thy)
    |> filter_out (fn {kind, key, ...} =>
        member (eq_pair (op =) (op aconv)) (ids base) (kind, key));
  fun item_pieces thy = filter (Rel.concludes ctxt0 Gap.outer o #key) (new_pieces thy);
  fun item_begun thy =
    exists (Rel.concludes ctxt0 Gap.outer o #2) (#begun (Concept_Reasoner.stored_work thy));
  fun print_pieces thy =
    (case new_pieces thy of
      [] => "none"
    | ps =>
        space_implode "; "
          (map (fn {key, names, ...} => show key ^ " under " ^ commas (map show names)) ps));
  (*the entries of the theory, not of base, that the work below the item gives*)
  fun products thy =
    subtract (op aconv) (Concept_Reasoner.theory_propositions base)
      (Concept_Reasoner.theory_propositions thy)
    |> filter (Rel.concludes ctxt0 Gap.inner);
  fun found thy p =
    Concept_Reasoner.entries_for (Proof_Context.init_global thy) (Logic.strip_imp_concl p)
    |> exists (fn {rule, ...} => Thm.prop_of rule aconv p);
  fun print_found _ [] = "no product"
    | print_found thy ps =
        commas (map (fn p => show p ^ ": " ^ Value.print_bool (found thy p)) ps);

  fun report (label, th, _) =
    let
      val (reference, reference_said) = declared 100 th base;
      val made = products reference;
      val _ =
        S1.pass world (null (item_pieces reference) andalso not (null made))
          [label, "in the theory, the setup: declared once at 100 (the reference), the work " ^
            "below the item is done", "products: " ^ print_found reference made,
           "pieces: " ^ print_pieces reference];
      val _ =
        note [label, "in the theory, the reference, the warnings", Gap.print_said reference_said];
      val least =
        (1 upto 60) |> get_first (fn n =>
          let val (thy, said) = declared n th base in
            if null (item_pieces thy) then NONE else SOME (n, thy, said)
          end);
      val _ =
        S1.pass world (is_some least)
          (label ::
            (case least of
              SOME (n, thy, _) =>
                ["in the theory, the setup: the least limit that refuses work below the item: " ^
                  string_of_int n, "pieces: " ^ print_pieces thy]
            | NONE => ["in the theory, the setup: no limit up to 60 refuses work below the item"]));
    in
      least |> Option.app (fn (n, thy, said) =>
        let
          val at_n = "at the limit " ^ string_of_int n;
          val (again, again_said) = declared 100 th thy;
        in
          S1.pass world
            (forall (fn {names, ...} =>
                member (op aconv) names product_put andalso
                forall (fn p => Rel.concludes ctxt0 Gap.outer p orelse p aconv product_put) names)
              (item_pieces thy))
            [label, "in the theory, (a) " ^ at_n ^ ": the piece kept, named under the entries " ^
              "of the item and of the product put: the theory keeps only names that are its " ^
              "entries, and the stand-in is none", "pieces: " ^ print_pieces thy];
          S1.pass world (Gap.limit_line_alone n said)
            [label, "in the theory, (b) " ^ at_n ^ ": the declaration prints one limit line",
             Gap.print_said said];
          S1.pass world (item_begun again andalso forall (found again) made)
            [label, "in the theory, (c) declared again at 100: the work below the item begun",
             "pieces: " ^ print_pieces again,
             "entries_for finds the products of the reference: " ^ print_found again made];
          Put.check_alike world (label ^ ", in the theory, (c) declared again at 100")
            ("the reference", reference) ("declared again", again);
          S1.pass world (null again_said)
            [label, "in the theory, (c) declared again at 100: no warning",
             Gap.print_said again_said]
        end)
    end;
in

val _ = List.app report Rel.cases;

end
\<close>

ML \<open>S1.finish \<^theory>\<close>

end
