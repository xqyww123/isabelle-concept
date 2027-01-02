(*A stored item with premises: what the limit stops at it is named under the item as it is stored
  too (CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md 3.9; 13.3, 26 and 34 of CONCEPT_DESIGN_B_REASONING.md),
  so that the item handed over meets the work and, its place being the stand-in of its own entry,
  continues it whatever the limit.  hold has one item without a mark, bag Bc, stored on
  Q \<Longrightarrow> hold Hc as Q \<Longrightarrow> bag Bc; under bag the forward-use rules bq and rb: where rb was applied,
  an entry concludes pt Pc.  Where the item is itself a later part of the fact, the batch at it is
  a step at the fact itself whichever part comes to it first (13.2), by its theorem, not by its
  place: a batch on another theorem at the same stand-in stays a node below.  Each check is an
  assertion; what the hand-overs leave goes to the files own_steps_item_*.out next to this
  theory*)
theory Own_Steps_Item
  imports Own_Steps_Base
begin

concept 'a pt = pv :: "'a set"
axiomatization Pc :: "int pt"
concept 'a hold = hs :: "'a set" + assumes hx: "bag (Bc :: int bag)"
concept 'a hold2 = hs2 :: "'a set" + assumes hx2: "bag (Bc :: int bag)"

axiomatization where rb: "bag B \<Longrightarrow> pt Pc"
declare rb [concept_extraction]

axiomatization Hc :: "int hold" and Hd :: "int hold2"

ML \<open>
(*whether rb was applied*)
fun by_rb ({ctxt, ...}: OS.seen) = not (null (IT.rules_for ctxt "pt Pc"));
\<close>


section \<open>The item after its fact\<close>

text \<open>Q \<Longrightarrow> hold Hc at a small limit stores the item and the batch at it is refused, named under
  the item's entry too; then Q \<Longrightarrow> bag Bc at the same limit continues it, and rb is applied.  At 3
  nothing is stopped\<close>

lemma
  fixes Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_item_stored.out";
    val ctxt0 = \<^context>;
    val _ = [0, 1, 2] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val s1 = OS.hand note "the fact" n "Q \<Longrightarrow> hold Hc" ctxt0;
        val s2 = OS.next note "the stored item" n "Q \<Longrightarrow> bag Bc" s1;
        val s3 = OS.next note "the item again" n "Q \<Longrightarrow> bag Bc" s2;
      in
        check ("the fact" ^ at ^ ": the batch at the item stopped, named under the item")
          (OS.piece_named s1 "bag Bc \<Longrightarrow> bag Bc" "Q \<Longrightarrow> bag Bc" andalso OS.limit_line s1);
        check ("the stored item" ^ at ^ ": it continues the piece; rb is applied")
          (OS.continued_at ctxt0 1 "Q \<Longrightarrow> bag Bc" s2 andalso by_rb s2);
        check ("the stored item" ^ at ^ ": none is left, not capped, no warning")
          (OS.no_pieces s2 andalso OS.not_capped s2 "Q \<Longrightarrow> bag Bc" andalso OS.quiet s2);
        check ("the item again" ^ at ^ ": nothing") (OS.silent s3)
      end);
    val s1 = OS.hand note "the fact" 3 "Q \<Longrightarrow> hold Hc" ctxt0;
    val s2 = OS.next note "the stored item" 3 "Q \<Longrightarrow> bag Bc" s1;
    val _ = check "at 3 nothing is stopped: rb applied in the fact's own traversal"
      (OS.no_pieces s1 andalso by_rb s1 andalso OS.silent s2);
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>The item as a later part of the fact\<close>

text \<open>Q \<Longrightarrow> hold Hc \<and> bag Bc, handed over fresh: the item of the first part is the second part.
  The batch at it is on the theorem of a part, a step at the fact itself whichever part comes to it
  first: in either order rb is applied, nothing is stopped, the fact is not capped and nothing is
  said, at the limits 0 to 3 as at 4\<close>

lemma
  fixes Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_item_part.out";
    val ctxt0 = \<^context>;
    val _ = check "no entry of rb in the table before" (null (IT.rules_for ctxt0 "pt Pc"));
    val _ = ["Q \<Longrightarrow> hold Hc \<and> bag Bc", "Q \<Longrightarrow> bag Bc \<and> hold Hc"] |> List.app (fn s =>
      [0, 1, 2, 3, 4] |> List.app (fn n =>
        let val a = OS.hand note "the fact" n s ctxt0 in
          check (s ^ " at " ^ string_of_int n ^
              ": rb applied; nothing stopped, not capped, nothing said")
            (by_rb a andalso OS.no_pieces a andalso OS.not_capped a s andalso OS.silent a)
        end));
    val _ = finish ();
  \<close>
  show True ..
qed


section \<open>Two facts that stored the item; another fact that meets the piece (34)\<close>

text \<open>B2: two facts store the same item and each leaves its piece; the item continues both,
  each counting 1, the second applying nothing.  B4: the fact at 1, then the second fact at 3, 4
  and 5: it meets the piece, which begins only while the count allows; refused, the second fact
  is noted capped and prints the line although its own work is done (34)\<close>

lemma
  fixes Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_item_two.out";
    val ctxt0 = \<^context>;
    val _ = [0, 1, 2] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val a = OS.hand note "the fact" n "Q \<Longrightarrow> hold Hc" ctxt0;
        val b = OS.next note "the second fact" n "Q \<Longrightarrow> hold2 Hd" a;
        val c = OS.next note "the stored item" n "Q \<Longrightarrow> bag Bc" b;
      in
        check ("two facts" ^ at ^ ": two pieces at the item") (length (#pieces b) = 2);
        check ("the stored item" ^ at ^ ": it continues both, rb applied, none left, no warning")
          (OS.continued_at ctxt0 2 "Q \<Longrightarrow> bag Bc" c andalso
            by_rb c andalso OS.no_pieces c andalso OS.quiet c)
      end);
    val _ = [3, 4, 5] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val a = OS.hand note "the fact at 1" 1 "Q \<Longrightarrow> hold Hc" ctxt0;
        val b = OS.next note ("the second fact" ^ at) n "Q \<Longrightarrow> hold2 Hd" a;
      in
        if n < 5 then
          check ("the second fact" ^ at ^ ": the piece is not continued; capped, the line")
            (OS.not_continued b andalso OS.capped_fact b "Q \<Longrightarrow> hold2 Hd" = SOME n andalso
              OS.limit_line b)
        else
          check ("the second fact" ^ at ^ ": it continues the piece; none is left")
            (OS.continued 1 b andalso OS.no_pieces b andalso OS.quiet b)
      end);
    val _ = finish ();
  \<close>
  show True ..
qed


section \<open>Two levels below a stored item (13.3)\<close>

text \<open>hold3 has the item bag (bprod Ba Bb), on which pb gives bag Ba.  At the limit 0 the stored
  item continues its batch, and the batch at bag Ba is refused, named under the item too, which is
  capped; what pb gave, handed over, continues it.  The stored item handed over at 100 instead
  does everything.\<close>

concept 'a hold3 = hs3 :: "'a set" + assumes hx3: "bag (bprod Ba Bb)"
axiomatization He :: "int hold3"

lemma
  fixes Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_item_levels.out";
    val ctxt0 = \<^context>;
    val (item, below) = ("Q \<Longrightarrow> bag (bprod Ba Bb)", "bag (bprod Ba Bb) \<Longrightarrow> bag Ba");
    val a = OS.hand note "the fact" 0 "Q \<Longrightarrow> hold3 He" ctxt0;
    val b = OS.next note "the stored item" 0 item a;
    val c = OS.next note "what pb gave" 0 below b;
    val d = OS.next note "the stored item at 100" 100 item b;
    val _ = check "the stored item: it continues its piece; pb applied"
      (OS.continued_at ctxt0 1 item b andalso OS.adds b below);
    val _ = check "the stored item: the batch below refused, named under it; capped, the line"
      (OS.piece_named b "bag Ba \<Longrightarrow> bag Ba" item andalso OS.capped_fact b item = SOME 0 andalso
        OS.limit_line b);
    val _ = check "what pb gave: it continues that piece; none left, no warning"
      (OS.continued_at ctxt0 1 below c andalso OS.no_pieces c andalso OS.quiet c);
    val _ = check "the stored item at 100: it does the rest; none left, no warning"
      (OS.no_pieces d andalso OS.quiet d);
    val _ = finish ();
  \<close>
  show True ..
qed


section \<open>A stored item with a mark (26)\<close>

text \<open>mh has one view mf, so its item bag (mh.mf ?S) has the item rule of mh as its mark; the
  selector Simpset moves mh.mf (mkh x) to Fh x, so on Q \<Longrightarrow> mh (mkh c) the item is stored as the
  rule of its mark on the term recorded for its premise: mh (mkh c) \<Longrightarrow> bag (Fh c).  The batch
  refused at it is named under that entry too, and the item so stored, handed over, continues it\<close>

concept 'a mh = mf :: "'a bag" + assumes mx: "bag mf"

axiomatization mkh :: "nat \<Rightarrow> int mh" and Fh :: "nat \<Rightarrow> int bag"
  where hm: "mh.mf (mkh x) = Fh x"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms hm}))\<close>

lemma
  fixes Q :: bool and c :: nat
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_item_mark.out";
    val ctxt0 = \<^context>;
    val stored = "mh (mkh c) \<Longrightarrow> bag (Fh c)";
    val _ = [0, 1, 2] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val a = OS.hand note "the fact" n "Q \<Longrightarrow> mh (mkh c)" ctxt0;
        val b = OS.next note "the stored item" n stored a;
        val c = OS.next note "the stored item again" n stored b;
      in
        check ("the fact" ^ at ^ ": the item stored as the rule of its mark, its batch stopped")
          (OS.has_rule a "bag (Fh c)" stored andalso
            OS.piece_named a "bag (Fh c) \<Longrightarrow> bag (Fh c)" stored);
        check ("the stored item" ^ at ^ ": it continues the piece, rb applied, none left")
          (OS.continued_at ctxt0 1 stored b andalso
            by_rb b andalso OS.no_pieces b);
        check ("the stored item" ^ at ^ ": not capped, no warning")
          (OS.not_capped b stored andalso OS.quiet b);
        check ("the stored item again" ^ at ^ ": nothing") (OS.silent c)
      end);
    val _ = finish ();
  \<close>
  show True ..
qed


section \<open>An item with premises passed over (34)\<close>

text \<open>The item comm_group (ring.add R) of Q \<Longrightarrow> ring R is passed over; the theorem at its place is
  the rule of its mark, ring R \<Longrightarrow> comm_group (ring.add R), and the batch refused there (qa) is
  named under it.  Q \<Longrightarrow> cring R, whose list passes the same item, meets the piece: it continues it
  where the count allows, else it prints the line (34)\<close>

axiomatization qrr :: "'a ring \<Rightarrow> bool"
  where qa: "comm_group (ring.add R) \<Longrightarrow> qrr R"

declare qa [concept_extraction]

lemma
  fixes R :: "'a ring" and Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_item_passed.out";
    val ctxt0 = \<^context>;
    val _ = [2, 3, 4, 100] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val a = OS.hand note "the fact at 1" 1 "Q \<Longrightarrow> ring R" ctxt0;
        val b = OS.next note ("the second fact" ^ at) n "Q \<Longrightarrow> Items_Base.cring R" a;
      in
        check ("the fact at 1: the piece at the item is named under the rule of its mark")
          (OS.piece_named a "comm_group (ring.add R) \<Longrightarrow> comm_group (ring.add R)"
            "ring R \<Longrightarrow> comm_group (ring.add R)");
        if n = 2 then
          check ("the second fact" ^ at ^ ": the piece is not continued, the line")
            (OS.not_continued b andalso OS.limit_line b)
        else
          check ("the second fact" ^ at ^ ": it continues the piece; none is left")
            (OS.continued 1 b andalso OS.no_pieces b)
      end);
    val _ = finish ();
  \<close>
  show True ..
qed

declare qa [concept_extraction del]


section \<open>A part's place, another theorem (13.2)\<close>

text \<open>In Q \<Longrightarrow> ring R \<and> comm_group (ring.add R) the item comm_group (ring.add R) of the first part is
  passed over; its theorem is the rule of its mark, ring R \<Longrightarrow> comm_group (ring.add R), not the
  second part, though both stand on the stand-in comm_group (ring.add R) \<Longrightarrow> comm_group (ring.add R).
  The batch on that theorem, the forward-use rule qv, whose product is the entry
  ring R \<Longrightarrow> bag (bof R), is a node below: at the limits 0 to 2, in either order, it is refused,
  named under the rule of the mark, and the line is printed.  That rule handed over at the same
  limit continues it and gives the entry.  What the hand-overs leave goes to
  own_steps_item_theorem.out\<close>

axiomatization bof :: "'a ring \<Rightarrow> 'a bag"
  where qv: "comm_group (ring.add R) \<Longrightarrow> bag (bof R)"

declare qv [concept_extraction]

lemma
  fixes R :: "'a ring" and Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_item_theorem.out";
    val ctxt0 = \<^context>;
    val (mark_rule, by_qv) = ("ring R \<Longrightarrow> comm_group (ring.add R)", "ring R \<Longrightarrow> bag (bof R)");
    val stand_in = "comm_group (ring.add R) \<Longrightarrow> comm_group (ring.add R)";
    val _ =
      ["Q \<Longrightarrow> ring R \<and> comm_group (ring.add R)", "Q \<Longrightarrow> comm_group (ring.add R) \<and> ring R"]
      |> List.app (fn s =>
        [0, 1, 2] |> List.app (fn n =>
          let
            val at = " at " ^ string_of_int n;
            val a = OS.hand note "the fact" n s ctxt0;
            val b = OS.next note "the rule of the mark" n mark_rule a;
          in
            check (s ^ at ^ ": the batch on the rule of the mark refused, named under it; the line")
              (not (OS.adds a by_qv) andalso OS.piece_named a stand_in mark_rule andalso
                OS.limit_line a);
            check ("then the rule of the mark" ^ at ^ ": it continues the piece and gives " ^ by_qv)
              (OS.continued 1 b andalso OS.adds b by_qv)
          end));
    val _ = finish ();
  \<close>
  show True ..
qed

declare qv [concept_extraction del]

end
