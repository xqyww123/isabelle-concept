(*A stored item with premises: what the limit stops at it is named under the item as it is stored
  too (CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md 3.9; 13.3, 26 and 34 of CONCEPT_DESIGN_B_REASONING.md),
  so that the item handed over meets the work and, its place being the stand-in of its own entry,
  continues it whatever the limit.  hold has one item without a mark, bag Bc, stored on
  Q \<Longrightarrow> hold Hc as Q \<Longrightarrow> bag Bc; under bag the forward-use rule bq and the row rb, which gives
  sbag, whose list has one item that bag does not give: "rb was applied" shows as the entry
  sbag Bc \<Longrightarrow> pt Pc.  Where the item is itself a later part of the fact, the batch at it is a
  step at the fact itself whichever part comes to it first (13.2), by its theorem, not by its
  place: a batch on another theorem at the same stand-in stays a node below.  The extra item of
  the forward half and the two levels are in Own_Steps_Extra and Own_Steps_Deep, apart from the
  rules declared here.  Each check is an assertion; what the hand-overs leave goes to the files
  own_steps_item_*.out next to this theory*)
theory Own_Steps_Item
  imports Own_Steps_Base
begin

concept 'a pt = pv :: "'a set"
axiomatization Pc :: "int pt"
concept 'a sbag = "'a bag" + assumes sx: "pt (Pc :: int pt)"
concept 'a hold = hs :: "'a set" + assumes hx: "bag (Bc :: int bag)"
concept 'a hold2 = hs2 :: "'a set" + assumes hx2: "bag (Bc :: int bag)"

axiomatization where rb: "bag B \<Longrightarrow> sbag B"
declare rb [concept_intro]

axiomatization Hc :: "int hold" and Hd :: "int hold2" and Qc :: bool
  where qh: "Qc \<Longrightarrow> hold Hc" and qb: "Qc \<Longrightarrow> bag Bc"


section \<open>The item after its fact, in a proof and in a theory\<close>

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
          (OS.continued_at ctxt0 1 "Q \<Longrightarrow> bag Bc" s2 andalso
            OS.has_rule s2 "pt Pc" "sbag Bc \<Longrightarrow> pt Pc");
        check ("the stored item" ^ at ^ ": none is left, not capped, no warning")
          (OS.no_pieces s2 andalso OS.not_capped s2 "Q \<Longrightarrow> bag Bc" andalso OS.quiet s2);
        check ("the item again" ^ at ^ ": nothing") (OS.silent s3)
      end);
    val s1 = OS.hand note "the fact" 3 "Q \<Longrightarrow> hold Hc" ctxt0;
    val s2 = OS.next note "the stored item" 3 "Q \<Longrightarrow> bag Bc" s1;
    val _ = check "at 3 nothing is stopped: rb applied in the fact's own traversal"
      (OS.no_pieces s1 andalso OS.has_rule s1 "pt Pc" "sbag Bc \<Longrightarrow> pt Pc" andalso OS.silent s2);
    val _ = finish ();
  \<close>
  show True ..
qed

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "own_steps_item_theory.out";
  val _ = [0, 1, 2] |> List.app (fn n =>
    let
      val at = " at " ^ string_of_int n;
      val thy = OS.below \<^theory> ("Own_Steps_Item_" ^ string_of_int n);
      val t1 = OS.declare note "the fact" n "qh" thy;
      val t2 = OS.declare_next note "the stored item" n "qb" t1;
    in
      check ("the fact" ^ at ^ ": the kept piece is named under the item's entry")
        (OS.kept_named t1 "bag Bc \<Longrightarrow> bag Bc" "Qc \<Longrightarrow> bag Bc" andalso OS.limit_line_d t1);
      check ("the stored item" ^ at ^ ": it begins the kept piece, no line")
        (OS.begun_at t2 "bag Bc \<Longrightarrow> bag Bc" andalso OS.continued_d t2 andalso
          not (OS.limit_line_d t2) andalso OS.theory_has t2 "sbag Bc \<Longrightarrow> pt Pc")
    end);
  val _ = finish ();
\<close>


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
    val by_rb = "sbag Bc \<Longrightarrow> pt Pc";
    val _ = check "rb's entry is not in the table before" (not (IT.has_rule ctxt0 "pt Pc" by_rb));
    val _ = ["Q \<Longrightarrow> hold Hc \<and> bag Bc", "Q \<Longrightarrow> bag Bc \<and> hold Hc"] |> List.app (fn s =>
      [0, 1, 2, 3, 4] |> List.app (fn n =>
        let val a = OS.hand note "the fact" n s ctxt0 in
          check (s ^ " at " ^ string_of_int n ^
              ": rb applied; nothing stopped, not capped, nothing said")
            (OS.adds a by_rb andalso OS.no_pieces a andalso OS.not_capped a s andalso OS.silent a)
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
            OS.has_rule c "pt Pc" "sbag Bc \<Longrightarrow> pt Pc" andalso OS.no_pieces c andalso OS.quiet c)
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
            OS.has_rule b "pt Pc" "sbag (Fh c) \<Longrightarrow> pt Pc" andalso OS.no_pieces b);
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
  the rule of its mark, ring R \<Longrightarrow> comm_group (ring.add R), and the batch refused there (qa, cgs) is
  named under it.  Q \<Longrightarrow> cring R, whose list passes the same item, meets the piece: it continues it
  where the count allows, else it prints the line (34)\<close>

concept 'a scg = "'a comm_group" + assumes gx: "pt (Pc :: int pt)"

axiomatization qrr :: "'a ring \<Rightarrow> bool"
  where qa: "comm_group (ring.add R) \<Longrightarrow> qrr R"
    and cgs: "comm_group G \<Longrightarrow> scg G"

declare qa [concept_extraction] and cgs [concept_intro]

lemma
  fixes R :: "'a ring" and Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_item_passed.out";
    val ctxt0 = \<^context>;
    val _ = [3, 4, 5, 100] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val a = OS.hand note "the fact at 1" 1 "Q \<Longrightarrow> ring R" ctxt0;
        val b = OS.next note ("the second fact" ^ at) n "Q \<Longrightarrow> Items_Base.cring R" a;
      in
        check ("the fact at 1: the piece at the item is named under the rule of its mark")
          (OS.piece_named a "comm_group (ring.add R) \<Longrightarrow> comm_group (ring.add R)"
            "ring R \<Longrightarrow> comm_group (ring.add R)");
        if n = 3 then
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

declare qa [concept_extraction del] and cgs [concept_intro del]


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
