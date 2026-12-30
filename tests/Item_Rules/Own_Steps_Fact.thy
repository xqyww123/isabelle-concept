(*The steps at the fact handed over itself begin whatever the limit
  (CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md 3.1 to 3.7; 13.2 of CONCEPT_DESIGN_B_REASONING.md): its
  rules, the taking apart of its instance term, the batch at each of its entries, and the
  continuation of the work that the limit stopped before at it, the stand-in of an entry with
  premises included, whichever part of a conjunction met that work.  Nodes below look at the
  count as before.  Each check is an assertion; what the hand-overs leave goes to the files
  own_steps_*.out next to this theory*)
theory Own_Steps_Fact
  imports Own_Steps_Base
begin

axiomatization ev :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  where ev_step: "ev (Suc x) y \<Longrightarrow> ev x (Suc (Suc y))"
    and ev_turn: "ev 0 y \<Longrightarrow> ev y 0"

declare ev_step [concept_extraction] and ev_turn [concept_extraction]


section \<open>At the limits 0, 1 and 2 (3.6)\<close>

text \<open>A relation with two rules; a concept fact with the forward-use rules pb and bq; a fact on an
  instance term, whose count with the estimate is above these limits; a conjunction; a fact with
  a premise, whose batch stands at the stand-in and is measured by the fact itself (13.2), so
  that at 0 and 1 the count would stop it.  At each the fact's own steps begin, and nothing
  behind them: where nothing behind is wanted, no warning\<close>

lemma
  fixes G :: "'a group" and K :: "'a group" and Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_small_limits.out";
    val ctxt0 = \<^context>;
    fun hand tag n s = OS.hand note tag n s ctxt0;
    fun at n = " at " ^ string_of_int n;
    val ev0 = hand "a relation" 0 "ev (Suc 0) 0";
    val _ = check "a relation at 0: its own rules begin: ev 0 (Suc (Suc 0))"
      (OS.in_hand ev0 "ev 0 (Suc (Suc 0))");
    val _ = check ("a relation at 0: the rules at that product are stopped, the fact capped, " ^
        "the line; the piece, named under no entry, is dropped")
      (not (OS.in_hand ev0 "ev (Suc (Suc 0)) 0") andalso
        OS.capped_fact ev0 "ev (Suc 0) 0" = SOME 0 andalso OS.limit_line ev0 andalso
        OS.no_pieces ev0);
    val ev1 = hand "a relation" 1 "ev (Suc 0) 0";
    val _ = check "a relation at 1: two products"
      (OS.in_hand ev1 "ev (Suc (Suc 0)) 0" andalso not (OS.in_hand ev1 "ev (Suc 0) (Suc (Suc 0))"));
    val ev2 = hand "a relation" 2 "ev (Suc 0) 0";
    val _ = check "a relation at 2: three products" (OS.in_hand ev2 "ev (Suc 0) (Suc (Suc 0))");
    val _ = [0, 1] |> List.app (fn n =>
      let val b = hand "forward-use rules" n "bag (bprod Ba Bb)" in
        check ("forward-use rules" ^ at n ^ ": relb (bprod Ba Bb) and bag Ba")
          (OS.in_hand b "relb (bprod Ba Bb)" andalso OS.has b "bag Ba");
        check ("forward-use rules" ^ at n ^ ": the batch at bag Ba is stopped")
          (OS.piece_named b "bag Ba" "bag Ba" andalso not (OS.in_hand b "relb Ba"))
      end);
    val _ = [0, 1, 2, 3] |> List.app (fn n =>
      let val t = hand "an instance term" n "twin (pair G K)" in
        check ("an instance term" ^ at n ^ ": taken apart, comm_group G and comm_group K")
          (OS.has t "comm_group G" andalso OS.has t "comm_group K");
        check ("an instance term" ^ at n ^ ": not capped, no warning")
          (OS.not_capped t "twin (pair G K)" andalso OS.quiet t)
      end);
    val _ = [0, 1] |> List.app (fn n =>
      let val c = hand "a conjunction" n "bag Bc \<and> ev (Suc 0) 0" in
        check ("a conjunction" ^ at n ^ ": the rules of both parts")
          (OS.in_hand c "relb Bc" andalso OS.in_hand c "ev 0 (Suc (Suc 0))")
      end);
    val _ = [0, 1, 2] |> List.app (fn n =>
      let val p = hand "a fact with a premise" n "Q \<Longrightarrow> bag (bprod Ba Bb)" in
        check ("a fact with a premise" ^ at n ^ ": its batch at the stand-in: Q \<Longrightarrow> bag Ba")
          (OS.has_rule p "bag Ba" "Q \<Longrightarrow> bag Ba")
      end);
    val _ = finish ();
  \<close>
  show True ..
qed


section \<open>A chain under a fixed limit (3.5)\<close>

text \<open>bag (bprod (bprod Ba Bb) Bc), then the node below it, then the node below that, each
  handed over at the same limit: each continues the piece that the hand-over before left at it,
  so that the three give all three relb facts; the first two stop work below them, rightly, and
  the last leaves none.  In a proof, and as declarations in a theory, whose pieces are continued
  where a declaration's own step is of their identity\<close>

lemma True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_chain.out";
    val ctxt0 = \<^context>;
    val _ = [0, 1, 2] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val f1 = OS.hand note "the fact" n "bag (bprod (bprod Ba Bb) Bc)" ctxt0;
        val f2 = OS.next note "the node below" n "bag (bprod Ba Bb)" f1;
        val f3 = OS.next note "the node below it" n "bag Ba" f2;
      in
        check ("the fact" ^ at ^ ": work stopped below it, capped, the limit's line")
          (OS.capped_fact f1 "bag (bprod (bprod Ba Bb) Bc)" = SOME n andalso OS.limit_line f1);
        (*the traversal's own intro! additions print nothing (CONCEPT_STRENGTHEN_FIRST_PLAN.md
          1.2), where the context of the hand-over before has the rules*)
        check ("the node below" ^ at ^ ": it continues its piece and stops work below it; " ^
            "no warning of a duplicate intro!")
          (OS.continued_at ctxt0 1 "bag (bprod Ba Bb)" f2 andalso
            OS.capped_fact f2 "bag (bprod Ba Bb)" = SOME n andalso OS.limit_line f2 andalso
            not (exists (String.isPrefix "Ignoring duplicate") (#said f2)));
        check ("the node below it" ^ at ^ ": it continues its piece, none is left, no warning")
          (OS.continued_at ctxt0 1 "bag Ba" f3 andalso OS.no_pieces f3 andalso OS.quiet f3);
        check ("the three" ^ at ^ ": all three relb facts")
          (OS.in_hand f3 "relb (bprod (bprod Ba Bb) Bc)" andalso
            OS.in_hand f3 "relb (bprod Ba Bb)" andalso OS.in_hand f3 "relb Ba")
      end);
    val _ = finish ();
  \<close>
  show True ..
qed

axiomatization where f1: "bag (bprod (bprod Ba Bb) Bc)" and f2: "bag (bprod Ba Bb)"
  and f3: "bag Ba"

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "own_steps_chain_theory.out";
  val _ = [0, 1, 2] |> List.app (fn n =>
    let
      val at = " at " ^ string_of_int n;
      val thy = OS.below \<^theory> ("Own_Steps_Chain_" ^ string_of_int n);
      val d1 = OS.declare note "the fact" n "f1" thy;
      val d2 = OS.declare_next note "the node below" n "f2" d1;
      val d3 = OS.declare_next note "the node below it" n "f3" d2;
      val {pieces, begun, ...} = d3;
    in
      check ("the fact" ^ at ^ ": the theory keeps the batch at the node below, the line")
        (OS.kept_at d1 "bag (bprod Ba Bb)" andalso OS.limit_line_d d1);
      check ("the node below" ^ at ^ ": it begins that piece and leaves the batch below it")
        (OS.begun_at d2 "bag (bprod Ba Bb)" andalso OS.kept_at d2 "bag Ba" andalso
          OS.limit_line_d d2);
      check ("the node below it" ^ at ^ ": it begins its piece, no line")
        (OS.begun_at d3 "bag Ba" andalso not (OS.limit_line_d d3));
      check ("the three" ^ at ^ ": every piece kept is begun")
        (forall (fn {kind, key, ...} =>
          exists (fn (kind', key') => kind' = kind andalso key' aconv key) begun) pieces)
    end);
  val _ = finish ();
\<close>


section \<open>The continuation of work stopped at the fact itself (3.2, place 4)\<close>

text \<open>A node below with a premise, handed over itself: the batch at its entry was kept at the
  stand-in bag Ba \<Longrightarrow> bag Ba, which is its own place; it continues that piece whatever the limit.
  Under bag the rows rb and rc, which give sbag and tbag, each with an item that bag does not
  give: where they are applied, those items are stored\<close>

concept 'a sbag = "'a bag" + assumes sx: "comm_group (undefined :: int group)"
concept 'a tbag = "'a bag" + assumes tx: "comm_monoid (undefined :: int monoid)"

axiomatization where rb: "bag B \<Longrightarrow> sbag B" and rc: "bag B \<Longrightarrow> relb B \<Longrightarrow> tbag B"

declare rb [concept_intro] and rc [concept_intro]

lemma
  fixes Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_stand_in.out";
    val ctxt0 = \<^context>;
    val _ = [0, 1, 2, 3] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val h1 = OS.hand note "the fact" n "Q \<Longrightarrow> bag (bprod Ba Bb)" ctxt0;
        val h2 = OS.next note "the node below" n "Q \<Longrightarrow> bag Ba" h1;
        val h3 = OS.next note "the node below again" n "Q \<Longrightarrow> bag Ba" h2;
      in
        check ("the fact" ^ at ^ ": the batch at the stand-in of the node below is stopped")
          (OS.piece_named h1 "bag Ba \<Longrightarrow> bag Ba" "Q \<Longrightarrow> bag Ba");
        check ("the node below" ^ at ^ ": it continues the piece; none is left")
          (OS.continued_at ctxt0 1 "Q \<Longrightarrow> bag Ba" h2 andalso OS.no_pieces h2);
        check ("the node below" ^ at ^ ": not capped, no warning")
          (OS.not_capped h2 "Q \<Longrightarrow> bag Ba" andalso OS.quiet h2);
        check ("the node below" ^ at ^ ": the rows are applied")
          (OS.has_rule h2 "comm_group (undefined :: int group)"
              "sbag Ba \<Longrightarrow> comm_group (undefined :: int group)" andalso
            OS.has_rule h2 "comm_monoid (undefined :: int monoid)"
              "tbag Ba \<Longrightarrow> comm_monoid (undefined :: int monoid)");
        check ("the node below again" ^ at ^ ": nothing") (OS.silent h3 andalso null (#new h3))
      end);
    val _ = finish ();
  \<close>
  show True ..
qed


section \<open>The continuation against every part of the fact (3.2, place 4)\<close>

text \<open>A fact at a small limit, then the fact and B in one conjunction, B in either order, at the
  same limit.  J: ring R, and B its item comm_group (ring.add R), at which the forward-use rule qa
  was stopped; under comm_group also the row cgs, which gives scg, whose list has pt Pc.  G:
  bag (bprod Ba Bb), and B its product bag Ba, at which the batch of bq, rb and rc was stopped.
  Whichever part met the piece, it is the work of a part: it is continued, B's rows are applied,
  none is left, the conjunction is not capped, no warning\<close>

concept 'a pt = pv :: "'a set"
axiomatization Pc :: "int pt"
concept 'a scg = "'a comm_group" + assumes gx: "pt (Pc :: int pt)"

axiomatization qrr :: "'a ring \<Rightarrow> bool"
  where qa: "comm_group (ring.add R) \<Longrightarrow> qrr R"
    and cgs: "comm_group G \<Longrightarrow> scg G"

declare qa [concept_extraction] and cgs [concept_intro]

lemma
  fixes R :: "'a ring"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_parts.out";
    val ctxt0 = \<^context>;
    fun case_of label (fact, conj) limits ok =
      limits |> List.app (fn n =>
        let
          val at = " at " ^ string_of_int n;
          val a = OS.hand note (label ^ ", the fact") n fact ctxt0;
          val b = OS.next note (label ^ ", the conjunction") n conj a;
          val c = OS.next note (label ^ ", the conjunction again") n conj b;
        in
          check (label ^ at ^ ": the fact leaves a piece") (not (OS.no_pieces a));
          check (label ^ at ^ ": the conjunction continues it; none is left")
            (OS.continued 1 b andalso OS.no_pieces b);
          check (label ^ at ^ ": the conjunction is not capped, no warning")
            (OS.not_capped b conj andalso OS.quiet b);
          check (label ^ at ^ ": B's rules are applied") (ok b);
          check (label ^ at ^ ": the conjunction again: nothing") (OS.silent c)
        end);
    fun j b = OS.in_hand b "qrr R" andalso OS.has b "pt Pc";
    val _ = case_of "J1, the fact first" ("ring R", "ring R \<and> comm_group (ring.add R)") [0, 1] j;
    val _ = case_of "J2, the item first" ("ring R", "comm_group (ring.add R) \<and> ring R") [0, 1] j;
    val _ = finish ();
  \<close>
  show True ..
qed

declare qa [concept_extraction del] and cgs [concept_intro del]

lemma True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_parts_product.out";
    val ctxt0 = \<^context>;
    fun case_of label conj =
      [0, 1, 2] |> List.app (fn n =>
        let
          val at = " at " ^ string_of_int n;
          val a = OS.hand note (label ^ ", G") n "bag (bprod Ba Bb)" ctxt0;
          val b = OS.next note (label ^ ", the conjunction") n conj a;
          val c = OS.next note (label ^ ", the conjunction again") n conj b;
        in
          check (label ^ at ^ ": G leaves the batch at bag Ba")
            (OS.piece_named a "bag Ba" "bag Ba");
          check (label ^ at ^ ": the conjunction continues it; none is left")
            (OS.continued 1 b andalso OS.no_pieces b);
          check (label ^ at ^ ": the conjunction is not capped, no warning")
            (OS.not_capped b conj andalso OS.quiet b);
          check (label ^ at ^ ": B's rows are applied")
            (OS.in_hand b "relb Ba" andalso
              OS.has_rule b "comm_monoid (undefined :: int monoid)"
                "tbag Ba \<Longrightarrow> comm_monoid (undefined :: int monoid)");
          check (label ^ at ^ ": the conjunction again: nothing") (OS.silent c)
        end);
    val _ = case_of "G1, G first" "bag (bprod Ba Bb) \<and> bag Ba";
    val _ = case_of "G2, B first" "bag Ba \<and> bag (bprod Ba Bb)";
    val _ = finish ();
  \<close>
  show True ..
qed

end
