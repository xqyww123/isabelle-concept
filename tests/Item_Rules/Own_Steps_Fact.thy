(*The steps at the fact handed over itself begin whatever the limit
  (CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md 3.1 to 3.7; 13.2 of CONCEPT_DESIGN_B_REASONING.md): its
  rules, the taking apart of its instance term, the batch at each of its entries, and the
  continuation of the work that the limit stopped before at it, the stand-in of an entry with
  premises included, whichever part of a conjunction met that work, also where strengthening puts a
  companion in the place of what a rule gives, and by the stand-in of the fact as stated.  Nodes
  below look at the count as before.  Each check is an assertion; what the hand-overs leave goes to
  the files own_steps_*.out next to this theory*)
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

section \<open>The continuation of work stopped at the fact itself (3.2, place 4)\<close>

text \<open>A node below with a premise, handed over itself: the batch at its entry was kept at the
  stand-in bag Ba \<Longrightarrow> bag Ba, which is its own place; it continues that piece whatever the limit.
  Where the forward-use rule rb is applied, an entry concludes pt Pc\<close>

concept 'a pt = pv :: "'a set"

axiomatization Pc :: "int pt" where rb: "bag B \<Longrightarrow> pt Pc"

declare rb [concept_extraction]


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
        check ("the node below" ^ at ^ ": its rules are applied")
          (OS.has_rule h2 "pt Pc" "bag Ba \<Longrightarrow> pt Pc");
        check ("the node below again" ^ at ^ ": nothing") (OS.silent h3 andalso null (#new h3))
      end);
    val _ = finish ();
  \<close>
  show True ..
qed


section \<open>The continuation against every part of the fact (3.2, place 4)\<close>

text \<open>A fact at a small limit, then the fact and B in one conjunction, B in either order, at the
  same limit.  J: ring R, and B its item comm_group (ring.add R), at which the forward-use rule qa
  was stopped.  G: bag (bprod Ba Bb), and B its product bag Ba, at which the batch of bq and rb
  was stopped.
  Whichever part met the piece, it is the work of a part: it is continued, B's rules are applied,
  none is left, the conjunction is not capped, no warning\<close>

axiomatization qrr :: "'a ring \<Rightarrow> bool"
  where qa: "comm_group (ring.add R) \<Longrightarrow> qrr R"

declare qa [concept_extraction]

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
    fun j b = OS.in_hand b "qrr R";
    val _ = case_of "J1, the fact first" ("ring R", "ring R \<and> comm_group (ring.add R)") [0, 1] j;
    val _ = case_of "J2, the item first" ("ring R", "comm_group (ring.add R) \<and> ring R") [0, 1] j;
    val _ = finish ();
  \<close>
  show True ..
qed

declare qa [concept_extraction del]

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
          check (label ^ at ^ ": B's rules are applied") (OS.in_hand b "relb Ba");
          check (label ^ at ^ ": the conjunction again: nothing") (OS.silent c)
        end);
    val _ = case_of "G1, G first" "bag (bprod Ba Bb) \<and> bag Ba";
    val _ = case_of "G2, B first" "bag Ba \<and> bag (bprod Ba Bb)";
    val _ = finish ();
  \<close>
  show True ..
qed


section \<open>A fact that a rule gives, in whose place its companion is\<close>

text \<open>rsx_c gives monoid (group.monoid X) of rsx X.  On the instance gsub of group in comm_group
  strengthening puts the companion group (comm_group.gsub Gc Hc) in its place.  At the limits
  where the taking apart of the instance term is refused, the piece is at the companion: the trace
  names it, and the companion handed over continues it; so does the product handed over.  In a
  theory the companion declared continues the piece, and every piece kept is begun\<close>

concept_instance (in comm_group) gsub: group
  where carrier = "H" (transparent)
    mult = "monoid.mult (group.monoid \<S>)" (transparent)
    one = "monoid.one (group.monoid \<S>)" (transparent)
    inv = "group.inv \<S>" (transparent)
  for H :: "'a set"
  sorry

axiomatization rsx :: "'a group \<Rightarrow> bool"
  where rsx_c: "rsx X \<Longrightarrow> Items_Base.monoid (group.monoid X)"
axiomatization Gc :: "int group" and Hc :: "int set"
  where rsx_gsub: "rsx (comm_group.gsub Gc Hc)"
    and gsub_group: "Items_Base.group (comm_group.gsub Gc Hc)"

declare rsx_c [concept_extraction]

lemma True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_companion.out";
    val ctxt0 = \<^context>;
    val companion = "Items_Base.group (comm_group.gsub Gc Hc)";
    val product = "Items_Base.monoid (group.monoid (comm_group.gsub Gc Hc))";
    val _ = [0, 1] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val r = OS.hand note "the relation" n "rsx (comm_group.gsub Gc Hc)" ctxt0;
        val by_companion = OS.next note "the companion" n companion r;
        val by_product = OS.next note "the product" n product r;
      in
        check ("the relation" ^ at ^ ": the instance is not taken apart, named by the companion")
          (OS.tells ctxt0 ("instance not taken apart: ", "") companion r andalso
            not (OS.tells ctxt0 ("instance not taken apart: ", "") product r));
        check ("the companion" ^ at ^ ": it continues the piece; none is left, no line")
          (OS.continued 1 by_companion andalso not (OS.not_continued by_companion) andalso
            OS.no_pieces by_companion andalso not (OS.limit_line by_companion));
        check ("the product" ^ at ^ ": it continues the piece") (OS.continued 1 by_product)
      end);
    val _ = finish ();
  \<close>
  show True ..
qed

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "own_steps_companion_theory.out";
  val _ = [0, 1] |> List.app (fn n =>
    let
      val at = " at " ^ string_of_int n;
      val thy = OS.below \<^theory> ("Own_Steps_Companion_" ^ string_of_int n);
      val d1 = OS.declare note "the relation" n "rsx_gsub" thy;
      val d2 = OS.declare_next note "the companion" n "gsub_group" d1;
    in
      check ("the relation" ^ at ^ ": the taking apart is kept at the companion")
        (OS.kept_at d1 "Items_Base.group (comm_group.gsub Gc Hc)");
      check ("the companion" ^ at ^ ": it continues the piece, every piece is begun, no line")
        (OS.continued_d d2 andalso OS.all_begun d2 andalso not (OS.limit_line_d d2))
    end);
  val _ = finish ();
\<close>

declare rsx_c [concept_extraction del]


section \<open>The stand-in of a stated key that is not its entry\<close>

text \<open>The item monoid (tw Zk) of kt Zk is moved to monoid (group.monoid gi), whose companion on
  the instance gi is group gi.  The forward-use rule fg is asked at monoid (group.monoid gi), which
  the definition of group gives below the companion, and at the limit 3 its batch is refused
  there, on that fact's stand-in.  The item as a statement writes it has this stand-in, though its
  entry is the companion: it continues the piece whatever its limit.  The companion has not: at
  the limit 0 it does not continue it\<close>

concept_instance gi: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)
    one = "0" (transparent)  inv = "uminus" (transparent)
  sorry

axiomatization tw :: "'a monoid \<Rightarrow> 'a monoid"
concept 'a kt = "'a monoid" + assumes kt_i: "Items_Base.monoid (tw \<S>)"

axiomatization Zk :: "int monoid" and rg :: "'a group \<Rightarrow> bool"
  where tw_Zk: "tw Zk = group.monoid gi"
    and fg: "Items_Base.monoid (group.monoid G) \<Longrightarrow> rg G"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms tw_Zk}))\<close>

declare fg [concept_extraction]

lemma
  fixes Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_stated_key.out";
    val ctxt0 = \<^context>;
    val stand_in =
      "Items_Base.monoid (group.monoid gi) \<Longrightarrow> Items_Base.monoid (group.monoid gi)";
    val companion = "Q \<Longrightarrow> Items_Base.group gi";
    val name = "kt Zk \<Longrightarrow> Items_Base.group gi";
    val f = OS.hand note "the fact" 3 "Q \<Longrightarrow> kt Zk" ctxt0;
    val by_item = OS.next note "the item" 0 "Q \<Longrightarrow> Items_Base.monoid (group.monoid gi)" f;
    val by_companion = OS.next note "the companion" 0 companion f;
    val _ = check "the fact at 3: one piece, at the stand-in below the companion"
      (length (#pieces f) = 1 andalso OS.piece_named f stand_in name);
    val _ = check "the item at 0: its entry is the companion, and it continues the piece"
      (OS.adds by_item companion andalso OS.continued 1 by_item andalso
        not (OS.not_continued by_item) andalso not (OS.piece_named by_item stand_in name));
    val _ = check "the companion at 0: it does not continue the piece"
      (OS.not_continued by_companion andalso not (OS.continued_any by_companion) andalso
        OS.piece_named by_companion stand_in name);
    val _ = finish ();
  \<close>
  show True ..
qed

end
