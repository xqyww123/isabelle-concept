(*The relation route: what the limit stops at the stand-in of a row, or below it, is named under
  the entries of the product put too (CONCEPT_EXTRACTION_OWN_STEPS_PLAN.md 3.8; 13.3, 31.2 and 34
  of CONCEPT_DESIGN_B_REASONING.md), so that the product handed over meets the work and, its key
  being the stand-in of the product's entry, continues it whatever the limit.  ringI_q is a row
  under the relation qr whose concept premise stands on a view: on qr Rc the product put is
  comm_group (ring.add Rc) \<Longrightarrow> ring Rc, and the activation stands at ring Rc \<Longrightarrow> ring Rc, where
  the batch holds the forward-use rule rq and the row rs, which gives sring, whose list has one
  item that ring does not give: "rs was applied" shows as the entry
  sring Rc \<Longrightarrow> comm_group undefined.  Each check is an assertion; what the hand-overs leave goes
  to the files own_steps_relation_*.out next to this theory*)
theory Own_Steps_Relation
  imports Own_Steps_Base
begin

concept 'a sring = "'a ring" + assumes sx: "comm_group (undefined :: int group)"

axiomatization qr :: "'a ring \<Rightarrow> bool" and relq :: "'a ring \<Rightarrow> bool"
  where ringI_q: "qr R \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> ring R"
    and rq: "ring R \<Longrightarrow> relq R"
    and rs: "ring R \<Longrightarrow> sring R"

axiomatization Rc :: "int ring"
  where qr_Rc: "qr Rc"
    and prod_Rc: "comm_group (ring.add Rc) \<Longrightarrow> ring Rc"

declare ringI_q [concept_extraction] and rq [concept_extraction] and rs [concept_intro]

ML \<open>
structure RS =
struct

val product = "comm_group (ring.add Rc) \<Longrightarrow> ring Rc";
val row_item = "sring Rc \<Longrightarrow> comm_group (undefined :: int group)";

end
\<close>


section \<open>The relation fact, then its product, at the same limit\<close>

text \<open>In a proof; with a premise on the relation fact; and with the relation below a concept
  fact, which rg gives\<close>

concept 'a vring = "'a ring" + assumes vx: "comm_monoid (undefined :: int monoid)"

axiomatization opp :: "'a ring \<Rightarrow> 'a ring" and Sc :: "int ring"
  where rg: "vring R \<Longrightarrow> qr (opp R)"

declare rg [concept_extraction]

lemma
  fixes Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_relation_product.out";
    val ctxt0 = \<^context>;
    fun case_of label limits (fact, product, stand_in, row_item) =
      limits |> List.app (fn n =>
        let
          val at = " at " ^ string_of_int n;
          val a = OS.hand note (label ^ ", the relation") n fact ctxt0;
          val b = OS.next note (label ^ ", the product as put") n product a;
          val c = OS.next note (label ^ ", the product again") n product b;
        in
          check (label ^ at ^ ": the batch at the stand-in stopped, named under the product")
            (OS.piece_named a stand_in product andalso OS.limit_line a);
          check (label ^ at ^ ": the product continues the piece; rs applied, none left")
            (OS.continued_at ctxt0 1 product b andalso
              OS.has_rule b "comm_group (undefined :: int group)" row_item andalso OS.no_pieces b);
          check (label ^ at ^ ": the product is not capped, no warning")
            (OS.not_capped b product andalso OS.quiet b);
          check (label ^ at ^ ": the product again: nothing") (OS.silent c)
        end);
    val _ =
      case_of "a relation root" [0, 1, 2, 3]
        ("qr Rc", RS.product, "ring Rc \<Longrightarrow> ring Rc", RS.row_item);
    (*the larger fact lets the size reading begin the batch at 1 and above*)
    val _ =
      case_of "a relation with a premise" [0]
        ("Q \<Longrightarrow> qr Rc", "Q \<Longrightarrow> " ^ RS.product, "ring Rc \<Longrightarrow> ring Rc", RS.row_item);
    val _ = [1, 2, 3] |> List.app (fn n =>
      let val a = OS.hand note "a relation with a premise, the relation" n "Q \<Longrightarrow> qr Rc" ctxt0 in
        check ("a relation with a premise at " ^ string_of_int n ^ ": nothing stopped, rs applied")
          (OS.no_pieces a andalso OS.not_capped a "Q \<Longrightarrow> qr Rc" andalso OS.quiet a andalso
            OS.has_rule a "comm_group (undefined :: int group)" RS.row_item)
      end);
    val _ =
      case_of "a relation below a concept fact" [0, 1, 2, 3]
        ("vring Sc", "comm_group (ring.add (opp Sc)) \<Longrightarrow> ring (opp Sc)",
         "ring (opp Sc) \<Longrightarrow> ring (opp Sc)",
         "sring (opp Sc) \<Longrightarrow> comm_group (undefined :: int group)");
    val _ = finish ();
  \<close>
  show True ..
qed

declare rg [concept_extraction del]


section \<open>In a theory\<close>

text \<open>qr_Rc declared at a small limit: the theory keeps the batch at the stand-in, named under the
  product; prod_Rc declared then begins it; in a proof of that theory the product continues it\<close>

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "own_steps_relation_theory.out";
  val _ = [0, 1, 3] |> List.app (fn n =>
    let
      val at = " at " ^ string_of_int n;
      val t1 = OS.declare note "the relation" n "qr_Rc"
        (OS.below \<^theory> ("Own_Steps_Relation_" ^ string_of_int n));
      val t2 = OS.declare_next note "the product" n "prod_Rc" t1;
      val p1 = OS.declare note "the relation" n "qr_Rc"
        (OS.below \<^theory> ("Own_Steps_Relation_Proof_" ^ string_of_int n));
      val p2 = OS.hand note "the product, in a proof" n RS.product (OS.proof_of p1);
    in
      check ("the relation" ^ at ^ ": the theory keeps the batch, named under the product")
        (OS.kept_named t1 "ring Rc \<Longrightarrow> ring Rc" RS.product andalso OS.limit_line_d t1);
      check ("the product declared" ^ at ^ ": it begins the piece; rs applied, no line")
        (OS.begun_at t2 "ring Rc \<Longrightarrow> ring Rc" andalso OS.theory_has t2 RS.row_item andalso
          not (OS.limit_line_d t2));
      check ("the product in a proof of that theory" ^ at ^ ": it continues the kept piece")
        (OS.continued_any p2 andalso
          OS.has_rule p2 "comm_group (undefined :: int group)" RS.row_item andalso
          OS.no_pieces p2 andalso OS.quiet p2)
    end);
  val _ = finish ();
\<close>


section \<open>A stored item with premises below the stand-in (3.8 with 3.9)\<close>

text \<open>At ring Rc \<Longrightarrow> ring Rc the row rs gives sring, whose extra item sring Rc \<Longrightarrow> comm_group undefined
  is stored; under comm_group the forward-use rule kc and the row cgs, which gives scg, whose list
  has pt Pc.  The product continues its piece, and the stored item its own\<close>

concept 'a pt = pv :: "'a set"
axiomatization Pc :: "int pt"
concept 'a scg = "'a comm_group" + assumes gx: "pt (Pc :: int pt)"

axiomatization relk :: "'a group \<Rightarrow> bool"
  where kc: "comm_group G \<Longrightarrow> relk G" and cgs: "comm_group G \<Longrightarrow> scg G"

declare kc [concept_extraction] and cgs [concept_intro]

lemma True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_relation_item.out";
    val ctxt0 = \<^context>;
    val _ = [0, 1, 3] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val a = OS.hand note "the relation" n "qr Rc" ctxt0;
        val b = OS.next note "the product as put" n RS.product a;
        val c = OS.next note "the stored item" n RS.row_item b;
      in
        check ("the product" ^ at ^ ": it continues its piece; the item stored, its batch stopped")
          (OS.continued_at ctxt0 1 RS.product b andalso
            OS.has_rule b "comm_group (undefined :: int group)" RS.row_item andalso
            OS.piece_named b
              "comm_group (undefined :: int group) \<Longrightarrow> comm_group (undefined :: int group)"
              RS.row_item);
        check ("the stored item" ^ at ^ ": it continues its own piece; none left, no warning")
          (OS.continued_at ctxt0 1 RS.row_item c andalso OS.no_pieces c andalso OS.quiet c)
      end);
    val _ = finish ();
  \<close>
  show True ..
qed

declare kc [concept_extraction del] and cgs [concept_intro del]


section \<open>Work below the stand-in stopped by the size alone (13.2; 34)\<close>

text \<open>rf, a forward-use rule under ring, gives bag (bfor R); below the activation at the stand-in,
  ring Rc \<Longrightarrow> bag (bfor Rc) has a counted batch of its own, bq, at its stand-in, which at the
  limit 4 the size reading alone refuses (8 symbols, ring Rc \<Longrightarrow> bag (bfor Rc), against the size
  of qr Rc and the limit, the count below the limit) and at 5 begins.  At 4, the product handed
  over meets that piece and cannot continue it, rightly; ring Rc \<Longrightarrow> bag (bfor Rc) handed over
  at the same limit continues it.  At 5, the relation handed over leaves no piece\<close>

axiomatization bfor :: "'a ring \<Rightarrow> 'a bag" where rf: "ring R \<Longrightarrow> bag (bfor R)"

declare rf [concept_extraction]

lemma True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_relation_size.out";
    val ctxt0 = \<^context>;
    val below = "ring Rc \<Longrightarrow> bag (bfor Rc)";
    val _ = [4] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val a = OS.hand note "the relation" n "qr Rc" ctxt0;
        val b = OS.next note "the product as put" n RS.product a;
        val c = OS.next note "the node below" n below b;
      in
        check ("the relation" ^ at ^ ": the batch below the stand-in stopped")
          (OS.piece_named a "bag (bfor Rc) \<Longrightarrow> bag (bfor Rc)" below andalso OS.limit_line a);
        check ("the product" ^ at ^ ": it meets that piece and cannot continue it: the line")
          (OS.limit_line b andalso OS.piece_named b "bag (bfor Rc) \<Longrightarrow> bag (bfor Rc)" below);
        check ("the node below" ^ at ^ ": it continues the piece; none is left")
          (OS.continued_at ctxt0 1 below c andalso OS.no_pieces c andalso OS.quiet c)
      end);
    val a5 = OS.hand note "the relation" 5 "qr Rc" ctxt0;
    val _ = check "the relation at 5: the batch below the stand-in begins; no piece, no line"
      (OS.no_pieces a5 andalso OS.quiet a5);
    val _ = finish ();
  \<close>
  show True ..
qed

declare rf [concept_extraction del]


section \<open>A row whose conclusion stands on a term made by an instance\<close>

text \<open>twI_q is a row under the relation qt; on qt (pair Ga Ka) it gives twin (pair Ga Ka), whose
  instance term is taken apart at the stand-in (hostg, hostk of Items_Base); tq is a forward-use
  rule under twin, so that there is a counted batch at the stand-in too.  The product, put with
  its premise as the rule gives it, continues both pieces: all four entries\<close>

axiomatization qt :: "'a twin \<Rightarrow> bool" and relt :: "'a twin \<Rightarrow> bool"
  where twI_q: "qt T \<Longrightarrow> comm_group (twin.a T) \<Longrightarrow> twin T"
    and tq: "twin T \<Longrightarrow> relt T"

axiomatization Ga :: "int group" and Ka :: "int group"

declare twI_q [concept_extraction] and tq [concept_extraction]

lemma True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_relation_instance.out";
    val ctxt0 = \<^context>;
    val product = "comm_group (twin.a (pair Ga Ka)) \<Longrightarrow> twin (pair Ga Ka)";
    val _ = [0, 1, 3, 5] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val a = OS.hand note "the relation" n "qt (pair Ga Ka)" ctxt0;
        val b = OS.next note "the product as put" n product a;
      in
        check ("the relation" ^ at ^ ": the taking apart at the stand-in stopped")
          (not (OS.no_pieces a) andalso
            not (OS.has_rule a "comm_group Ga" "twin (pair Ga Ka) \<Longrightarrow> comm_group Ga"));
        check ("the product" ^ at ^ ": it continues both pieces; none is left")
          (OS.continued_at ctxt0 2 product b andalso OS.no_pieces b andalso OS.quiet b);
        check ("the product" ^ at ^ ": all four entries")
          (forall (fn (goal, rule) => OS.has_rule b goal rule)
            [("comm_group Ga", "twin (pair Ga Ka) \<Longrightarrow> comm_group Ga"),
             ("comm_group Ka", "twin (pair Ga Ka) \<Longrightarrow> comm_group Ka"),
             ("comm_group Ga", "comm_group (twin.a (pair Ga Ka)) \<Longrightarrow> comm_group Ga"),
             ("comm_group Ka", "comm_group (twin.a (pair Ga Ka)) \<Longrightarrow> comm_group Ka")])
      end);
    val _ = finish ();
  \<close>
  show True ..
qed

declare twI_q [concept_extraction del] and tq [concept_extraction del]


section \<open>Two rows under one relation\<close>

text \<open>ringI_w, a second row under qr, gives wring; its stand-in wring Rc \<Longrightarrow> wring Rc has the batch of
  the forward-use rule wq.  qr Rc leaves a piece at each stand-in, each named under its own product
  and not the other's; each product handed over continues its own piece alone\<close>

concept 'a wring = "'a ring" + assumes wx: "monoid (undefined :: int monoid)"

axiomatization relw :: "'a ring \<Rightarrow> bool"
  where ringI_w: "qr R \<Longrightarrow> monoid (ring.monoid R) \<Longrightarrow> wring R"
    and wq: "wring R \<Longrightarrow> relw R"

declare ringI_w [concept_extraction] and wq [concept_extraction]

lemma True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "own_steps_relation_rows.out";
    val ctxt0 = \<^context>;
    val (ring_in, wring_in) = ("ring Rc \<Longrightarrow> ring Rc", "wring Rc \<Longrightarrow> wring Rc");
    val w_product = "monoid (ring.monoid Rc) \<Longrightarrow> wring Rc";
    val _ = [0, 1, 3] |> List.app (fn n =>
      let
        val at = " at " ^ string_of_int n;
        val a = OS.hand note "the relation" n "qr Rc" ctxt0;
        val b = OS.next note "the product of ringI_q" n RS.product a;
        val c = OS.next note "the product of ringI_w" n w_product b;
      in
        check ("the relation" ^ at ^ ": a piece at each stand-in, named under its own product " ^
            "only; the line")
          (OS.piece_named a ring_in RS.product andalso
            not (OS.piece_named a ring_in w_product) andalso
            OS.piece_named a wring_in w_product andalso
            not (OS.piece_named a wring_in RS.product) andalso OS.limit_line a);
        check ("the product of ringI_q" ^ at ^ ": it continues its own piece; rs applied; the " ^
            "other piece stays; not capped, no warning")
          (OS.continued_at ctxt0 1 RS.product b andalso OS.adds b RS.row_item andalso
            OS.piece_named b wring_in w_product andalso OS.not_capped b RS.product andalso
            OS.quiet b);
        check ("the product of ringI_w" ^ at ^ ": it continues its own piece; none is left, no " ^
            "warning")
          (OS.continued_at ctxt0 1 w_product c andalso OS.no_pieces c andalso OS.quiet c)
      end);
    val _ = finish ();
  \<close>
  show True ..
qed

declare ringI_w [concept_extraction del] and wq [concept_extraction del]

end
