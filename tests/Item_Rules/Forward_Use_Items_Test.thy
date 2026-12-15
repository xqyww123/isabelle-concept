(*Forward-use rules in a traversal (28 and 31.4 of CONCEPT_DESIGN_B_REASONING.md; part_d_plan.md
  3.2): where they act, on the form of a walked concept fact and through its definitional
  ancestors, the predicate concept included; their products, with the premises of the place's
  theorem; the count, the limit, the continuation, of a piece that the theory keeps too, and a
  fact taken apart again; the identical-fact skip, which holds only without premises, and the
  root; the path, the items before in the activation among it, whose refusal is not a use; the
  items that an activation passes over, which stay passed over; the items that the
  conclusion of a row gives beyond those of its fact (31.2); a rule that comes back to itself,
  and its next round; a rule whose first premise names a part (5.8 of DECISION.md of
  concept_B2_forward_use_rules_pending_2026-12-14); and the activation list of a concept declared
  after such a rule (4.7 there, test 8).  Each check is an assertion; what is checked goes to the
  files forward_use_*.out next to this theory*)
theory Forward_Use_Items_Test
  imports Items_Base
begin

ML \<open>
structure FU =
struct

structure R = Concept_Reasoner;

(*the context with the facts handed over as a statement hands them: taken apart, and then in the
  lookup table*)
fun handed facts ctxt =
  let val (ths, ctxt') = Assumption.add_assumes (map (Thm.cterm_of ctxt o IT.prop ctxt) facts) ctxt
  in R.extract_concepts ths ctxt' end;
fun handed_at n ctxt s = handed [s] (Config.put R.extraction_limit n ctxt);

(*whether the lookup table has s, which is no concept fact: those go into the intro table
  alone (lookup_parts)*)
fun in_hand ctxt s = is_some (R.lookup_fact ctxt (IT.prop ctxt s));
(*the least limit up to 20 at which s, handed over, puts goal into the lookup table*)
fun least_in_hand ctxt goal s =
  find_first (fn n => in_hand (handed_at n ctxt s) goal) (0 upto 20);

fun stopped ctxt = #stopped (R.destruction_state ctxt);

(*the entries for goal that conclude it, with premises or without*)
fun concluding ctxt goal =
  IT.rules_for ctxt goal |> filter (fn r =>
    Logic.strip_imp_concl r aconv R.canonical (IT.prop ctxt goal));

end
\<close>


section \<open>pg on a fact, on a fact with premises, and at an item, on its form (28; R1-1)\<close>

text \<open>pg is filed under group; a comm_group fact on gprod A B reaches it through the
  definition of comm_group.  The product is made of the fact's theorem, premises and all.  The
  selector Simpset rewrites ring.add Zd to gprod G0 H0: the item comm_group (ring.add Zd) of
  ring's list has that form, on which pg acts (5.8, test 6).  sqg's list has the item
  comm_group (gprod S S): there pg would give group S, which the path has from sqg S, so it is
  refused; handed over alone, comm_group (gprod T T) gives group T; and at the item of sqh,
  comm_group (gprod (f3 n0 S) S), whose group (f3 n0 S) no fact or item before it gives, pg acts.
  At the item comm_group (gprod g g) of sqg_part, the item group g before it in the list is on the
  path (31.4), so pg is refused: else group g would be stored, one more count.  The item
  group (f3 n0 S) of sqg_if holds only under tp one, so it is not on the path of the later item
  comm_group (gprod (f3 n0 S) S), where pg gives it without premises.
  Concept facts go into the table, not into the lookup table (lookup_parts).\<close>

axiomatization gprod :: "'a group \<Rightarrow> 'b group \<Rightarrow> ('a \<times> 'b) group"

concept 'a sqg = "'a group" + assumes sq_prod: "comm_group (gprod \<S> \<S>)"
concept 'a sqh = "'a group" + assumes sqh_prod: "comm_group (gprod (f3 n0 \<S>) \<S>)"
concept 'a sqg_part = g: "'a group" + assumes sqg_part_prod: "comm_group (gprod g g)"
concept 'a sqg_if = "'a group" +
  assumes if_group: "tp one \<Longrightarrow> Items_Base.group (f3 n0 \<S>)"
    and if_prod: "comm_group (gprod (f3 n0 \<S>) \<S>)"

axiomatization where pg: "Items_Base.group (gprod G H) \<Longrightarrow> Items_Base.group G"

declare pg [concept_extraction]

axiomatization Zd :: "(int \<times> int) ring" and G0 :: "int group" and H0 :: "int group"
  where zd: "ring.add Zd = gprod G0 H0"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms zd}))\<close>

lemma
  fixes A :: "'a group" and B :: "'b group" and Q :: bool and T :: "'a group"
    and Tg :: "'a sqg_part"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_pg.out";
    val ctxt0 = \<^context>;
    val first = IT.assumed ["comm_group (gprod A B)"] ctxt0;
    val _ = check "on comm_group (gprod A B), through the definition: group A"
      (IT.has first "Items_Base.group A");
    val premised = IT.assumed ["Q \<Longrightarrow> comm_group (gprod A B)"] ctxt0;
    val _ = check "on a fact with premises: the product keeps them"
      (IT.has_rule premised "Items_Base.group A" "Q \<Longrightarrow> Items_Base.group A");
    val _ = check "on a fact with premises: no group A without them"
      (not (IT.has premised "Items_Base.group A"));
    val item = IT.assumed ["ring Zd"] ctxt0;
    val _ = check "at the item comm_group (ring.add Zd), on its form: group G0"
      (IT.has item "Items_Base.group G0");
    val _ = check "sqg T: at its item comm_group (gprod T T) the path refuses pg"
      (not (IT.has (IT.assumed ["sqg T"] ctxt0) "Items_Base.group T"));
    val _ = check "comm_group (gprod T T) handed over alone: group T"
      (IT.has (IT.assumed ["comm_group (gprod T T)"] ctxt0) "Items_Base.group T");
    val _ = check "sqh T: at its item comm_group (gprod (f3 n0 T) T) pg acts"
      (IT.has (IT.assumed ["sqh T"] ctxt0) "Items_Base.group (f3 n0 T)");
    val _ = check "sqg_part Tg: at its item comm_group (gprod g g) the item group g refuses pg"
      (not (IT.has (IT.assumed ["sqg_part Tg"] ctxt0) "Items_Base.group (sqg_part.g Tg)"));
    val _ = check "sqg_if T: the item group (f3 n0 T) under tp one does not refuse pg"
      (IT.has (IT.assumed ["sqg_if T"] ctxt0) "Items_Base.group (f3 n0 T)");
    val _ = finish ();
  \<close>
  show True ..
qed

declare pg [concept_extraction del]


section \<open>A refusal by the path is not a use (28; check 2 of 31.4)\<close>

text \<open>One theorem reaches the item comm_group (sq A) twice: below H ==> cc2 A, where the path
  has comm_group A from the definition of cc2, so that ps is refused there, and below
  H2 ==> cyc A, where it is not.  Recorded as a use, the refusal would keep ps from the second
  route in one order of the conjuncts; so both orders store the same.\<close>

axiomatization sq :: "'a group \<Rightarrow> 'a group"

concept 'a cyc = "'a group" + assumes cy_sq: "comm_group (sq \<S>)"
concept 'a cc2 = "'a cyc" + assumes cc_comm: "comm_group \<S>"

axiomatization where ps: "comm_group (sq G) \<Longrightarrow> comm_group G"

declare ps [concept_extraction]

lemma
  fixes A :: "'a group" and H :: bool and H2 :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_path_refusal.out";
    val ctxt0 = \<^context>;
    fun stored s = FU.concluding (IT.assumed [s] ctxt0) "comm_group A";
    val one = stored "(H \<longrightarrow> cc2 A) \<and> (H2 \<longrightarrow> cyc A)";
    val other = stored "(H2 \<longrightarrow> cyc A) \<and> (H \<longrightarrow> cc2 A)";
    val _ = note ("what concludes comm_group A, cc2 first: " ^ commas (map (IT.show ctxt0) one));
    val _ = note ("what concludes comm_group A, cyc first: " ^ commas (map (IT.show ctxt0) other));
    val _ = check "cc2 A alone: the path refuses ps" (null (stored "H \<longrightarrow> cc2 A"));
    val _ = check "cc2 first: ps acts on the route of cyc A" (not (null one));
    val _ = check "cyc first: ps acts on the route of cyc A" (not (null other));
    val _ = check "both orders store the same" (eq_set (op aconv) (one, other));
    val _ = finish ();
  \<close>
  show True ..
qed

declare ps [concept_extraction del]

text \<open>On Zc the selector Simpset moves the item, so that it is stored, as
  cyc Zc ==> comm_group (dbl Zc Hc), by whichever route comes first.  Below H ==> cc2 Zc the path
  refuses pd there.  The table is not read at a theorem with premises, so below H2 ==> cyc Zc pd
  is asked although the table has that theorem: in every order, in one fact and in two,
  cyc Zc ==> comm_group Zc is stored.  Without premises cc2 Zc itself gives comm_group Zc.\<close>

axiomatization dbl :: "'a group \<Rightarrow> 'a group \<Rightarrow> 'a group"
  where pd: "comm_group (dbl G H) \<Longrightarrow> comm_group G"

axiomatization Zc :: "int group" and Hc :: "int group" where sq_zc: "sq Zc = dbl Zc Hc"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms sq_zc}))\<close>

declare pd [concept_extraction]

lemma
  fixes H :: bool and H2 :: bool
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_stored_item.out";
    fun handed facts = fold (fn fact => IT.assumed [fact]) facts \<^context>;
    val product = "cyc Zc \<Longrightarrow> comm_group Zc";
    fun stores facts = IT.has_rule (handed facts) "comm_group Zc" product;
    val (below_H, below_H2) = ("H \<Longrightarrow> cc2 Zc", "H2 \<Longrightarrow> cyc Zc");
    val _ = check "cc2 Zc alone: the item is stored"
      (IT.has_rule (handed [below_H]) "comm_group (dbl Zc Hc)"
        "cyc Zc \<Longrightarrow> comm_group (dbl Zc Hc)");
    val _ = check "cc2 Zc alone: the path refuses pd" (not (stores [below_H]));
    val _ = check "cc2 Zc first, in one fact"
      (stores ["(H \<longrightarrow> cc2 Zc) \<and> (H2 \<longrightarrow> cyc Zc)"]);
    val _ = check "cyc Zc first, in one fact"
      (stores ["(H2 \<longrightarrow> cyc Zc) \<and> (H \<longrightarrow> cc2 Zc)"]);
    val _ = check "cc2 Zc first, in two facts" (stores [below_H, below_H2]);
    val _ = check "cyc Zc first, in two facts" (stores [below_H2, below_H]);
    val _ = check "without premises, cc2 Zc first: comm_group Zc proved"
      (IT.proves (handed ["cc2 Zc \<and> cyc Zc"]) "comm_group Zc");
    val _ = check "without premises, cyc Zc first: comm_group Zc proved"
      (IT.proves (handed ["cyc Zc \<and> cc2 Zc"]) "comm_group Zc");
    val _ = finish ();
  \<close>
  show True ..
qed

declare pd [concept_extraction del]


section \<open>At a walked fact without premises (31.2, 31.4)\<close>

text \<open>At cyc (gprod A B) the rule ccg gives comm_group (gprod A B), which is walked with a
  theorem without premises.  pcg acts there alone: the definition of cyc does not give
  comm_group (gprod A B).\<close>

axiomatization
  where ccg: "cyc G \<Longrightarrow> comm_group G"
    and pcg: "comm_group (gprod G H) \<Longrightarrow> comm_group G"

declare ccg [concept_intro] and pcg [concept_extraction]

lemma
  fixes A :: "'a group" and B :: "'b group"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_entailment.out";
    val _ = check "at the walked comm_group (gprod A B), without premises: comm_group A"
      (IT.has (IT.assumed ["cyc (gprod A B)"] \<^context>) "comm_group A");
    val _ = finish ();
  \<close>
  show True ..
qed

declare pcg [concept_extraction del]

text \<open>kc is asked at comm_group G, walked from cyc G, only where the table does not have it
  (28).  Where the table has it, cyc G counts 1, and the batch at the item comm_group (sq G) gives
  relk (sq G) at the limit 2.  Where it has not, the batch at the walked comm_group G counts 1
  before that: the limit 3.\<close>

axiomatization relk :: "'a group \<Rightarrow> bool"
  where kc: "comm_group G \<Longrightarrow> relk G"

declare kc [concept_extraction]

lemma
  fixes G :: "'a group"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_walked_in_table.out";
    val ctxt0 = \<^context>;
    fun least ctxt = FU.least_in_hand ctxt "relk (sq G)" "cyc G";
    val without = least ctxt0;
    val known = least (FU.handed ["comm_group G"] ctxt0);
    val _ = note ("the least limits for relk (sq G): the table without comm_group G " ^
      IT.limit_text without ^ ", with it " ^ IT.limit_text known);
    val _ = check "without comm_group G in the table, kc is asked at the walked fact"
      (without = SOME 3);
    val _ = check "with comm_group G in the table, it is not: no batch there" (known = SOME 2);
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>The limit 1 refuses the batch of kc at comm_group G, so that the entry has not had kc.
  cyc G walks comm_group G, where kc is left out as the table has it; there it meets the entry, and
  the stopped batch goes on (4A.5).\<close>

lemma
  fixes G :: "'a group"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_walked_meets.out";
    val traced = Config.put Concept_Reasoner.extraction_trace true \<^context>;
    val stopped_ctxt = FU.handed_at 1 traced "comm_group G";
    val _ = check "at the limit 1: the batch at comm_group G is stopped work"
      (IT.has stopped_ctxt "comm_group G" andalso not (null (FU.stopped stopped_ctxt)));
    val _ = check "at the limit 1: no relk G" (not (FU.in_hand stopped_ctxt "relk G"));
    val (met, at_meeting) = IT.warned (FU.handed_at 100 stopped_ctxt) "cyc G";
    val _ = List.app note at_meeting;
    val _ = check "comm_group G walked from cyc G meets its entry: the piece is continued"
      (exists (String.isSubstring "continued 1 piece") at_meeting);
    val _ = check "... and kc acts in it: relk G" (FU.in_hand met "relk G");
    val _ = check "... no work is left" (null (FU.stopped met));
    val _ = finish ();
  \<close>
  show True ..
qed

declare ccg [concept_intro del] and kc [concept_extraction del]


section \<open>A rule whose first premise names a part (DECISION.md 5.8)\<close>

text \<open>qa's first premise is on ring.add.  1: on the variable R the fast step passes the item
  comm_group (ring.add R) over, and qa acts on its record; ring R counts 1 and the batch 1, the
  item nothing, so that qs_qr acts on qr R at the limit 3.  2: on Zr the item's form is
  comm_group Za, which qa does not match: no batch, so the work that the limit stops is that
  without qa.  3: the node equation of kk rewrites ring.add (kk.r X) to kk.M X.  5: with rq, whose
  premise is on the structure itself, kk X gives qr (kk.r X).  And a batch at the item, refused at
  the limit 1.  Handed over again at a higher limit, ring R is taken apart again from where it
  was (4A.5): the batch is made anew and the piece left before is dropped, not continued.  The
  piece is continued where another fact meets it: cring R, whose activation passes over the
  same item, which reaches the entries that the piece is named under; the batch that cring R
  makes there comes first, so that the piece finds qa used.\<close>

concept 'a kk = M: "'a comm_group" + r: "'a ring" where add = M

axiomatization qr :: "'a ring \<Rightarrow> bool" and qs :: "'a ring \<Rightarrow> bool"
  where qa: "comm_group (ring.add R) \<Longrightarrow> qr R"
    and qs_qr: "qr R \<Longrightarrow> qs R"
    and rq: "ring R \<Longrightarrow> qr R"

axiomatization Zr :: "int ring" and Za :: "int group" where za: "ring.add Zr = Za"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms za}))\<close>

ML \<open>
  (*the pieces of work that the limit stops on ring Zr at the limits 0 to 8, before qa*)
  val zr_stopped_without_qa =
    map (fn n => length (FU.stopped (IT.assumed_at_limit n \<^context> "ring Zr"))) (0 upto 8);
\<close>

declare qa [concept_extraction] and qs_qr [concept_extraction]

lemma
  fixes R :: "'a ring" and X :: "'a kk"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_part.out";
    val ctxt0 = \<^context>;
    val var = FU.handed ["ring R"] ctxt0;
    val _ = check "1: qr R in hand" (FU.in_hand var "qr R");
    val _ = check "1: the item is not stored" (not (IT.has var "comm_group (ring.add R)"));
    val qr_limit = FU.least_in_hand ctxt0 "qr R" "ring R";
    val qs_limit = FU.least_in_hand ctxt0 "qs R" "ring R";
    val _ = note ("1: the least limits: qr R " ^ IT.limit_text qr_limit ^ ", qs R " ^
      IT.limit_text qs_limit);
    val _ = check "1: ring R counts 1, the item nothing: qr R at 2" (qr_limit = SOME 2);
    val _ = check "1: the batch counts 1: qs R at 3" (qs_limit = SOME 3);
    val _ = check "2: no qr Zr" (not (FU.in_hand (FU.handed ["ring Zr"] ctxt0) "qr Zr"));
    val _ = check "2: the work stopped at each limit is that without qa"
      (map (fn n => length (FU.stopped (IT.assumed_at_limit n ctxt0 "ring Zr"))) (0 upto 8) =
        zr_stopped_without_qa);
    val _ = check "3: kk X gives no qr (kk.r X)"
      (not (FU.in_hand (FU.handed ["kk X"] ctxt0) "qr (kk.r X)"));
    val _ = check "3: ring (kk.r X) gives no qr (kk.r X)"
      (not (FU.in_hand (FU.handed ["ring (kk.r X)"] ctxt0) "qr (kk.r X)"));
    (*the batch at the item that is not stored: refused; then ring R taken apart again, and
      the piece met through cring R*)
    val traced = Config.put Concept_Reasoner.extraction_trace true ctxt0;
    val (stopped_ctxt, warnings) = IT.warned (FU.handed_at 1 traced) "ring R";
    val _ = List.app note warnings;
    val _ = check "at the limit 1: no qr R" (not (FU.in_hand stopped_ctxt "qr R"));
    val _ = check "at the limit 1: the batch is stopped work"
      (not (null (FU.stopped stopped_ctxt)));
    val _ = check "at the limit 1: the trace says so"
      (exists (String.isSubstring "not taken further") warnings);
    val (again, later) = IT.warned (FU.handed_at 100 stopped_ctxt) "ring R";
    val _ = List.app note later;
    val _ = check "ring R handed over again: taken apart again"
      (exists (String.isSubstring "takes a fact apart again") later);
    val _ = check "ring R handed over again: qr R" (FU.in_hand again "qr R");
    val _ = check "ring R handed over again: no work is left" (null (FU.stopped again));
    val _ = check "ring R handed over again: the piece is dropped, not continued"
      (not (exists (String.isSubstring "continued") later));
    val (met, at_meeting) = IT.warned (FU.handed_at 100 stopped_ctxt) "Items_Base.cring R";
    val _ = List.app note at_meeting;
    val _ = check "cring R meets the piece: it is continued"
      (exists (String.isSubstring "continued 1 piece") at_meeting);
    val _ = check "cring R: qr R, from its own batch at the item" (FU.in_hand met "qr R");
    val _ = check "cring R meets the piece: no work is left" (null (FU.stopped met));
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>cring_field has a premise besides its concept fact, and field's list has no concept fact
  that cring's does not give: on the variable R its row takes no item (31.2), so that qa acts on
  comm_group (ring.add R) once, at the item of cring R itself, and qr R comes at the limit 2.
  Taken whole, field's list would hand that item to qa under premises first, in a batch that
  counts 1, and qr R would come at 3.\<close>

axiomatization side :: "'a ring \<Rightarrow> bool"
  where cring_field:
    "Items_Base.cring R \<Longrightarrow> side R \<Longrightarrow> Items_Base.field R"

declare cring_field [concept_intro]

lemma
  fixes R :: "'a ring"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_extra_items.out";
    val least = FU.least_in_hand \<^context> "qr R" "Items_Base.cring R";
    val _ = note ("the least limit for qr R from cring R: " ^ IT.limit_text least);
    val _ = check "cring R counts 1, the row of cring_field nothing: qr R at 2" (least = SOME 2);
    val _ = finish ();
  \<close>
  show True ..
qed

declare cring_field [concept_intro del]

declare rq [concept_extraction]

lemma
  fixes X :: "'a kk"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_part_remedy.out";
    val _ = check "5: with rq, kk X gives qr (kk.r X)"
      (FU.in_hand (FU.handed ["kk X"] \<^context>) "qr (kk.r X)");
    val _ = finish ();
  \<close>
  show True ..
qed

declare qa [concept_extraction del] and qs_qr [concept_extraction del]
  and rq [concept_extraction del]

text \<open>cv's first premise is of the predicate concept, on the view ring.monoid R.  The path has
  that concept on R from ring R, and reads ring.monoid R as R, the term below the views of major
  parents; the predicate concept is asked at the item monoid (ring.monoid R) all the same.\<close>

axiomatization qv :: "'a ring \<Rightarrow> bool"
  where cv: "concept (ring.monoid R) \<Longrightarrow> qv R"

declare cv [concept_extraction]

lemma
  fixes R :: "'a ring"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_predicate.out";
    val _ = check "the predicate concept is asked on a view that the path covers: qv R"
      (FU.in_hand (FU.handed ["ring R"] \<^context>) "qv R");
    val _ = finish ();
  \<close>
  show True ..
qed

declare cv [concept_extraction del]


section \<open>The count, the limit and the root (28, 31.5)\<close>

text \<open>bag's list is empty, so that nothing waits in the estimate.  pb and bq act on
  bag (bprod Ba Bb) in one batch, which counts 1; their product bag Ba counts 1 as a fact, and bq
  acts on it in the next round, at the limit 4.  The table of the theory has bag (bprod Bc Bd):
  that fact, handed over, is not activated, but the forward-use rules act on it as the root of
  the traversal.  A batch refused at the fact handed over is made anew where that fact is handed
  over again at a higher limit: the fact is taken apart again (4A.5).  Where pb gives that fact
  from bag (bprod (bprod Ba Bb) Bc), it is passed over and only meets its entry, and the piece
  is continued: bag Ba comes from the piece alone.\<close>

concept 'a bag = elems :: "'a set"
concept 'a bag2 = "'a bag" + assumes b2: "elems \<noteq> {}"

axiomatization bprod :: "'a bag \<Rightarrow> 'b bag \<Rightarrow> ('a \<times> 'b) bag"
  and relb :: "'a bag \<Rightarrow> bool" and fin2 :: "'a bag \<Rightarrow> bool"
  where pb: "bag (bprod B C) \<Longrightarrow> bag B"
    and bq: "bag B \<Longrightarrow> relb B"
    and pb2: "bag2 (bprod B C) \<Longrightarrow> bag2 B"
    and bI: "bag B \<Longrightarrow> fin2 B \<Longrightarrow> bag2 B"

axiomatization Ba :: "int bag" and Bb :: "int bag" and Bc :: "int bag" and Bd :: "int bag"
  where bcd: "bag (bprod Bc Bd)"

declare bcd [concept_intro]
declare pb [concept_extraction] and bq [concept_extraction] and pb2 [concept_extraction]

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "forward_use_count.out";
  val ctxt0 = \<^context>;
  val fact = "bag (bprod Ba Bb)";
  val on_fact = FU.least_in_hand ctxt0 "relb (bprod Ba Bb)" fact;
  val on_product = FU.least_in_hand ctxt0 "relb Ba" fact;
  val _ = note ("the least limits: relb (bprod Ba Bb) " ^ IT.limit_text on_fact ^ ", relb Ba " ^
    IT.limit_text on_product);
  val _ = check "the fact counts 1 and its batch 1: relb (bprod Ba Bb) at 2" (on_fact = SOME 2);
  val _ = check "the product bag Ba counts 1: relb Ba at 4" (on_product = SOME 4);
  val root = FU.least_in_hand ctxt0 "relb (bprod Bc Bd)" "bag (bprod Bc Bd)";
  val _ = note ("the root that the table has: the least limit " ^ IT.limit_text root);
  val _ = check "a root whose entry is not new: its batch is made, and counts 1" (root = SOME 2);
  val _ = check "a root whose entry is not new: bag Bc"
    (IT.has (IT.assumed ["bag (bprod Bc Bd)"] ctxt0) "bag Bc");
  val traced = Config.put Concept_Reasoner.extraction_trace true ctxt0;
  val (stopped_ctxt, warnings) = IT.warned (IT.assumed_at_limit 1 traced) fact;
  val _ = List.app note warnings;
  val _ = check "at the limit 1: no bag Ba" (not (IT.has stopped_ctxt "bag Ba"));
  val _ = check "at the limit 1: the batch is stopped work" (not (null (FU.stopped stopped_ctxt)));
  val _ = check "at the limit 1: the trace says so"
    (exists (String.isSubstring "not taken further") warnings);
  val (again, later) = IT.warned (IT.assumed_at_limit 100 stopped_ctxt) fact;
  val _ = List.app note later;
  val _ = check "handed over again: taken apart again"
    (exists (String.isSubstring "takes a fact apart again") later);
  val _ = check "handed over again: bag Ba" (IT.has again "bag Ba");
  val _ = check "handed over again: no work is left" (null (FU.stopped again));
  val (met, at_meeting) =
    IT.warned (IT.assumed_at_limit 100 stopped_ctxt) "bag (bprod (bprod Ba Bb) Bc)";
  val _ = List.app note at_meeting;
  val _ = check "given by pb from another fact: the piece is continued"
    (exists (String.isSubstring "continued 1 piece") at_meeting);
  val _ = check "given by pb from another fact: pb acts in the piece, bag Ba"
    (IT.has met "bag Ba");
  val _ = check "given by pb from another fact: no work is left" (null (FU.stopped met));
  val _ = finish ();
\<close>

text \<open>A batch refused at a fact with premises is kept on the stand-in
  bag (bprod Ba Bb) ==> bag (bprod Ba Bb) (31.5): continued where a part of another fact meets
  it, it gives bag (bprod Ba Bb) ==> bag Ba.\<close>

lemma
  fixes Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_premises_limit.out";
    val stopped_ctxt = IT.assumed_at_limit 1 \<^context> "Q \<Longrightarrow> bag (bprod Ba Bb)";
    val _ = check "at the limit 1 the batch at a fact with premises is refused"
      (not (null (FU.stopped stopped_ctxt)) andalso null (FU.concluding stopped_ctxt "bag Ba"));
    val met =
      IT.assumed_at_limit 100 stopped_ctxt "(Q \<longrightarrow> bag (bprod Ba Bb)) \<and> bag Bc";
    val _ = note ("what concludes bag Ba after the continuation: " ^
      commas (map (IT.show met) (FU.concluding met "bag Ba")));
    val _ = check "met as a part of another fact: it is continued on the stand-in"
      (IT.has_rule met "bag Ba" "bag (bprod Ba Bb) \<Longrightarrow> bag Ba");
    val _ = check "met as a part of another fact: no work is left" (null (FU.stopped met));
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>The theory keeps the batch that the limit 1 refuses at the declaration of a1, on the
  stand-in and named under a1's entry.  The batch at a2, whose fact has the same stand-in, is
  the continuation of that piece.  Its product serves a1 and a2, so it is on the stand-in, and
  not under the premise Hf of a2.\<close>

axiomatization Be :: "int bag" and Bf :: "int bag" and He :: bool and Hf :: bool
  where a1: "He \<Longrightarrow> bag (bprod Be Bf)"
    and a2: "Hf \<Longrightarrow> bag (bprod Be Bf)"

declare [[concept_extraction_limit = 1]]
declare a1 [concept_intro]
declare [[concept_extraction_limit = 100]]
declare a2 [concept_intro]

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "forward_use_kept_piece.out";
  val ctxt = \<^context>;
  val _ = note ("what concludes bag Be: " ^
    commas (map (IT.show ctxt) (FU.concluding ctxt "bag Be")));
  val _ = check "the batch at a2 continues the piece of a1: its product is on the stand-in"
    (IT.has_rule ctxt "bag Be" "bag (bprod Be Bf) \<Longrightarrow> bag Be");
  val _ = finish ();
\<close>

text \<open>With bI, a row under bag, bag2 (bprod Ba Bb) is walked with the stand-in
  bag2 (bprod Ba Bb) ==> bag2 (bprod Ba Bb): pb2 acts there, on the stand-in; pb and bq, filed
  under bag, which the path covers on bprod Ba Bb, are not asked again.\<close>

declare bI [concept_intro]

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "forward_use_walked.out";
  val fact = "bag (bprod Ba Bb)";
  val on_stand_in = "bag2 (bprod Ba Bb) \<Longrightarrow> bag2 Ba";
  val full = IT.assumed_at_limit 100 \<^context> fact;
  val _ = check "at the walked bag2 (bprod Ba Bb), pb2 acts on the stand-in"
    (IT.has_rule full "bag2 Ba" on_stand_in);
  val _ = check "... and gives no bag2 Ba without premises" (not (IT.has full "bag2 Ba"));
  val _ = check "pb acts at the fact: bag Ba" (IT.has full "bag Ba");
  val _ = check "the path: pb is not asked again at the walked fact"
    (not (IT.has_rule full "bag Ba" "bag2 (bprod Ba Bb) \<Longrightarrow> bag Ba"));
  val traced = Config.put Concept_Reasoner.extraction_trace true \<^context>;
  val (stopped_ctxt, warnings) = IT.warned (IT.assumed_at_limit 2 traced) fact;
  val _ = List.app note warnings;
  val _ = check "at the limit 2 the batch at the fact runs" (IT.has stopped_ctxt "bag Ba");
  val _ = check "at the limit 2 the batch at the walked fact is refused"
    (not (IT.has_rule stopped_ctxt "bag2 Ba" on_stand_in));
  val _ = check "at the limit 2: the trace says so"
    (exists (String.isSubstring "not taken further") warnings);
  val again = IT.assumed_at_limit 100 stopped_ctxt fact;
  val _ = check "handed over again, taken apart again: the walked batch is made"
    (IT.has_rule again "bag2 Ba" on_stand_in);
  val _ = check "handed over again: no work is left" (null (FU.stopped again));
  val _ = finish ();
\<close>

text \<open>The item bag (bag_holder.hb Bh) is moved to bag (bprod Bc Bd), which the table has, so
  that pb and bq are left out there.  bI walks bag2 (bprod Bc Bd) from it, where pb2 is asked:
  the fact counts 1 and the item waits, so that the limit 2 refuses that batch.  pb is not asked
  there under bag, as bag2 (bprod Bc Bd) is walked below bag (bprod Bc Bd), whose entry has had
  pb (28, 31.4).\<close>

concept 'a bag_holder = hb: "'a bag"

axiomatization Bh :: "(int \<times> int) bag_holder" where bh: "bag_holder.hb Bh = bprod Bc Bd"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms bh}))\<close>

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "forward_use_walked_left_out.out";
  val traced = Config.put Concept_Reasoner.extraction_trace true \<^context>;
  val (_, warnings) = IT.warned (IT.assumed_at_limit 2 traced) "bag_holder Bh";
  val _ = List.app note warnings;
  val _ = check "bag2 (bprod Bc Bd) is walked: the limit 2 refuses the batch there"
    (exists (String.isSubstring "not taken further: bag2 (bprod Bc Bd)") warnings);
  val ctxt = IT.assumed ["bag_holder Bh"] \<^context>;
  val _ = check "pb is not asked there under bag, left out at bag (bprod Bc Bd)"
    (not (IT.has_rule ctxt "bag Bc" "bag2 (bprod Bc Bd) \<Longrightarrow> bag Bc"));
  val _ = finish ();
\<close>

declare bI [concept_intro del]
declare pb [concept_extraction del] and bq [concept_extraction del]
  and pb2 [concept_extraction del]


section \<open>A rule that comes back to itself goes round once (28)\<close>

text \<open>center_comm acts on group G and gives comm_group (center G), on which it would act again
  through the definition of comm_group; the loop is stopped there.  That fact, where the rule
  was withheld, is not recorded as taken apart, so that handing it over later in the proof gives
  the next round (CONCEPT_DESTRUCTION_ENDING_PLAN.md, the two fixes).  Nor is it where another
  fact, comm_group G, gives it again: its entry is not new then, so that center_comm is not asked
  at it.  concept_extraction warns of the rule (flex mode) and uses it forward.\<close>

axiomatization center :: "'a group \<Rightarrow> 'a group"
  where center_comm: "Items_Base.group G \<Longrightarrow> comm_group (center G)"

declare center_comm [concept_extraction]

lemma
  fixes G :: "'a group"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_round.out";
    val (ctxt, warnings) =
      IT.warned (IT.assumed ["Items_Base.group G"])
        (Config.put Concept_Reasoner.extraction_trace true \<^context>);
    val _ = List.app note warnings;
    val _ = check "center_comm acts on group G" (IT.has ctxt "comm_group (center G)");
    val _ = check "and not on what it gave"
      (not (IT.has ctxt "comm_group (center (center G))"));
    val _ = check "the loop is stopped after one round"
      (exists (fn w =>
        String.isSubstring "stopped a loop of rules after one round" w andalso
          String.isSubstring "center_comm" w) warnings);
    val next = IT.assumed ["comm_group (center G)"] ctxt;
    val _ = check "comm_group (center G) handed over: the next round"
      (IT.has next "comm_group (center (center G))");
    val _ = check "... and that round only"
      (not (IT.has next "comm_group (center (center (center G)))"));
    val twice = IT.assumed ["comm_group (center G)"] (IT.assumed ["comm_group G"] ctxt);
    val _ = check "given again by comm_group G, then handed over: the next round"
      (IT.has twice "comm_group (center (center G))");
    val _ = finish ();
  \<close>
  show True ..
qed

declare center_comm [concept_extraction del]


section \<open>Items that an activation passes over stay passed over (25, 31.4)\<close>

text \<open>A forward-use rule is asked at an item passed over on the form recorded for it, and the
  item is neither formed nor stored.  An item that the rule of its mark reaches is not stored
  where it is formed either: that the items of mq and cr are not formed is shown by the least
  limits, in which a formed item would count 1.
  mq: on ring (kk.r X) the gate passes the item comm_monoid (group.monoid (ring.add (kk.r X)))
  over with the record group.monoid (kk.M X), which only the form has; mq, filed under monoid,
  reaches it through the definition of comm_monoid.  The fact counts 1, the item
  comm_group (kk.M X), which is formed, 1 and the batch of mq 1, so that mq_ex acts at the limit 4.
  cr: comm_group (units (ring.monoid U)) of ufield's list is under the mark of its item rule.  The
  fact counts 1, the batches of cr at comm_group (ring.add U) and at that item 1 each, and cr_ex
  on relc (ring.add U), which comes first, 1, so that it acts on relc (units (ring.monoid U)) at
  the limit 5.
  gr: on the variable Y the fast step passes cg2 (holder.h Y) over, and gr, filed under group,
  reaches it through the definition of cg2; holder Y counts 1 and the batch 1, so that relg_ex
  acts on relg (holder.h Y) at the limit 3.  Below a fact with premises the theorem at the item is
  the rule of its mark on the recorded term, holder Y ==> cg2 (holder.h Y), and the product has
  that premise.  The table of the theory has cg2 (holder.h Yc): at that item gr is not asked, at
  any limit.\<close>

concept 'a ufield = "'a field" + assumes uc: "comm_group (units (ring.monoid \<S>))"
concept 'a cg2 = "'a group" + assumes c2: "carrier \<noteq> {}"
concept 'a holder = "'a monoid" + h: "'a cg2" where carrier = carrier
concept 'a kg = "'a group" + assumes g1: "carrier \<noteq> {}"

axiomatization Yc :: "int holder" and Yd :: "int holder" where yc: "cg2 (holder.h Yc)"

declare yc [concept_intro]

axiomatization relq :: "'a kk \<Rightarrow> bool" and relq2 :: "'a kk \<Rightarrow> bool"
  and relg :: "'a group \<Rightarrow> bool"
  and relc :: "'a group \<Rightarrow> bool" and relc2 :: "'a group \<Rightarrow> bool"
  where mq: "Items_Base.monoid (group.monoid (kk.M X)) \<Longrightarrow> relq X"
    and mq_ex: "relq X \<Longrightarrow> relq2 X"
    and gr: "Items_Base.group G \<Longrightarrow> relg G"
    and relg_ex: "relg G \<Longrightarrow> kg G"
    and cr: "comm_group G \<Longrightarrow> relc G"
    and cr_ex: "relc G \<Longrightarrow> relc2 G"

declare mq [concept_extraction] and mq_ex [concept_extraction]

lemma
  fixes X :: "'a kk"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_passed_gate.out";
    val ctxt0 = \<^context>;
    val on_kk = FU.handed ["ring (kk.r X)"] ctxt0;
    val _ = check "mq: relq X, on the record of the item" (FU.in_hand on_kk "relq X");
    val _ = check "mq: the item is not stored"
      (not (IT.has on_kk "Items_Base.comm_monoid (group.monoid (kk.M X))"));
    val least = FU.least_in_hand ctxt0 "relq2 X" "ring (kk.r X)";
    val _ = note ("mq: the least limit for relq2 X: " ^ IT.limit_text least);
    val _ = check "mq: the fact, comm_group (kk.M X) and the batch count 1 each, the item nothing"
      (least = SOME 4);
    val _ = finish ();
  \<close>
  show True ..
qed

declare mq [concept_extraction del] and mq_ex [concept_extraction del]
declare cr [concept_extraction] and cr_ex [concept_extraction]

lemma
  fixes U :: "'a ring"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_passed_item_rule.out";
    val ctxt0 = \<^context>;
    val on_ufield = FU.handed ["ufield U"] ctxt0;
    val _ = check "cr: under the mark of the item rule, relc (units (ring.monoid U))"
      (FU.in_hand on_ufield "relc (units (ring.monoid U))");
    val _ = check "cr: the item is not stored"
      (not (IT.has on_ufield "comm_group (units (ring.monoid U))"));
    val least = FU.least_in_hand ctxt0 "relc2 (units (ring.monoid U))" "ufield U";
    val _ = note ("cr: the least limit for relc2 (units (ring.monoid U)): " ^
      IT.limit_text least);
    val _ = check "cr: the fact, two batches and cr_ex count 1 each, the item nothing"
      (least = SOME 5);
    val _ = finish ();
  \<close>
  show True ..
qed

declare cr [concept_extraction del] and cr_ex [concept_extraction del]
declare gr [concept_extraction] and relg_ex [concept_extraction]

lemma
  fixes Y :: "'a holder" and Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_passed.out";
    val ctxt0 = \<^context>;
    val on_holder = FU.handed ["holder Y"] ctxt0;
    val _ = check "gr: through the definition of cg2, relg (holder.h Y)"
      (FU.in_hand on_holder "relg (holder.h Y)");
    val _ = check "gr: relg_ex on it, kg (holder.h Y)" (IT.has on_holder "kg (holder.h Y)");
    val _ = check "gr: the item is not stored" (not (IT.has on_holder "cg2 (holder.h Y)"));
    val least = IT.least_limit ctxt0 "kg (holder.h Y)" "holder Y";
    val _ = note ("gr: the least limit for kg (holder.h Y): " ^ IT.limit_text least);
    val _ = check "gr: holder Y counts 1, the batch 1, the item nothing" (least = SOME 3);
    val premised = IT.assumed ["Q \<Longrightarrow> holder Y"] ctxt0;
    val _ = note ("below Q ==> holder Y, what concludes kg (holder.h Y): " ^
      commas (map (IT.show premised) (FU.concluding premised "kg (holder.h Y)")));
    val _ = check "below a fact with premises: the product of the mark's rule on the record"
      (IT.has_rule premised "kg (holder.h Y)" "holder Y \<Longrightarrow> kg (holder.h Y)");
    val _ = check "below a fact with premises: none without premises"
      (not (IT.has premised "kg (holder.h Y)"));
    val skipped = FU.least_in_hand ctxt0 "relg (holder.h Yc)" "holder Yc";
    val asked = FU.least_in_hand ctxt0 "relg (holder.h Yd)" "holder Yd";
    val _ = note ("the skip: the least limits for relg (holder.h Yc) " ^ IT.limit_text skipped ^
      ", for relg (holder.h Yd) " ^ IT.limit_text asked);
    val _ = check "the skip: where the table has the item, gr is not asked there"
      (is_none skipped);
    val _ = check "the skip: where it has not, gr is asked" (is_some asked);
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>holder2 has two items on one part, cg2 (holder2.h S) and kg (holder2.h S), and gr is
  filed under group, which both give.  Where the table has one of them, gr is left out there.
  That item is on the path of the other, but with the name group as not asked, so that gr is
  asked at the other and acts there, whichever the table has and whichever comes first.  relg_ex
  is deleted first: with it the declaration of yg gives the table kg (holder2.h Yg) too.\<close>

declare relg_ex [concept_extraction del]

concept 'a holder2 = h: "'a cg2" + assumes hk: "kg h"

axiomatization Yg :: "int holder2" and Yk :: "int holder2"
  where yg: "cg2 (holder2.h Yg)" and yk: "kg (holder2.h Yk)"

declare yg [concept_intro] and yk [concept_intro]

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_names.out";
  fun acts s = FU.in_hand (FU.handed ["holder2 " ^ s] \<^context>) ("relg (holder2.h " ^ s ^ ")");
  val _ = check "the table has one of the two items alone"
    (not (IT.has \<^context> "kg (holder2.h Yg)") andalso
      not (IT.has \<^context> "cg2 (holder2.h Yk)"));
  val _ = check "the table has cg2 (holder2.h Yg): gr acts at kg (holder2.h Yg)" (acts "Yg");
  val _ = check "the table has kg (holder2.h Yk): gr acts at cg2 (holder2.h Yk)" (acts "Yk");
  val _ = finish ();
\<close>

text \<open>The same where the other item has a premise of its own: the table has
  cg2 (holder3.h Y3), where gr is left out, and gr acts at Ph ==> kg (holder3.h Y3).  relg_late
  makes of its product Ph ==> comm_group (holder3.h Y3).  The table has no comm_group fact on
  holder3.h Y3 otherwise: relg_late is declared after y3, and the theory keeps no relation.\<close>

axiomatization Ph :: bool

concept 'a holder3 = h: "'a cg2" + assumes hk3: "Ph \<Longrightarrow> kg h"

axiomatization Y3 :: "int holder3" where y3: "cg2 (holder3.h Y3)"

axiomatization where relg_late: "relg G \<Longrightarrow> comm_group G"

declare y3 [concept_intro]
declare relg_late [concept_extraction]

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_names_premise.out";
  val _ = check "the table has cg2 (holder3.h Y3), and not comm_group (holder3.h Y3)"
    (IT.has \<^context> "cg2 (holder3.h Y3)" andalso
      not (IT.has \<^context> "comm_group (holder3.h Y3)"));
  val _ = check "gr acts at Ph ==> kg (holder3.h Y3): Ph ==> comm_group (holder3.h Y3)"
    (IT.has_rule (IT.assumed ["holder3 Y3"] \<^context>) "comm_group (holder3.h Y3)"
      "Ph \<Longrightarrow> comm_group (holder3.h Y3)");
  val _ = finish ();
\<close>

declare relg_late [concept_extraction del]

declare gr [concept_extraction del]


section \<open>A root on an instance term; the premises of the theorem in the record of a use (28;
  part_d_plan.md 3.2)\<close>

text \<open>The table of the theory has ring (zz 0): handed over, alone or as a part of a
  conjunction, it is not activated, but uz acts on it as a fact that came in, and its instance
  term is still taken apart, which gives Pz 0.  The table has cring zc, which takes the place of
  ring zc (strengthen), and uz acts on ring zc all the same.  qu_ufield's row under qu walks
  ufield Rr with the stand-in ufield Rr ==> ufield Rr, where uz is used first, through the
  definition of ufield; ufield Rr itself, without premises, still gets qz Rr.  So with a row:
  uw_int is used first on the stand-in of ufield Ri, and walks uw Ri with premises; at ufield Ri
  itself it is used again, and uw Ri walked again, without premises, so that wq gives
  relw Ri.\<close>

axiomatization Pz :: "nat \<Rightarrow> bool"

concept_instance zz: "int ring"
  where carrier = "UNIV" mult = "(*)" one = "1"
    add.mult = "(+)" add.one = "0" add.inv = "uminus"
  if pz: "Pz n" for n :: nat
  sorry

concept_instance zc: "int cring"
  where carrier = "UNIV" mult = "(*)" one = "1"
    add.mult = "(+)" add.one = "0" add.inv = "uminus"
  sorry

concept 'a uw = "'a ring" + assumes uw_ne: "carrier \<noteq> {}"

axiomatization qz :: "'a ring \<Rightarrow> bool" and qu :: "'a ring \<Rightarrow> bool"
  where rz0: "ring (zz 0)"
    and uz: "ring R \<Longrightarrow> qz R"
    and qu_ufield: "qu R \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> ufield R"

axiomatization relw :: "'a ring \<Rightarrow> bool"
  where wq: "uw R \<Longrightarrow> relw R"

axiomatization
  where uw_int: "ufield (U :: int ring) \<Longrightarrow> uw U"

declare rz0 [concept_intro]
declare uz [concept_extraction] and qu_ufield [concept_extraction]
declare uw_int [concept_intro] and wq [concept_extraction]

lemma
  fixes Rr :: "'a ring" and Ri :: "int ring"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_root.out";
    val ctxt0 = \<^context>;
    val full = FU.handed ["ring (zz 0)"] ctxt0;
    val _ = check "a root that the table has: uz acts on it" (FU.in_hand full "qz (zz 0)");
    val _ = check "a root that the table has: its instance term is taken apart"
      (FU.in_hand full "Pz 0");
    val _ = check "a part of a conjunction that the table has: uz acts on it"
      (FU.in_hand (FU.handed ["ring (zz 0) \<and> ring Rr"] ctxt0) "qz (zz 0)");
    val stopped_ctxt = FU.handed_at 1 ctxt0 "ring (zz 0)";
    val _ = check "at the limit 1: no qz (zz 0)" (not (FU.in_hand stopped_ctxt "qz (zz 0)"));
    val _ = check "at the limit 1: no Pz 0" (not (FU.in_hand stopped_ctxt "Pz 0"));
    val _ = check "at the limit 1: stopped work" (not (null (FU.stopped stopped_ctxt)));
    val again = FU.handed_at 100 stopped_ctxt "ring (zz 0)";
    val _ = check "handed over again: qz (zz 0)" (FU.in_hand again "qz (zz 0)");
    val _ = check "handed over again: Pz 0" (FU.in_hand again "Pz 0");
    val _ = check "a root that the companion of its instance replaces: uz acts on it"
      (FU.in_hand (FU.handed ["ring zc"] ctxt0) "qz zc");
    val _ = check "a use under the stand-in does not keep uz from ufield Rr itself"
      (FU.in_hand (FU.handed ["qu Rr \<and> ufield Rr"] ctxt0) "qz Rr");
    val _ = check "nor does it keep the row of uw_int from ufield Ri, and wq from uw Ri"
      (FU.in_hand (FU.handed ["qu Ri \<and> ufield Ri"] ctxt0) "relw Ri");
    val _ = finish ();
  \<close>
  show True ..
qed

declare uz [concept_extraction del] and qu_ufield [concept_extraction del]
declare uw_int [concept_intro del] and wq [concept_extraction del]


section \<open>The activation list of a concept declared after a forward-use rule (DECISION.md 4.7,
  test 8)\<close>

text \<open>gp and gq are declared alike, gp before gf and gq after it.  Were gf to act while a list
  is made, the list of gq would have comm_group (gq.a S).\<close>

concept 'a gp = a: "'a group" + b: "'a group" + assumes ab: "comm_group (gprod a b)"

axiomatization
  where gf: "comm_group (gprod G H) \<Longrightarrow> comm_group G"

declare gf [concept_extraction]

concept 'a gq = a: "'a group" + b: "'a group" + assumes ab: "comm_group (gprod a b)"

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_list.out";
  val thy = \<^theory>;
  (*the list of C, each item as its shape with the names that C declares written as those of
    C', and its mark*)
  fun list_as C C' =
    let
      val (c, c') = (IT.full thy C, IT.full thy C');
      fun rename n = (case try (unprefix c) n of SOME rest => c' ^ rest | NONE => n);
    in
      Concept_Reasoner.activation_list thy c |> map (fn {rule, mark} =>
        (Term.map_aterms (fn Const (n, T) => Const (rename n, T) | t => t)
          (IT.shape (Thm.prop_of rule)),
         Option.map (map rename) mark))
    end;
  val _ = check "the list of gq, declared after gf, is that of gp, declared before it"
    (eq_list (fn ((t, m), (u, n)) => t aconv u andalso m = n)
      (list_as "gq" "gp", list_as "gp" "gp"));
  val _ = finish ();
\<close>

end
