(*Forward-use rules in a traversal (28 and 31.4 of CONCEPT_DESIGN_B_REASONING.md; part_d_plan.md
  3.2): where they act, on the form of a walked concept fact and through its definitional
  ancestors, the predicate concept included; their products, with the premises of the place's
  theorem; the count, the limit, the continuation, of a piece that the theory keeps too, and a
  fact taken apart again; the identical-fact skip, which holds only without premises, and the
  root; the path, the items before in the activation among it, whose refusal is not a use; the
  items that an activation passes over, which stay passed over; the items that the
  conclusion of a row gives beyond those of its fact (31.2); a rule that comes back to itself,
  and its next round; a law of towers, used forward; a rule whose first premise names a view
  (5.8 of DECISION.md of concept_B2_forward_use_rules_pending_2026-12-14); the base fact beside
  an item that an activation stores; and the activation list of a concept declared after such a
  rule (4.7 there, test 8).  Then what such a rule gives on the entries of a theory (32.4 to 32.8;
  4.7 and 6.6 there): item rules, rules of the user and completions, in each order of declarations;
  at the beginning of a theory; after a deletion; at the limit; and in a block, whose layers are not
  completed.  Last, a companion kept beside its fact.  Each check is an assertion; what is checked
  goes to the files forward_use_*.out next to this theory*)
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

text \<open>The limit 1 refuses the batch of kc at comm_group G, so that the entry has not had kc: there
  comm_group G is a node below, which hkc gives of the relation hk G handed over, for at the fact
  itself the batch begins whatever the limit.  cyc G walks comm_group G, where kc is left out as
  the table has it; there it meets the entry, and the stopped batch goes on (4A.5).  The other way
  round, cyc G at the limit 1 leaves the batch at the walked comm_group G, whose entry is not put;
  comm_group G handed over then meets that entry, new as it is, and continues the batch, at the
  limit 1 and at 100 alike (25).\<close>

axiomatization hk :: "'a group \<Rightarrow> bool"
  where hkc: "hk G \<Longrightarrow> comm_group G"

declare hkc [concept_extraction]

lemma
  fixes G :: "'a group"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_walked_meets.out";
    val traced = Config.put Concept_Reasoner.extraction_trace true \<^context>;
    val stopped_ctxt = FU.handed_at 1 traced "hk G";
    val _ = check "at the limit 1: the batch at comm_group G is stopped work"
      (IT.has stopped_ctxt "comm_group G" andalso not (null (FU.stopped stopped_ctxt)));
    val _ = check "at the limit 1: no relk G" (not (FU.in_hand stopped_ctxt "relk G"));
    val (met, at_meeting) = IT.warned (FU.handed_at 100 stopped_ctxt) "cyc G";
    val _ = List.app note at_meeting;
    val _ = check "comm_group G walked from cyc G meets its entry: the piece is continued"
      (exists (String.isSubstring "continued 1 piece") at_meeting);
    val _ = check "... and kc acts in it: relk G" (FU.in_hand met "relk G");
    val _ = check "... no work is left" (null (FU.stopped met));
    val walked_ctxt = FU.handed_at 1 traced "cyc G";
    val entry = IT.prop \<^context> "comm_group G";
    fun at_entry ctxt = filter (fn (key, _) => key aconv entry) (FU.stopped ctxt);
    fun print_pieces ctxt =
      "pieces: " ^ commas (map (IT.show \<^context> o #1) (FU.stopped ctxt));
    val _ = note ("cyc G at the limit 1, " ^ print_pieces walked_ctxt);
    val _ = check "cyc G at the limit 1: the batch at the walked comm_group G is stopped work"
      (not (null (at_entry walked_ctxt)) andalso not (FU.in_hand walked_ctxt "relk G"));
    val _ = [1, 100] |> List.app (fn n =>
      let
        val at = " at the limit " ^ string_of_int n;
        val (walked, said) = IT.warned (FU.handed_at n walked_ctxt) "comm_group G";
        val _ = List.app note said;
        val _ = note ("comm_group G handed over" ^ at ^ ", " ^ print_pieces walked);
      in
        check ("comm_group G handed over" ^ at ^ ": it meets its new entry, the piece is continued")
          (exists (String.isSubstring "continued 1 piece") said);
        check ("comm_group G handed over" ^ at ^ ": relk G, no work left at it, no limit line")
          (FU.in_hand walked "relk G" andalso null (at_entry walked) andalso
            not (exists (String.isPrefix "concept extraction stopped at its limit") said))
      end);
    val _ = finish ();
  \<close>
  show True ..
qed

declare ccg [concept_intro del] and kc [concept_extraction del] and hkc [concept_extraction del]


section \<open>A rule whose first premise names a view (DECISION.md 5.8)\<close>

text \<open>qa's first premise is on ring.add.  1: on the variable R the fast step passes the item
  comm_group (ring.add R) over, and qa acts on its record; ring R counts 1 and the batch 1, the
  item nothing, so that qs_qr acts on qr R at the limit 3.  2: on Zr the item's form is
  comm_group Za, which qa does not match: no batch, so the work that the limit stops is that
  without qa.  3: the projection equation of kk rewrites ring.add (kk.r X) to kk.M X.  5: with
  rq, whose premise is on the structure itself, kk X gives qr (kk.r X).  And a batch at the item,
  refused at the limit 1.  Handed over again at a higher limit, ring R is taken apart again from
  where it was (4A.5): the batch is made anew and the piece left before is dropped, not continued.
  The piece is continued where another fact meets it: cring R, whose activation passes over the
  same item, which reaches the entries that the piece is named under; the batch that cring R
  makes there comes first, so that the piece finds qa used.  So does the item itself, handed
  over, whose entry the table does not have (25): it continues the piece whatever the limit, and
  the continuation counts 1 and gives nothing, so that at the limit 3 qs_qr is refused at qr R,
  and at 4 it acts.\<close>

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
    (*the item handed over itself after ring R at 1: it meets its entry, new as it is (25)*)
    val _ = [1, 3, 4, 100] |> List.app (fn n =>
      let
        val at = " at the limit " ^ string_of_int n;
        val (item, said) = IT.warned (FU.handed_at n stopped_ctxt) "comm_group (ring.add R)";
        val _ = List.app note said;
        val line = exists (String.isPrefix "concept extraction stopped at its limit") said;
      in
        check ("the item handed over" ^ at ^ ": it continues the piece; qr R")
          (exists (String.isSubstring "continued 1 piece") said andalso FU.in_hand item "qr R");
        if n >= 4 then
          check ("the item handed over" ^ at ^ ": qs R, no work is left, no warning")
            (FU.in_hand item "qs R" andalso null (FU.stopped item) andalso not line)
        else
          check ("the item handed over" ^ at ^ ": no qs R, and the warning" ^
              (if n = 3 then ", for the continued piece counts 1" else ""))
            (not (FU.in_hand item "qs R") andalso line)
      end);
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>A rule gives the item: of pq R, pqa makes comm_group (ring.add R), whose entry the table does
  not have; after ring R at the limit 1 that fact, handed over at 100, meets its entry and the
  piece is continued (25)\<close>

axiomatization pq :: "'a ring \<Rightarrow> bool"
  where pqa: "pq R \<Longrightarrow> comm_group (ring.add R)"

declare pqa [concept_extraction]

lemma
  fixes R :: "'a ring"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_part_given.out";
    val traced = Config.put Concept_Reasoner.extraction_trace true \<^context>;
    val stopped_ctxt = FU.handed_at 1 traced "ring R";
    val (given, said) = IT.warned (FU.handed_at 100 stopped_ctxt) "pq R";
    val _ = List.app note said;
    val _ = check "the item given by pqa meets its new entry: the piece is continued"
      (exists (String.isSubstring "continued 1 piece") said);
    val _ = check "... qr R and qs R, no work is left, no warning"
      (FU.in_hand given "qr R" andalso FU.in_hand given "qs R" andalso
        null (FU.stopped given) andalso
        not (exists (String.isPrefix "concept extraction stopped at its limit") said));
    val _ = finish ();
  \<close>
  show True ..
qed

declare pqa [concept_extraction del]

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


section \<open>The base fact beside an item that an activation stores (3.6, 31.4)\<close>

text \<open>kt's item monoid (tw \<S>) is moved by the selector Simpset at zm onto
  monoid (group.monoid (cg 3)); cg is a plain constant, so the item is stored with the base fact
  concept (cg 3) beside it (strengthen).  That base fact, new in the table, is activated as the
  base fact of a fact handed over is: fc, filed under the predicate concept, acts on it, and rc_c
  makes the product an entry.  1: kt zm gives comm_monoid (wc 3); under the row Lk,
  comm_monoid zm stores kt zm ==> comm_monoid (wc 3).  2: the batch counts 1 and may be stopped:
  at the limit 0 the piece is at concept (cg 3), and the item handed over continues it.  3: a base
  fact that the table has is not new: no batch.  5: the item handed over is complete from the
  limit 3, kt zm from 4; at 3, kt zm and then the item give the product without the limit's
  line.\<close>

consts tw :: "'a monoid \<Rightarrow> 'a monoid" tz :: "'a monoid \<Rightarrow> 'a monoid"
  cg :: "nat \<Rightarrow> int group" wc :: "nat \<Rightarrow> int monoid" Qc :: "'a monoid \<Rightarrow> bool"

concept 'a kt = "'a comm_monoid" + assumes kt_c: "monoid (tw \<S>)"
concept 'a pt = pp :: "'a set"
consts pf :: "'a monoid \<Rightarrow> 'a pt" ph :: "'a monoid \<Rightarrow> 'a pt"
concept 'a km = "'a monoid" + assumes km_c: "pt (pf \<S>)"
concept 'a kz = "'a comm_monoid" + assumes kz_c: "km (tw \<S>)"

axiomatization zm :: "int monoid" and rc :: "nat \<Rightarrow> bool"
  where twz: "tw M = tz M" and tzc: "tz zm = group.monoid (cg 3)" and pfh: "pf M = ph M"
    and fc: "concept (cg n) \<Longrightarrow> rc n"
    and rc_c: "rc n \<Longrightarrow> comm_monoid (wc n)"
    and Lk: "comm_monoid M \<Longrightarrow> Qc M \<Longrightarrow> kt M"
    and Lm: "concept (M :: 'a monoid) \<Longrightarrow> Qc M \<Longrightarrow> km M"
    and s_kt: "kt zm"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms twz tzc pfh}))\<close>

ML \<open>
  (*whether km's item on the term s is stored again under km s*)
  fun km_copied ctxt s =
    let val item = "pt (ph (" ^ s ^ "))"
    in IT.has_rule ctxt item ("km (" ^ s ^ ") \<Longrightarrow> " ^ item) end;
\<close>

declare rc_c [concept_extraction] and fc [concept_extraction]

lemma
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_stored_base.out";
    val ctxt0 = \<^context>;
    val traced = Config.put FU.R.extraction_trace true ctxt0;
    val item = "monoid (group.monoid (cg 3))" and product = "comm_monoid (wc 3)";
    fun line said = exists (String.isPrefix "concept extraction stopped at its limit") said;
    val _ = check "1: kt zm gives comm_monoid (wc 3), at the base fact of its stored item"
      (IT.proves (FU.handed ["kt zm"] ctxt0) product);
    val base = IT.prop ctxt0 "concept (cg 3)";
    fun at_base ctxt = filter (fn (key, _) => key aconv base) (FU.stopped ctxt);
    val low = FU.handed_at 0 traced "kt zm";
    val _ = check "2: at the limit 0 kt zm leaves the batch at concept (cg 3) as stopped work"
      (not (null (at_base low)) andalso not (IT.proves low product));
    val (continued, said) = IT.warned (FU.handed_at 100 low) item;
    val _ = List.app note said;
    val _ = check "2: the item handed over at 100 continues it: comm_monoid (wc 3), no work left"
      (exists (String.isSubstring "continued 1 piece") said andalso
        IT.proves continued product andalso null (FU.stopped continued));
    val known = FU.handed_at 100 traced "concept (cg 3)";
    val (after, said) = IT.warned (FU.handed_at 0 known) "kt zm";
    val _ = check "3: concept (cg 3) first, then kt zm at the limit 0: no piece, no line (guard)"
      (null (FU.stopped after) andalso not (line said));
    fun complete ctxt =
      let val {capped, stopped} = FU.R.destruction_state ctxt
      in IT.proves ctxt product andalso null capped andalso null stopped end;
    fun least s = find_first (fn n => complete (FU.handed_at n ctxt0 s)) (0 upto 20);
    val (by_item, by_kt) = (least item, least "kt zm");
    val _ = note ("5: complete from the limit: the item " ^ IT.limit_text by_item ^ ", kt zm " ^
      IT.limit_text by_kt);
    val _ = check "5: the item handed over is complete from the limit 3 (guard)" (by_item = SOME 3);
    val _ = check "5: kt zm is complete from the limit 4" (by_kt = SOME 4);
    val (then_item, said) = IT.warned (FU.handed_at 3 (FU.handed_at 3 traced "kt zm")) item;
    val _ = List.app note said;
    val _ = check "5: at the limit 3, kt zm and then the item: comm_monoid (wc 3), no line"
      (IT.proves then_item product andalso not (line said));
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>Under the row Lk the batch of fc stands at kt zm \<Longrightarrow> concept (cg 3), a place with premises, and
  is measured by that theorem (13.2).  1, large: at zl, kt's item is moved onto
  monoid (group.monoid (cg 1125899906842624)), whose base fact has 55 symbols; at the limit 100,
  comm_monoid zl stores kt zl \<Longrightarrow> comm_monoid (wc 1125899906842624), with nothing stopped or
  capped and no line.\<close>

axiomatization zl :: "int monoid" where tzl: "tz zl = group.monoid (cg 1125899906842624)"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms tzl}))\<close>

declare Lk [concept_intro]

lemma
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_stored_base_premised.out";
    val _ = check "1: under the row Lk, comm_monoid zm stores kt zm \<Longrightarrow> comm_monoid (wc 3)"
      (IT.has_rule (FU.handed ["comm_monoid zm"] \<^context>) "comm_monoid (wc 3)"
        "kt zm \<Longrightarrow> comm_monoid (wc 3)");
    val product = "comm_monoid (wc 1125899906842624)";
    val (large, said) = IT.warned (FU.handed_at 100 \<^context>) "comm_monoid zl";
    val {capped, stopped} = FU.R.destruction_state large;
    val _ =
      check ("1, large: at the limit 100, comm_monoid zl stores kt zl \<Longrightarrow> " ^ product ^
          "; nothing stopped or capped, no line")
        (IT.has_rule large product ("kt zl \<Longrightarrow> " ^ product) andalso null capped andalso
          null stopped andalso
          not (exists (String.isPrefix "concept extraction stopped at its limit") said));
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>6: below Big \<dots> \<Longrightarrow> concept (cg 3), whose premise has 91 symbols, rcS gives
  comm_monoid (wc (Suc \<dots> 3)), 20 symbols larger than concept (cg 3).  The batch there, of the
  forward-use rule fw and the row Lk, counts; its theorem is 20 symbols larger than the fact, so
  that at the limit 10 it is refused, though its stand-in is smaller than the fact: a piece is
  left at it, nothing that it gives is stored, and the line is said.  fw's product has premises,
  which no table holds; the item of the row under kt (wc (Suc \<dots> 3)) shows what the batch
  gives.\<close>

consts Big :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" rw :: "nat \<Rightarrow> bool"

axiomatization
  where rcS: "rc n \<Longrightarrow>
      comm_monoid (wc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc
        (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc n)))))))))))))))))))))"
    and fw: "comm_monoid (wc n) \<Longrightarrow> rw n"

declare rcS [concept_extraction] and fw [concept_extraction]

lemma
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_stored_base_large_premise.out";
    val ctxt0 = \<^context>;
    val wc = "wc (" ^ funpow 20 (fn s => "Suc (" ^ s ^ ")") "3" ^ ")";
    val (ctxt, said) =
      IT.warned (FU.handed_at 10 ctxt0) "Big 1000000 2000000 3000000 4000000 \<Longrightarrow> concept (cg 3)";
    val stand_in = IT.prop ctxt0 ("comm_monoid (" ^ wc ^ ") \<Longrightarrow> comm_monoid (" ^ wc ^ ")");
    val item = "monoid (tz (" ^ wc ^ "))";
    val at = "6: Big \<dots> \<Longrightarrow> concept (cg 3) at the limit 10: ";
    val _ = check (at ^ "fw's batch is refused: a piece at it")
      (exists (fn (key, _) => key aconv stand_in) (FU.stopped ctxt));
    val _ = check (at ^ "nothing that it gives: no item under kt (wc (Suc \<dots> 3))")
      (not (IT.has_rule ctxt item ("kt (" ^ wc ^ ") \<Longrightarrow> " ^ item)));
    val _ = check (at ^ "the line")
      (exists (String.isPrefix "concept extraction stopped at its limit") said);
    val _ = finish ();
  \<close>
  show True ..
qed

declare rcS [concept_extraction del] and fw [concept_extraction del]

declare Lk [concept_intro del]

text \<open>An entry that strengthening puts beside a fact that goes in too, the base fact here, is
  activated on a path that holds that fact (31.4).  So the row Lm, filed under the predicate
  concept, which km (group.monoid (cg 3)) has refused as it gives Lm's conclusion, is not read at
  its base fact: the item pt (ph (group.monoid (cg 3))) is not stored again under the fact, stated
  or stored by kz zm; fc still acts at the base fact.  A stopped batch at the base fact that is
  continued runs on the path of the node that meets it (31.5), which need not hold the fact:
  there Lm stores the item again, a known exception.\<close>

declare Lm [concept_intro]

lemma
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_base_path.out";
    val ctxt0 = \<^context>;
    val product = "comm_monoid (wc 3)" and item = "pt (ph (group.monoid (cg 3)))";
    val _ =
      [("stated", "km (group.monoid (cg 3))", (" (guard)", "")),
       ("stored", "kz zm", ("", " (guard)"))]
      |> List.app (fn (route, s, (guard1, guard2)) =>
        let val ctxt = FU.handed [s] ctxt0 in
          check (route ^ ", " ^ s ^ ": comm_monoid (wc 3), an entry and proved" ^ guard1)
            (IT.has ctxt product andalso IT.proves ctxt product);
          check (route ^ ", " ^ s ^ ": the item, not stored again under the fact" ^ guard2)
            (IT.has ctxt item andalso not (km_copied ctxt "group.monoid (cg 3)"))
        end);
    (*known exception (1.1 of CONCEPT_STORED_BASE_FACT_PLAN.md, residue (i)): the batch at the
      base fact, stopped and continued, runs on the meeting node's path, where Lm is read again*)
    val low = FU.handed_at 0 ctxt0 "kz zm";
    val _ =
      [("the item", "km (group.monoid (cg 3))"), ("the base fact", "concept (cg 3)")]
      |> List.app (fn (what, s) =>
        let val ctxt = FU.handed_at 100 low s in
          check ("known exception: kz zm at the limit 0, then " ^ what ^
              " at 100: comm_monoid (wc 3), the item stored again under the fact")
            (IT.proves ctxt product andalso km_copied ctxt "group.monoid (cg 3)" andalso
              null (FU.stopped ctxt))
        end);
    val _ = finish ();
  \<close>
  show True ..
qed

declare fc [concept_extraction del] and Lm [concept_intro del]


section \<open>The count, the limit and the root (28, 31.5)\<close>

text \<open>bag's list is empty, so that nothing waits in the estimate.  The relation
  rbag (bprod Ba Bb), handed over, gives bag (bprod Ba Bb) by rbag_bag, its own step, which counts
  nothing: bag (bprod Ba Bb) is a node below, and counts 1 as a fact.  pb and bq act on it in one
  batch, which counts 1; their product bag Ba counts 1 as a fact, and bq acts on it in the next
  round, at the limit 4.  The table of the theory has bag (bprod Bc Bd), and from pb, declared
  after it, bag Bc (32.5).  bag (bprod Bc Bd), handed over, is not activated, but the forward-use
  rules act on it as the root of the traversal, whatever the limit: their batch is a step at the
  fact itself.  A batch refused at the node below is made anew where the relation fact is handed
  over again at a higher limit: the fact is taken apart again (4A.5).  Where pb gives that node
  from bag (bprod (bprod Ba Bb) Bc), it is not activated and only meets its entry, and the piece
  is continued: bag Ba comes from the piece alone.\<close>

concept 'a bag = elems :: "'a set"
concept 'a bag2 = "'a bag" + assumes b2: "elems \<noteq> {}"

axiomatization bprod :: "'a bag \<Rightarrow> 'b bag \<Rightarrow> ('a \<times> 'b) bag"
  and relb :: "'a bag \<Rightarrow> bool" and fin2 :: "'a bag \<Rightarrow> bool" and rbag :: "'a bag \<Rightarrow> bool"
  where pb: "bag (bprod B C) \<Longrightarrow> bag B"
    and bq: "bag B \<Longrightarrow> relb B"
    and pb2: "bag2 (bprod B C) \<Longrightarrow> bag2 B"
    and bI: "bag B \<Longrightarrow> fin2 B \<Longrightarrow> bag2 B"
    and rbag_bag: "rbag B \<Longrightarrow> bag B"

axiomatization Ba :: "int bag" and Bb :: "int bag" and Bc :: "int bag" and Bd :: "int bag"
  where bcd: "bag (bprod Bc Bd)"

declare bcd [concept_intro]
declare pb [concept_extraction] and bq [concept_extraction] and pb2 [concept_extraction]
  and rbag_bag [concept_extraction]

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "forward_use_count.out";
  val ctxt0 = \<^context>;
  val fact = "rbag (bprod Ba Bb)";
  val on_fact = FU.least_in_hand ctxt0 "relb (bprod Ba Bb)" fact;
  val on_product = FU.least_in_hand ctxt0 "relb Ba" fact;
  val _ = note ("the least limits: relb (bprod Ba Bb) " ^ IT.limit_text on_fact ^ ", relb Ba " ^
    IT.limit_text on_product);
  val _ = check "the node below counts 1 and its batch 1: relb (bprod Ba Bb) at 2"
    (on_fact = SOME 2);
  val _ = check "the product bag Ba counts 1: relb Ba at 4" (on_product = SOME 4);
  val root = FU.least_in_hand ctxt0 "relb (bprod Bc Bd)" "bag (bprod Bc Bd)";
  val _ = note ("the root that the table has: the least limit " ^ IT.limit_text root);
  val _ = check "a root whose entry is not new: its batch, a step at the fact itself, is made at 0"
    (root = SOME 0);
  val _ = check "pb has walked the entry that the theory had before it: bag Bc"
    (IT.has ctxt0 "bag Bc");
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

text \<open>A batch refused at a node below with premises, Q \<Longrightarrow> bag (bprod Ba Bb), which rbag_bag gives
  of Q \<Longrightarrow> rbag (bprod Ba Bb), is kept on the stand-in bag (bprod Ba Bb) ==> bag (bprod Ba Bb) (31.5):
  continued where a part of another fact meets it, it gives bag (bprod Ba Bb) ==> bag Ba.\<close>

lemma
  fixes Q :: bool
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_premises_limit.out";
    val stopped_ctxt = IT.assumed_at_limit 1 \<^context> "Q \<Longrightarrow> rbag (bprod Ba Bb)";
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

text \<open>The theory keeps the batch that the limit 1 refuses where a1, a relation, is declared
  extract_concepts, at the node below He \<Longrightarrow> bag (bprod Be Bf), on the stand-in and named under
  that entry.  The batch at a2, whose fact has the same stand-in, is the continuation of that
  piece.  Its product serves both, so it is on the stand-in, and not under the premise Hf of
  a2.\<close>

axiomatization Be :: "int bag" and Bf :: "int bag" and He :: bool and Hf :: bool
  where a1: "He \<Longrightarrow> rbag (bprod Be Bf)"
    and a2: "Hf \<Longrightarrow> bag (bprod Be Bf)"

declare [[concept_extraction_limit = 1]]
declare a1 [extract_concepts]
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

text \<open>A forward-use rule declared late reaches the piece that the limit 1 left at the node below
  a3, declared extract_concepts, Hg \<Longrightarrow> bag (bprod Bg Bi): its late pass continues the piece, so
  that pb, whose batch was refused, gives its product with that of the new rule pc, both on the
  stand-in (31.5, 32.5).\<close>

axiomatization Bg :: "int bag" and Bi :: "int bag" and Hg :: bool
  where a3: "Hg \<Longrightarrow> rbag (bprod Bg Bi)"
    and pc: "bag (bprod B C) \<Longrightarrow> bag C"

declare [[concept_extraction_limit = 1]]
declare a3 [extract_concepts]
declare [[concept_extraction_limit = 100]]

ML \<open>
  val {check = check_kept, finish = finish_kept, ...} =
    IT.checker \<^theory> "forward_use_late_kept_piece.out";
  (*a batch at a fact on Bg*)
  fun on_Bg (kind, key) =
    kind = 3 andalso Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>Bg\<close>) key;
  val {pieces, begun} = Concept_Reasoner.stored_work \<^theory>;
  val _ = check_kept "before pc: the batch at a3 is kept, not begun, and there is no product"
    (exists (fn {kind, key, ...} => on_Bg (kind, key)) pieces andalso
      not (exists on_Bg begun) andalso null (FU.concluding \<^context> "bag Bg"));
\<close>

declare pc [concept_extraction]

ML_val \<open>
  val _ = check_kept "pc, declared late: the piece is begun"
    (exists on_Bg (#begun (Concept_Reasoner.stored_work \<^theory>)));
  val _ = check_kept "the product of pb, whose batch was refused"
    (IT.has_rule \<^context> "bag Bg" "bag (bprod Bg Bi) \<Longrightarrow> bag Bg");
  val _ = check_kept "the product of pc"
    (IT.has_rule \<^context> "bag Bi" "bag (bprod Bg Bi) \<Longrightarrow> bag Bi");
  val _ = finish_kept ();
\<close>

declare pc [concept_extraction del]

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
  and pb2 [concept_extraction del] and rbag_bag [concept_extraction del]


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


section \<open>A law of towers is used forward (28)\<close>

text \<open>sub G H is a structure made of a group and a set, as the library's subgroup is.  tower
  takes group (sub (sub G H) K) apart to group (sub G K): concept_intro cannot use it, for it
  leaves ?H without value, and it makes no fact larger, so that concept_extraction accepts it
  in strict mode.  A tower of 1, 2 and 3 steps gives its goal, also under \<And>i, as a premise of
  the goal, and by simp; a goal that the tower does not give fails.  Declared concept_intro, the
  rule gives none of these goals.  Catches: the law refused in strict mode; a step of a tower cut
  as a loop; a goal proved that the tower does not give.\<close>

axiomatization sub :: "'a group \<Rightarrow> 'a set \<Rightarrow> 'a group"
  where tower: "Items_Base.group (sub (sub G H) K) \<Longrightarrow> Items_Base.group (sub G K)"

declare [[concept_strict_mode]]
declare tower [concept_extraction]
declare [[concept_strict_mode = false]]

ML \<open>
structure FT =
struct

(*the goals, each with the facts that give it: steps of a tower, under \<And>i, as a premise*)
val goals =
  [("1 step", ["Items_Base.group (sub (sub G H) K)"], "Items_Base.group (sub G K)"),
   ("2 steps", ["Items_Base.group (sub (sub (sub G H) K) L)"], "Items_Base.group (sub G L)"),
   ("3 steps", ["Items_Base.group (sub (sub (sub (sub G H) K) L) M)"],
    "Items_Base.group (sub G M)"),
   ("under \<And>i", ["\<And>i. i < n \<Longrightarrow> Items_Base.group (sub (sub G H) (N i))"],
    "i < n \<Longrightarrow> Items_Base.group (sub G (N i))"),
   ("as a premise of the goal", [],
    "Items_Base.group (sub (sub G H) K) \<Longrightarrow> Items_Base.group (sub G K)")];

(*by simp, closed by the solver concept_fact*)
fun simp_proves ctxt s =
  (case Seq.pull (asm_full_simp_tac ctxt 1 (Goal.init (Thm.cterm_of ctxt (IT.prop ctxt s)))) of
    SOME (st, _) => Thm.no_prems st
  | NONE => false);

(*each goal, given its facts, and by simp: whether it is proved*)
fun proved ctxt =
  map (fn (name, facts, goal) => (name, IT.proves (IT.assumed facts ctxt) goal)) goals @
  [("by simp",
    simp_proves (IT.assumed ["Items_Base.group (sub (sub G H) K)"] ctxt)
      "Items_Base.group (sub G K)")];

end
\<close>

lemma
  fixes G :: "'a group" and H K L M :: "'a set" and N :: "nat \<Rightarrow> 'a set" and i n :: nat
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_tower.out";
    val ctxt0 = \<^context>;
    val _ = check "tower: recorded as a forward-use rule"
      (member (op aconv) (FU.R.forward_use_rules \<^theory>) (FU.R.rule_prop @{thm tower}));
    val _ = FT.proved ctxt0 |> List.app (fn (name, ok) => check ("proved: " ^ name) ok);
    val _ = check "not proved: group (sub G K) from group (sub G H)"
      (not (IT.proves (IT.assumed ["Items_Base.group (sub G H)"] ctxt0)
        "Items_Base.group (sub G K)"));
    val _ = check "not proved: group (sub G L) from group (sub (sub G H) K)"
      (not (IT.proves (IT.assumed ["Items_Base.group (sub (sub G H) K)"] ctxt0)
        "Items_Base.group (sub G L)"));
    val _ = finish ();
  \<close>
  show True ..
qed

declare tower [concept_extraction del] and tower [concept_intro]

lemma
  fixes G :: "'a group" and H K L M :: "'a set" and N :: "nat \<Rightarrow> 'a set" and i n :: nat
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_tower_intro.out";
    val _ =
      FT.proved \<^context> |> List.app (fn (name, ok) => check ("not proved: " ^ name) (not ok));
    val _ = finish ();
  \<close>
  show True ..
qed

declare tower [concept_intro del]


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

text \<open>holder2 has two items on one view, cg2 (holder2.h S) and kg (holder2.h S), and gr is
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
  term is still taken apart, which gives Pz 0; both are steps at the fact itself, which begin
  whatever the limit, so that at the limits 0 and 1 nothing is stopped and handed over again at
  100 it is passed over.  The table has cring zc, which takes the place of
  ring zc (strengthen), and uz acts on ring zc all the same.  qu_ufield's row under qu walks
  ufield Rr with the stand-in ufield Rr ==> ufield Rr, where uz is used first, through the
  definition of ufield; ufield Rr itself, without premises, still gets qz Rr.  So with a row:
  uw_int is used first on the stand-in of ufield Ri, and walks uw Ri with premises; at ufield Ri
  itself it is used again, and uw Ri walked again, without premises, so that wq gives
  relw Ri.\<close>

axiomatization Pz :: "nat \<Rightarrow> bool"

concept_instance zz: "int ring"
  where carrier = "UNIV" (transparent) mult = "(*)" (transparent) one = "1" (transparent)
    add.mult = "(+)" (transparent) add.one = "0" (transparent) add.inv = "uminus" (transparent)
  if pz: "Pz n" for n :: nat
  sorry

concept_instance zc: "int cring"
  where carrier = "UNIV" (transparent) mult = "(*)" (transparent) one = "1" (transparent)
    add.mult = "(+)" (transparent) add.one = "0" (transparent) add.inv = "uminus" (transparent)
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
    val traced = Config.put Concept_Reasoner.extraction_trace true ctxt0;
    val _ = [0, 1] |> List.app (fn n =>
      let
        val at = "at the limit " ^ string_of_int n;
        val low = FU.handed_at n traced "ring (zz 0)";
        val (again, said) = IT.warned (FU.handed_at 100 low) "ring (zz 0)";
      in
        check (at ^ ": qz (zz 0), Pz 0, no stopped work")
          (FU.in_hand low "qz (zz 0)" andalso FU.in_hand low "Pz 0" andalso null (FU.stopped low));
        check (at ^ ", then handed over again at 100: nothing more is done")
          (not (exists (String.isPrefix "concept extraction") said) andalso
            FU.in_hand again "qz (zz 0)" andalso FU.in_hand again "Pz 0")
      end);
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

declare gf [concept_extraction del]


section \<open>The entries of a theory and the forward-use rules: completion (26, 32.5; DECISION.md 4.7)\<close>

text \<open>The tests make their theories in ML, each from the theory here, so that the orders of
  declarations can be compared.  gm is declared as gp and gq are: its list has the item
  comm_group (gprod (gm.a S) (gm.b S)), whose item rule is stored without being taken apart.  On
  that rule gf gives comm_group (gm.a ?S); gcy, through the definition of comm_group,
  cyc (gm.a ?S); gre a relation, of which the extraction rule rkg makes
  kg (gprod (gm.a ?S) (gm.b ?S)).  The item rule meets the rules when it is registered, where they
  come first, and when they are declared, where it comes first.  Then gm S, only given, gives
  comm_group (gm.a S) backwards (Concept_Fact.covering).\<close>

axiomatization Pw :: bool and Mw :: "int monoid" and Hw :: "int group"
  and Gk :: "int group" and Hk :: "int group" and Uf :: "int ring"
  and Ze :: "int ring" and Zem :: "int monoid"
  and Pa :: "nat \<Rightarrow> bool" and dw :: "nat \<Rightarrow> (int \<times> int) group" and ug :: "nat \<Rightarrow> int group"
  and mw :: "nat \<Rightarrow> int monoid" and Zs :: "int group"

concept 'a kmon = "'a monoid" + assumes km: "carrier \<noteq> {}"

axiomatization
  where gcy: "Items_Base.group (gprod G H) \<Longrightarrow> cyc G"
    and gre: "comm_group (gprod G H) \<Longrightarrow> relc (gprod G H)"
    and rkg: "relc G \<Longrightarrow> kg G"
    and ukm: "comm_group (Items_Base.units M) \<Longrightarrow> kmon M"
    and walked: "Pw \<Longrightarrow> comm_group (gprod (Items_Base.units Mw) Hw)"
    and chained: "cyc (gprod Gk Hk)"
    and passed: "ufield Uf"
    and refused: "sqg Zs"
    and dw_rule: "Pa n \<Longrightarrow> comm_group (dw n)"
    and dw_eq: "dw (Suc n) = gprod (Items_Base.units (mw n)) (ug n)"
    and qk: "qr R \<Longrightarrow> kmon (ring.monoid R)"
    and ze_eq: "ring.monoid Ze = Zem"

ML \<open>
structure FC =
struct

structure R = Concept_Reasoner;

(*the theory that the attribute text gives on the theorem of this name*)
fun declared text name thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val toks =
      Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
    val src =
      Attrib.check_src ctxt (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
    val th = Global_Theory.get_thm thy name;
  in #2 (Thm.theory_attributes [Attrib.attribute_global thy src] th thy) end;
val extraction = declared "concept_extraction";
val intro = declared "concept_intro";

(*the theory that the commands of a text give; one that fails is an error*)
fun run text thy =
  let
    fun go [] st = Toplevel.theory_of st
      | go (tr :: trs) st =
          (case Toplevel.command_errors tr st of
            ([], SOME st') => go trs st'
          | (errs, _) => error (cat_lines (text :: map (#2 o #1) errs)));
  in
    go (Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text)
      (Toplevel.make_state (SOME (Context.Theory thy)))
  end;

(*a concept of this name, declared as gp is*)
fun like_gp C =
  run ("concept 'a " ^ C ^ " = a: \"'a group\" + b: \"'a group\" + " ^
    "assumes ab: \"comm_group (gprod a b)\"");
(*the same with the item one product deeper, comm_group (gprod (gprod a b) b): gf acts at its item
  rule and again at its product*)
fun like_gn C =
  run ("concept 'a " ^ C ^ " = a: \"'a group\" + b: \"'a group\" + " ^
    "assumes ab: \"comm_group (gprod (gprod a b) b)\"");

(*the equation of this name fed as this declaration feeds it*)
fun feed declaration name thy =
  Context.theory_map
    (R.add_instance_equations
      {declaration = declaration, conditioned = false, rewrites = [Global_Theory.get_thm thy name],
       pos = Position.none}) thy;

(*the entry of the theory with this proposition, its types not counted*)
fun entry thy s =
  let val p = IT.shape (IT.prop (Proof_Context.init_global thy) s)
  in find_first (fn q => IT.shape q aconv p) (R.theory_propositions thy) end;
fun has thy s = is_some (entry thy s);

(*whether the theory has the entry from taking apart alone (32.2)*)
fun given_alone thy s =
  (case Option.mapPartial (R.entry_sources thy) (entry thy s) of
    SOME {rules = [], given = true, completions_of = []} => true
  | _ => false);

(*the entries of two theories, each with its sources: alike*)
fun same_table thys =
  let
    fun table thy = map (fn p => (p, the (R.entry_sources thy p))) (R.theory_propositions thy);
    fun eq_sources ({rules, given, completions_of},
        {rules = rules', given = given', completions_of = completions_of'}) =
      eq_set (op aconv) (rules, rules') andalso given = given' andalso
      eq_set (op aconv) (completions_of, completions_of');
  in eq_set (eq_pair (op aconv) eq_sources) (apply2 table thys) end;

(*whether the rules of the theory prove the statement s with its premises only given, so that
  nothing acts on them forwards*)
fun backwards thy s =
  (case Concept_Fact.covering (Proof_Context.init_global thy) (IT.fake thy s) of
    Concept_Fact.By_Rules _ => true
  | _ => false);

(*whether the theory records the forward-use rule of this name*)
fun records thy name =
  member (op aconv) (R.forward_use_rules thy) (R.rule_prop (Global_Theory.get_thm thy name));

(*how many batches that the limit has stopped the theory keeps at facts on parts of the concept
  C*)
fun batches thy C =
  #pieces (R.stored_work thy) |> filter (fn {kind, key, ...} =>
    kind = 3 andalso
      Term.exists_Const (fn (c, _) => member (op =) (Long_Name.explode c) C) key)
  |> length;

val limit = Config.put_global R.extraction_limit;

end
\<close>

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "forward_use_late_item_rule.out";
  val base = \<^theory>;
  val rules = fold FC.extraction ["rkg", "gf", "gcy", "gre"];
  val rules_first = base |> rules |> FC.like_gp "gm";
  val concept_first = base |> FC.like_gp "gm" |> rules;
  val products =
    ["gm ?S \<Longrightarrow> comm_group (gm.a ?S)", "gm ?S \<Longrightarrow> cyc (gm.a ?S)",
     "gm ?S \<Longrightarrow> kg (gprod (gm.a ?S) (gm.b ?S))"];
  fun backwards thy = FC.backwards thy "gm S \<Longrightarrow> comm_group (gm.a S)";
  val _ = [("the rules first", rules_first), ("the concept first", concept_first)]
    |> List.app (fn (order, thy) =>
      (products |> List.app (fn s =>
         check (order ^ ": " ^ s ^ ", from taking apart alone") (FC.given_alone thy s));
       check (order ^ ": gm S, only given, gives comm_group (gm.a S)") (backwards thy);
       check (order ^ ": the indexes agree") (FC.R.index_agrees thy)));
  val without = FC.like_gp "gm" base;
  val _ = check "without the rules: none of the products"
    (not (exists (FC.has without) products));
  val _ = check "without the rules: gm S, only given, does not give comm_group (gm.a S)"
    (not (backwards without));
  (*the rest of the tables may differ with the order (32.1): only noted*)
  fun only_in thy thy' =
    subtract (fn (p, q) => IT.shape p aconv IT.shape q) (FC.R.theory_propositions thy')
      (FC.R.theory_propositions thy)
    |> map (IT.show (Proof_Context.init_global thy)) |> commas;
  val _ = note ("entries only with the rules first: " ^ only_in rules_first concept_first);
  val _ = note ("entries only with the concept first: " ^ only_in concept_first rules_first);
  val _ = finish ();
\<close>

text \<open>walked is a rule of the user whose conclusion gf matches: the product
  Pw ==> comm_group (units Mw) is taken apart, and the condition of the instance units gives
  Pw ==> monoid Mw (32.4, 38.4).  Of cyc (gprod Gk Hk) the entailment ccg makes
  comm_group (gprod Gk Hk), where gf acts: where gf comes late, ccg is only the road to it (32.5).
  At ufield Uf the item comm_group (units (ring.monoid Uf)) is passed over, and ukm acts on the
  form recorded for it, late too.  At the item comm_group (gprod Zs Zs) of sqg Zs the path has
  group Zs, so pg is refused, late too (4.7, test 6).  fc acts at the base fact concept (cg 3) of
  the item that the activation of kt zm stores, the late pass walking that base fact.\<close>

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_late_entries.out";
  val base = \<^theory>;
  val ccg = FC.intro "ccg";
  val _ =
    [("on a rule of the user", I, "walked", "gf",
      ["Pw \<Longrightarrow> comm_group (Items_Base.units Mw)", "Pw \<Longrightarrow> Items_Base.monoid Mw"]),
     ("through an entailment", ccg, "chained", "gf", ["comm_group Gk"]),
     ("at an item passed over", I, "passed", "ukm", ["kmon (ring.monoid Uf)"]),
     ("at the base fact of a stored item", I, "s_kt", "fc", ["comm_monoid (wc 3)"])]
    |> List.app (fn (what, prepare, entry, rule, products) =>
      let
        val rule_first = base |> prepare |> FC.extraction rule |> FC.intro entry;
        val entry_first = base |> prepare |> FC.intro entry |> FC.extraction rule;
        val without = base |> prepare |> FC.intro entry;
        val _ = [("the rule first", rule_first), ("the rule last", entry_first)]
          |> List.app (fn (order, thy) => products |> List.app (fn s =>
            check (what ^ ", " ^ order ^ ": " ^ s ^ ", from taking apart alone")
              (FC.given_alone thy s)));
        val _ = check (what ^ ", without the rule: no product")
          (not (exists (FC.has without) products));
      in
        check (what ^ ": both orders give one table") (FC.same_table (rule_first, entry_first))
      end);
  val pg = FC.extraction "pg" and refused = FC.intro "refused";
  val _ =
    [("the rule first", base |> pg |> refused), ("the rule last", base |> refused |> pg)]
    |> List.app (fn (order, thy) =>
      check ("at the item comm_group (gprod Zs Zs) of sqg Zs the path refuses pg, " ^ order)
        (not (FC.has thy "Items_Base.group Zs")));
  val _ = finish ();
\<close>

text \<open>kt zm declared at the limit 0 under fc: the theory keeps the batch at the base fact
  concept (cg 3) of the stored item, which the item stated in a proof continues.\<close>

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_late_beside.out";
  val base = \<^theory>;
  val kept =
    base |> FC.extraction "fc" |> FC.limit 0 |> FC.declared "extract_concepts" "s_kt"
    |> FC.limit 100;
  val _ = check "kt zm at the limit 0: the theory keeps one batch at concept (cg 3)"
    (FC.batches kept "cg" = 1);
  val continued =
    FU.handed ["monoid (group.monoid (cg 3))"] (Proof_Context.init_global kept);
  val _ = check "in a proof, the item stated continues it: comm_monoid (wc 3), no work left"
    (IT.proves continued "comm_monoid (wc 3)" andalso null (FU.stopped continued));
  val _ = finish ();
\<close>

text \<open>The equation dw_eq completes dw_rule to
  Pa (Suc ?n) ==> comm_group (gprod (units (mw ?n)) (ug ?n)).  Fed as a concept feeds its
  equations that entry is stored alone, as an instance feeds them it is taken apart (32.4); on it
  gf gives Pa (Suc ?n) ==> comm_group (units (mw ?n)), which is taken apart to
  Pa (Suc ?n) ==> monoid (mw ?n) (38.4), in every order.  All three have one depth note, with the
  place of ?n in it, for the forward step gives no values (32.5).\<close>

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_late_completion.out";
  val base = \<^theory>;
  val completed =
    "Pa (Suc ?n) \<Longrightarrow> comm_group (gprod (Items_Base.units (mw ?n)) (ug ?n))";
  val products =
    ["Pa (Suc ?n) \<Longrightarrow> comm_group (Items_Base.units (mw ?n))",
     "Pa (Suc ?n) \<Longrightarrow> Items_Base.monoid (mw ?n)"];
  val rule = FC.extraction "gf" and entry = FC.intro "dw_rule";
  fun note thy s = Option.mapPartial (FC.R.entry_note thy) (FC.entry thy s);
  val _ =
    [("stored alone", FC.R.Concept_Definition "dw_eq", "concept dw_eq", false),
     ("taken apart", FC.R.Instance "dw_eq", "instance dw_eq", true)]
    |> List.app (fn (how, declaration, name, closed) =>
      let
        val equation = FC.feed declaration "dw_eq";
        val expected =
          (SOME {walked = [name], record = SOME {closed = closed, brought = ([0], [])}}, false);
      in
        [("gf, dw_rule, dw_eq", base |> rule |> entry |> equation),
         ("dw_rule, dw_eq, gf", base |> entry |> equation |> rule),
         ("gf, dw_eq, dw_rule", base |> rule |> equation |> entry)]
        |> List.app (fn (order, thy) =>
          (products |> List.app (fn s =>
             check (how ^ ", " ^ order ^ ": " ^ s) (FC.given_alone thy s));
           check (how ^ ", " ^ order ^ ": the completed entry and the products have one depth note")
             (forall (fn s => note thy s = SOME expected) (completed :: products))));
        check (how ^ ", without gf: no product")
          (not (exists (FC.has (base |> entry |> equation)) products))
      end);
  val _ = finish ();
\<close>

text \<open>qa, whose first premise is on ring.add, acts on the rule
  ring ?R ==> comm_group (ring.add ?R) that the declaration of ring stored; of its relation qk
  makes ring ?R ==> kmon (ring.monoid ?R), and the equation ze_eq completes that to
  ring Ze ==> kmon Zem, whichever comes first (DECISION.md 5.8, test 4).  The projection equation of
  kkm, ring.monoid (kkm.r ?S) = kkm.m ?S, completes it too: both writings are proved from
  kkm X.\<close>

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_late_part.out";
  val base = \<^theory>;
  val rules = FC.extraction "qk" #> FC.extraction "qa";
  val equation = FC.feed (FC.R.Instance "ze_eq") "ze_eq";
  val _ =
    [("the rules first", base |> rules |> equation),
     ("the equation first", base |> equation |> rules)]
    |> List.app (fn (order, thy) =>
      (check (order ^ ": ring ?R \<Longrightarrow> kmon (ring.monoid ?R)")
        (FC.given_alone thy "ring ?R \<Longrightarrow> kmon (ring.monoid ?R)");
       check (order ^ ": ring Ze \<Longrightarrow> kmon Zem") (FC.has thy "ring Ze \<Longrightarrow> kmon Zem");
       check (order ^ ": ring Ze, only given, gives kmon (ring.monoid Ze) and kmon Zem")
        (FC.backwards thy "ring Ze \<Longrightarrow> kmon (ring.monoid Ze)" andalso
          FC.backwards thy "ring Ze \<Longrightarrow> kmon Zem")));
  val _ = check "without the rules: ring Ze, only given, does not give kmon Zem"
    (not (FC.backwards (equation base) "ring Ze \<Longrightarrow> kmon Zem"));
  val concept = FC.run "concept 'a kkm = m: \"'a monoid\" + r: \"'a ring\" where monoid = m";
  val on_part =
    ["kkm X \<Longrightarrow> kmon (ring.monoid (kkm.r X))", "kkm X \<Longrightarrow> kmon (kkm.m X)"];
  val _ =
    [("the rules first", base |> rules |> concept), ("the concept first", base |> concept |> rules)]
    |> List.app (fn (order, thy) => on_part |> List.app (fn s =>
      check (order ^ ", under a projection equation: " ^ s) (FC.backwards thy s)));
  val _ = check "without the rules: neither under the projection equation"
    (not (exists (FC.backwards (concept base)) on_part));
  val _ = finish ();
\<close>


section \<open>The beginning of a theory (32.6; DECISION.md 4.7, 6.6)\<close>

text \<open>gf in one parent and the concept in the other: the beginning of the child walks the item
  rule for gf.  Where one parent has the concept after gf, the child walks nothing: that is seen
  with a parent that sets the limit to 0, which the merge keeps as it stands first, and the
  concept gn, whose item gf takes apart in two steps; a walk would begin its own step at the item
  rule whatever the limit, and leave the batch at the product below as stopped work; the control,
  where no parent has done it, does, and has the first product.  Then a
  parent that has deleted gf and then registered walked, beside one that keeps gf: the child has
  gf back, and its product on walked.  Last, chained in both parents, of which one has done ccg
  there and the other gf: neither has done both, so the child walks chained for the two together,
  and gf acts on what ccg gives.\<close>

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_late_merge.out";
  val base = \<^theory>;
  val product = "gm ?S \<Longrightarrow> comm_group (gm.a ?S)";
  val gf = FC.extraction "gf" and gm = FC.like_gp "gm";
  val with_gf = IT.child "FC_Rule" [base] gf;
  val with_gm = IT.child "FC_Concept" [base] gm;
  val _ = check "the parent with the concept does not have the product"
    (not (FC.has with_gm product));
  val _ = [("the concept's parent first", "FC_AB", [with_gm, with_gf]),
      ("the rule's parent first", "FC_BA", [with_gf, with_gm])]
    |> List.app (fn (order, name, parents) =>
      let val thy = IT.child name parents I in
        check (order ^ ": " ^ product) (FC.given_alone thy product);
        check (order ^ ": the indexes agree") (FC.R.index_agrees thy)
      end);
  val gn = FC.like_gn "gn";
  val (first_n, second_n) =
    ("gn ?S \<Longrightarrow> comm_group (gprod (gn.a ?S) (gn.b ?S))", "gn ?S \<Longrightarrow> comm_group (gn.a ?S)");
  val with_gn = IT.child "FC_Concept_N" [base] gn;
  val finished = IT.child "FC_Done" [base] (gf #> gn);
  val low = IT.child "FC_Low" [base] (FC.limit 0);
  val low_gf = IT.child "FC_Low_Rule" [base] (FC.limit 0 #> gf);
  val skipped = IT.child "FC_Skip" [low, finished] I;
  val control = IT.child "FC_Control" [low_gf, with_gn] I;
  val _ = check "the merges keep the limit 0"
    (forall (fn thy => Config.get_global thy FC.R.extraction_limit = 0) [skipped, control]);
  val _ = check "a parent has done gf at the item rule: no walk, no stopped batch"
    (FC.has skipped second_n andalso FC.batches finished "gn" = 0 andalso
      FC.batches skipped "gn" = 0);
  val _ = check "the control, no parent has done it: the batch below the walk is stopped"
    (FC.batches with_gn "gn" = 0 andalso FC.batches control "gn" = 1);
  val _ = check "the control: the walk's own step begins at the limit 0, the first product"
    (FC.has control first_n andalso not (FC.has control second_n));
  val on_walked = "Pw \<Longrightarrow> comm_group (Items_Base.units Mw)";
  val deleted =
    IT.child "FC_Deleted" [with_gf]
      (FC.declared "concept_extraction del" "gf" #> FC.intro "walked");
  val keeps = IT.child "FC_Keeps" [with_gf] I;
  val back = IT.child "FC_Back" [deleted, keeps] I;
  val _ = check "the parent that has deleted gf: no record, no product"
    (not (FC.records deleted "gf") andalso not (FC.has deleted on_walked));
  val _ = check "its child with a parent that keeps gf: the record is back" (FC.records back "gf");
  val _ = check ("and the product: " ^ on_walked) (FC.given_alone back on_walked);
  val chained = IT.child "FC_Chained" [base] (FC.intro "chained");
  val did_ccg = IT.child "FC_Did_Ccg" [chained] (FC.intro "ccg");
  val did_gf = IT.child "FC_Did_Gf" [chained] gf;
  val _ = check "one parent has done ccg at chained, the other gf: neither has the product"
    (not (exists (fn thy => FC.has thy "comm_group Gk") [did_ccg, did_gf]));
  val _ = [("the parent with ccg first", "FC_Ccg_Gf", [did_ccg, did_gf]),
      ("the parent with gf first", "FC_Gf_Ccg", [did_gf, did_ccg])]
    |> List.app (fn (order, name, parents) =>
      check (order ^ ": comm_group Gk, through both rules")
        (FC.given_alone (IT.child name parents I) "comm_group Gk"));
  val _ = finish ();
\<close>


section \<open>Deletion (32.8, 35; DECISION.md 6.6)\<close>

text \<open>The deletion of gf takes the rule and its record away.  What it made stays, whichever came
  first, also where the rule that was walked, or the entailment on the way, is deleted.  After the
  deletion a concept gets nothing of gf.\<close>

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_late_deletion.out";
  val base = \<^theory>;
  val gf = FC.extraction "gf";
  val delete_gf = FC.declared "concept_extraction del" "gf";
  val delete = FC.declared "concept_intro del";
  (*both orders of a declaration and gf*)
  fun orders declaration =
    [("gf first", base |> gf |> declaration), ("gf last", base |> declaration |> gf)];
  val (walked, gm) = (FC.intro "walked", FC.like_gp "gm");
  val ccg_chained = FC.intro "ccg" #> FC.intro "chained";
  val on_walked =
    ["Pw \<Longrightarrow> comm_group (Items_Base.units Mw)", "Pw \<Longrightarrow> Items_Base.monoid Mw"];
  val _ =
    [("of gf, on an item rule", gm, delete_gf, ["gm ?S \<Longrightarrow> comm_group (gm.a ?S)"]),
     ("of gf, on a rule of the user", walked, delete_gf, on_walked),
     ("of the rule of the user", walked, delete "walked", on_walked),
     ("of the entailment on the way", ccg_chained, delete "ccg", ["comm_group Gk"])]
    |> List.app (fn (what, declaration, deletion, products) =>
      orders declaration |> List.app (fn (order, thy) =>
        check ("deletion " ^ what ^ ", " ^ order ^ ": the products stay")
          (forall (FC.given_alone (deletion thy)) products)));
  val _ = orders walked |> List.app (fn (order, thy) =>
    check ("deletion of the rule of the user, " ^ order ^ ": its own entry goes")
      (not (FC.has (delete "walked" thy) "Pw \<Longrightarrow> comm_group (gprod (Items_Base.units Mw) Hw)")));
  val _ = [("gf", delete_gf), ("walked", delete "walked")] |> List.app (fn (what, deletion) =>
    check ("deletion of " ^ what ^ ": both orders leave one table")
      (FC.same_table (apply2 deletion (base |> gf |> walked, base |> walked |> gf))));
  val after = base |> gf |> delete_gf;
  val _ = check "after the deletion: no record, and the indexes agree"
    (FC.records (gf base) "gf" andalso not (FC.records after "gf") andalso
      FC.R.index_agrees after);
  val _ = check "after the deletion a concept gets no product"
    (not (FC.has (gm after) "gm ?S \<Longrightarrow> comm_group (gm.a ?S)"));
  val _ = check "declared again after the concept, gf gives it"
    (FC.has (after |> gm |> gf) "gm ?S \<Longrightarrow> comm_group (gm.a ?S)");
  (*concept_intro del leaves a forward-use rule alone, and says that it has no such rule*)
  val (kept, warnings) = IT.warned (delete "gf") (gf base);
  val _ = check "concept_intro del of gf: the rule stays, with the warning"
    (FC.records kept "gf" andalso
      exists (String.isPrefix "Not a declared concept_intro rule:") warnings andalso
      FC.has (gm kept) "gm ?S \<Longrightarrow> comm_group (gm.a ?S)");
  val _ = finish ();
\<close>


section \<open>The limit at the declaration of a concept (32.4; DECISION.md 4.7, test 7)\<close>

text \<open>At the limit 0 the declaration of gn, whose item comm_group (gprod (gprod a b) b) gf takes
  apart in two steps, prints two limit lines more than without gf (13.4): one for the item rule
  of gn, the row that the theory walks for gf, and one for the fact gn \<S> of the block that the
  command opens as it ends, also without "begin".  At the item rule, the root of the walk, gf
  begins whatever the limit and gives comm_group (gprod (gn.a \<S>) (gn.b \<S>)) under gn \<S>, where it
  is refused; at the fact gn \<S> it is refused at the item, a node below.  The trace names the two
  facts, the first with the premise gn \<S>.  The theory keeps the batch at the first product.  gf,
  declared again at the limit 100, walks the item rule again.  A fact of a proof of which gf gives
  the proposition of the first product meets its entry, and the batch is continued, on the
  stand-in (31.5).\<close>

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "forward_use_late_limit.out";
  val base = \<^theory>;
  val first = "gn ?S \<Longrightarrow> comm_group (gprod (gn.a ?S) (gn.b ?S))";
  val product = "gn ?S \<Longrightarrow> comm_group (gn.a ?S)";
  val line = "concept extraction stopped at its limit (concept_extraction_limit = 0)";
  val traced = Config.put_global FC.R.extraction_trace;
  (*the theory with gn, declared at the limit 0, and what the command warns of: the limit lines,
    and the trace of each fact on which the limit has stopped work*)
  fun declare_gn what thy =
    let
      val (thy', warnings) = IT.warned (FC.like_gn "gn") (thy |> FC.limit 0 |> traced true);
      val _ = note ("the declaration of gn " ^ what ^ " warns:");
      val _ = List.app note warnings;
      fun those s = filter (String.isSubstring s) warnings;
    in
      (traced false thy',
       {lines = length (those line),
        facts = those "concept extraction stopped the work on a fact at its limit (0)"})
    end;
  val (with_gf, {lines, facts}) = declare_gn "with gf" (FC.extraction "gf" base);
  val (without, {lines = lines0, facts = facts0}) = declare_gn "without gf" base;
  val _ = note ("limit lines: with gf " ^ string_of_int lines ^ ", without " ^
    string_of_int lines0);
  val _ = check "two limit lines more with gf: for the item rule and for the fact of the block"
    (lines = lines0 + 2);
  val _ = check "without gf the limit stops nothing" (lines0 = 0 andalso null facts0);
  val _ = check "with gf it stops work on two facts: first on the item rule, then on gn \<S>"
    (map (String.isSubstring "\<Longrightarrow>") facts = [true, false]);
  val _ = check "the theory keeps the batch at the first product, without gf none"
    (FC.batches with_gf "gn" = 1 andalso FC.batches without "gn" = 0);
  val _ = check "at the item rule gf begins whatever the limit: the first product, not the second"
    (FC.has with_gf first andalso not (FC.has with_gf product));
  val again =
    with_gf |> FC.limit 100 |> FC.declared "concept_extraction del" "gf" |> FC.extraction "gf";
  val _ = check "gf declared again at the limit 100: the product" (FC.has again product);
  (*gf gives the proposition of the first product again, whose entry the theory has: the product
    on the stand-in comes from the work named under that entry alone*)
  val continued =
    Config.put FC.R.extraction_limit 100 (Proof_Context.init_global with_gf)
    |> FC.R.extract_concepts
      [IT.fake with_gf "gn S \<Longrightarrow> comm_group (gprod (gprod (gn.a S) (gn.b S)) (gn.a S))"];
  val _ = check "a later fact that meets the first product continues the batch"
    (IT.has_rule continued "comm_group (gn.a ?S)"
      "comm_group (gprod (gn.a ?S) (gn.b ?S)) \<Longrightarrow> comm_group (gn.a ?S)");
  val _ = check "no work is left" (null (FU.stopped continued));
  val _ = finish ();
\<close>


section \<open>A forward-use rule declared in a block (32.7)\<close>

text \<open>The theory is completed for gf, and no layer of the block is: in the block of gx the
  layer does not have comm_group (gx.a \<S>), which is proved from the theory's rule on gx.  The
  block opened again takes gx \<S> apart with gf.\<close>

concept 'a gx = a: "'a group" + b: "'a group" + assumes ab: "comm_group (gprod a b)"

context gx
begin

declare gf [concept_extraction]

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_late_block.out";
  val goal = "comm_group (gx.a \<S>)";
  val _ = check "the theory has the rule on gx"
    (FC.given_alone \<^theory> "gx ?S \<Longrightarrow> comm_group (gx.a ?S)");
  val _ = check "the layer does not have comm_group (gx.a S)" (not (IT.has \<^context> goal));
  val _ = check "it is proved in the block" (IT.proves \<^context> goal);
  val _ = finish ();
\<close>

end

context gx
begin

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_late_block_again.out";
  val _ = check "opened again, the layer has comm_group (gx.a S)"
    (IT.has \<^context> "comm_group (gx.a \<S>)");
  val _ = finish ();
\<close>

end

declare gf [concept_extraction del]


(*kept last: placed before forward_use_late_limit, this section makes gn's declaration at the
  limit 0 stop work on gn \<S>' twice more, which fails the check there; not yet explained*)

section \<open>A companion kept beside its fact (31.4)\<close>

text \<open>zcm and zq are instances under the condition Pz: the theory has comm_monoid (zcm ?n) and
  group (zq ?n) under it alone, so that km (zcm 3) goes into the table with the companion
  comm_monoid (zcm 3) kept beside it, and km (group.monoid (zq 3)) with group (zq 3); kz's item
  km (tw \<S>) is moved onto the first at zs.  The companion is activated on a path that holds the
  fact beside it (31.4): the rows Lmm, under monoid, and Lc, under the companion's own concept,
  which the fact has refused as it gives their conclusion, do not store km's item
  pt (ph (zcm 3)) again under km (zcm 3), stated or stored, nor at the companion's item
  monoid (group.monoid (zq 3)) on the view.  Under a premise, with the rows and forward-use
  rules, km (zcm 3) is complete at the limit 0.  The forward-use rules that the companion asks
  still act: rcm (zcm 3), rg (zq 3), and rbg (zq 3) under the predicate concept at the type of
  groups.  fmp under monoid, at the companion's item on the view under a premise, stores
  Pz 7 ==> pt (pw (group.monoid (zq 3))) and not its instance under group (zq 3), which the
  theory's rule on group's item rule gives; concept_fact leaves Pz 7 \<or> Pz 3 either way.\<close>

concept_instance zcm: "int comm_monoid"
  where carrier = "UNIV" (transparent) mult = "(+)" (transparent) one = "0" (transparent)
  if pzm: "Pz n" for n :: nat
  sorry

concept_instance zq: "int group"
  where carrier = "UNIV" (transparent) mult = "(+)" (transparent) one = "0" (transparent)
    inv = "uminus" (transparent)
  if pzq: "Pz n" for n :: nat
  sorry

axiomatization zs :: "int monoid" and pw :: "'a monoid \<Rightarrow> 'a pt"
  and rm :: "'a monoid \<Rightarrow> bool" and rcm :: "'a monoid \<Rightarrow> bool" and rkm :: "'a monoid \<Rightarrow> bool"
  and rg :: "'a group \<Rightarrow> bool" and rb :: "'a monoid \<Rightarrow> bool" and rbg :: "'a group \<Rightarrow> bool"
  where tzs: "tz zs = zcm 3"
    and Lmm: "monoid M \<Longrightarrow> Qc M \<Longrightarrow> km M"
    and Lc: "comm_monoid M \<Longrightarrow> Qc M \<Longrightarrow> km M"
    and fm: "monoid M \<Longrightarrow> rm M"
    and fcm: "comm_monoid M \<Longrightarrow> rcm M"
    and fkm: "km M \<Longrightarrow> rkm M"
    and fg: "Items_Base.group G \<Longrightarrow> rg G"
    and fb: "concept (M :: 'a monoid) \<Longrightarrow> rb M"
    and fbg: "concept (G :: 'a group) \<Longrightarrow> rbg G"
    and fmp: "monoid M \<Longrightarrow> pt (pw M)"
    and s_e: "km (zcm 3)"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms tzs}))\<close>

declare Lmm [concept_intro]

lemma
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_kept_companion.out";
    val ctxt0 = \<^context>;
    val _ = check "Lmm, km (zcm 3) stated: the item, not stored again under the fact"
      (let val ctxt = FU.handed ["km (zcm 3)"] ctxt0
       in IT.has ctxt "pt (ph (zcm 3))" andalso not (km_copied ctxt "zcm 3") end);
    val _ = check "Lmm, kz zs: the item, not stored again under km (zcm 3)"
      (let val ctxt = FU.handed ["kz zs"] ctxt0
       in IT.has ctxt "pt (ph (zcm 3))" andalso not (km_copied ctxt "zcm 3") end);
    val _ = check "Lmm, km (group.monoid (zq 3)) stated: not stored again at the companion's item"
      (not (km_copied (FU.handed ["km (group.monoid (zq 3))"] ctxt0) "group.monoid (zq 3)"));
    val _ = finish ();
  \<close>
  show True ..
qed

declare Lmm [concept_intro del] and Lc [concept_intro]

lemma
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_kept_companion_own.out";
    val ctxt = FU.handed ["km (zcm 3)"] \<^context>;
    val _ = check "Lc, under the companion's concept, km (zcm 3) stated: the item, not stored again"
      (IT.has ctxt "pt (ph (zcm 3))" andalso not (km_copied ctxt "zcm 3"));
    val _ = finish ();
  \<close>
  show True ..
qed

declare Lm [concept_intro] and Lmm [concept_intro]
declare fm [concept_extraction] and fcm [concept_extraction] and fkm [concept_extraction]
  and fg [concept_extraction] and fb [concept_extraction] and fbg [concept_extraction]

lemma
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_kept_companion_limit.out";
    val ctxt0 = \<^context>;
    val traced = Config.put FU.R.extraction_trace true ctxt0;
    val (low, said) = IT.warned (FU.handed_at 0 traced) "Pz 7 \<Longrightarrow> km (zcm 3)";
    val _ = List.app note said;
    val _ = check "Pz 7 \<Longrightarrow> km (zcm 3) at the limit 0: no warning, no piece"
      (null said andalso null (FU.stopped low));
    val _ = check "km (zcm 3): rcm (zcm 3), under the companion's concept (guard)"
      (FU.in_hand (FU.handed ["km (zcm 3)"] ctxt0) "rcm (zcm 3)");
    val _ = check "km (group.monoid (zq 3)): rg (zq 3) and rbg (zq 3), at the companion (guard)"
      (let val ctxt = FU.handed ["km (group.monoid (zq 3))"] ctxt0
       in FU.in_hand ctxt "rg (zq 3)" andalso FU.in_hand ctxt "rbg (zq 3)" end);
    val _ = finish ();
  \<close>
  show True ..
qed

declare Lm [concept_intro del] and Lmm [concept_intro del] and Lc [concept_intro del]
declare fm [concept_extraction del] and fcm [concept_extraction del]
  and fkm [concept_extraction del] and fg [concept_extraction del] and fb [concept_extraction del]
  and fbg [concept_extraction del]
declare fmp [concept_extraction]

lemma
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_kept_companion_item.out";
    val ctxt = FU.handed ["Pz 7 \<Longrightarrow> km (group.monoid (zq 3))"] \<^context>;
    val goal = "pt (pw (group.monoid (zq 3)))";
    val _ = check "fmp, under a premise: Pz 7 \<Longrightarrow> pt (pw (group.monoid (zq 3))) (guard)"
      (IT.has_rule ctxt goal ("Pz 7 \<Longrightarrow> " ^ goal));
    val _ = check "fmp, under a premise: not its instance under group (zq 3)"
      (not (IT.has_rule ctxt goal ("Items_Base.group (zq 3) \<Longrightarrow> " ^ goal)));
    val conditions =
      Concept_Fact.concept_fact_tac
        {instantiate = false, conditions = true, max_distance = NONE, warn_goal_limit = false}
        ctxt 1 (Goal.init (Thm.cterm_of ctxt (IT.prop ctxt goal)))
      |> Seq.list_of |> map Thm.prems_of;
    val _ = check "concept_fact leaves Pz 7 \<or> Pz 3 (guard)"
      (eq_list (eq_list (op aconv)) (conditions, [[IT.prop ctxt "Pz 7 \<or> Pz 3"]]));
    val _ = finish ();
  \<close>
  show True ..
qed

declare fmp [concept_extraction del]

text \<open>km (zcm 3) declared after the row Lmm: km's item is not stored again under the fact, as in
  a proof.  The other way round it is, a known exception: the late pass of the row walks the
  companion as a root, and the theory does not record beside which fact it was kept (1.1 of
  CONCEPT_STORED_BASE_FACT_PLAN.md, residue (ii)).\<close>

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_late_kept_companion.out";
  val base = \<^theory>;
  val row = FC.intro "Lmm" and fact = FC.declared "extract_concepts" "s_e";
  val copy = "km (zcm 3) \<Longrightarrow> pt (ph (zcm 3))";
  val _ = check "the row Lmm, then km (zcm 3): km's item is not stored again under it"
    (not (FC.has (base |> row |> fact) copy));
  val _ = check "known exception: km (zcm 3), then the row Lmm: km's item is stored again"
    (FC.has (base |> fact |> row) copy);
  val _ = finish ();
\<close>

end
