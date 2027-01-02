(*Forward-use rules in a traversal (28 and 31.4 of CONCEPT_DESIGN_B_REASONING.md; part_d_plan.md
  3.2): where they act, on the form of a concept fact that is taken apart and through its
  definitional ancestors, the predicate concept included; their products, with the premises of
  the place's theorem; the count, the estimate, the limit, the continuation, and a fact taken
  apart again; the identical-fact skip, which holds only without premises and where the context
  itself has the fact, and the root; the path, the items before in the activation among it, whose
  refusal is not a use; the items that an activation passes over, which stay passed over; a rule
  that comes back to itself, and its next round; a round that a selector rewrite hides from the
  detection, and the rules that the detection withheld at a batch that is continued; a law of
  towers, used forward; a rule whose first premise names a view (5.8 of DECISION.md of
  concept_B2_forward_use_rules_pending_2026-12-14); and the base fact beside an item that an
  activation stores.  Then what a theory has of such a rule, which is nothing: in the activation
  list of a concept, in its table, whatever is declared and in whatever order, and in the work
  that it keeps; and in a block.  Last, a companion kept beside its fact.  Each check is an
  assertion; what is checked goes to the files forward_use_*.out next to this theory*)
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

(*the context of thy with the facts, handed over before the forward-use rules of these names are
  declared*)
fun handed_before names facts thy =
  Proof_Context.init_global thy |> handed facts
  |> Proof_Context.transfer (fold extraction names thy);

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
  makes the product an entry.  1: kt zm gives comm_monoid (wc 3); below a premise it stores
  kt zm ==> comm_monoid (wc 3).  2: the batch counts 1 and may be stopped:
  at the limit 0 the piece is at concept (cg 3), and the item handed over continues it.  3: a base
  fact that the table has is not new: no batch.  5: the item handed over is complete from the
  limit 3, kt zm from 4; at 3, kt zm and then the item give the product without the limit's
  line.\<close>

consts tw :: "'a monoid \<Rightarrow> 'a monoid" tz :: "'a monoid \<Rightarrow> 'a monoid"
  cg :: "nat \<Rightarrow> int group" wc :: "nat \<Rightarrow> int monoid"

concept 'a kt = "'a comm_monoid" + assumes kt_c: "monoid (tw \<S>)"
concept 'a pt = pp :: "'a set"
consts pf :: "'a monoid \<Rightarrow> 'a pt" ph :: "'a monoid \<Rightarrow> 'a pt"
concept 'a km = "'a monoid" + assumes km_c: "pt (pf \<S>)"
concept 'a kz = "'a comm_monoid" + assumes kz_c: "km (tw \<S>)"

axiomatization zm :: "int monoid" and rc :: "nat \<Rightarrow> bool"
  where twz: "tw M = tz M" and tzc: "tz zm = group.monoid (cg 3)" and pfh: "pf M = ph M"
    and fc: "concept (cg n) \<Longrightarrow> rc n"
    and rc_c: "rc n \<Longrightarrow> comm_monoid (wc n)"
    and s_kt: "kt zm"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms twz tzc pfh}))\<close>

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

text \<open>Below a premise the batch of fc stands at kt zm \<Longrightarrow> concept (cg 3), a place with premises, and
  is measured by that theorem (13.2).  1, large: at zl, kt's item is moved onto
  monoid (group.monoid (cg 1125899906842624)), whose base fact has 55 symbols; at the limit 100,
  Ho \<Longrightarrow> kt zl stores kt zl \<Longrightarrow> comm_monoid (wc 1125899906842624), with nothing stopped or
  capped and no line.\<close>

axiomatization Ho :: bool and zl :: "int monoid"
  where tzl: "tz zl = group.monoid (cg 1125899906842624)"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms tzl}))\<close>

lemma
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_stored_base_premised.out";
    val _ = check "1: Ho \<Longrightarrow> kt zm stores kt zm \<Longrightarrow> comm_monoid (wc 3)"
      (IT.has_rule (FU.handed ["Ho \<Longrightarrow> kt zm"] \<^context>) "comm_monoid (wc 3)"
        "kt zm \<Longrightarrow> comm_monoid (wc 3)");
    val product = "comm_monoid (wc 1125899906842624)";
    val (large, said) = IT.warned (FU.handed_at 100 \<^context>) "Ho \<Longrightarrow> kt zl";
    val {capped, stopped} = FU.R.destruction_state large;
    val _ =
      check ("1, large: at the limit 100, Ho \<Longrightarrow> kt zl stores kt zl \<Longrightarrow> " ^ product ^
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
  forward-use rule fw, counts; its theorem is 20 symbols larger than the fact, so
  that at the limit 10 it is refused, though its stand-in is smaller than the fact: a piece is
  left at it, its product comm_monoid (wd (Suc \<dots> 3)) is not stored, and the line is said.  At
  the limit 1000 the product is there.\<close>

consts Big :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" wd :: "nat \<Rightarrow> int monoid"

axiomatization
  where rcS: "rc n \<Longrightarrow>
      comm_monoid (wc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc
        (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc n)))))))))))))))))))))"
    and fw: "comm_monoid (wc n) \<Longrightarrow> comm_monoid (wd n)"

declare rcS [concept_extraction] and fw [concept_extraction]

lemma
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_stored_base_large_premise.out";
    val ctxt0 = \<^context>;
    val number = funpow 20 (fn s => "Suc (" ^ s ^ ")") "3";
    val (wc, wd) = ("wc (" ^ number ^ ")", "wd (" ^ number ^ ")");
    fun handed n =
      IT.warned (FU.handed_at n ctxt0) "Big 1000000 2000000 3000000 4000000 \<Longrightarrow> concept (cg 3)";
    val (ctxt, said) = handed 10;
    fun product ctxt = not (null (FU.concluding ctxt ("comm_monoid (" ^ wd ^ ")")));
    val stand_in = IT.prop ctxt0 ("comm_monoid (" ^ wc ^ ") \<Longrightarrow> comm_monoid (" ^ wc ^ ")");
    val at = "6: Big \<dots> \<Longrightarrow> concept (cg 3) at the limit 10: ";
    val _ = check (at ^ "fw's batch is refused: a piece at it")
      (exists (fn (key, _) => key aconv stand_in) (FU.stopped ctxt));
    val _ = check (at ^ "not its product comm_monoid (wd (Suc \<dots> 3))") (not (product ctxt));
    val _ = check "6: at the limit 1000 the product" (product (#1 (handed 1000)));
    val _ = check (at ^ "the line")
      (exists (String.isPrefix "concept extraction stopped at its limit") said);
    val _ = finish ();
  \<close>
  show True ..
qed

declare rcS [concept_extraction del] and fw [concept_extraction del]

text \<open>The same at the base fact of a fact handed over, which is activated on a path that holds the
  fact (31.4), and at one stored by kz's item; a stopped batch there is continued, whether the
  item or the base fact is handed over\<close>

lemma
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_use_base_path.out";
    val ctxt0 = \<^context>;
    val product = "comm_monoid (wc 3)" and item = "km (group.monoid (cg 3))";
    val _ = [("stated", item), ("stored", "kz zm")] |> List.app (fn (route, s) =>
      let val ctxt = FU.handed [s] ctxt0 in
        check (route ^ ", " ^ s ^ ": " ^ product ^ ", an entry and proved")
          (IT.has ctxt product andalso IT.proves ctxt product)
      end);
    val low = FU.handed_at 0 ctxt0 "kz zm";
    val _ = [item, "concept (cg 3)"] |> List.app (fn s =>
      let val ctxt = FU.handed_at 100 low s in
        check ("kz zm at the limit 0, then " ^ s ^ " at 100: " ^ product ^ ", no work left")
          (IT.proves ctxt product andalso null (FU.stopped ctxt))
      end);
    val _ = finish ();
  \<close>
  show True ..
qed

declare fc [concept_extraction del]


section \<open>The count, the limit and the root (28, 31.5)\<close>

text \<open>bag's list is empty, so that nothing waits in the estimate.  The relation
  rbag (bprod Ba Bb), handed over, gives bag (bprod Ba Bb) by rbag_bag, its own step, which counts
  nothing: bag (bprod Ba Bb) is a node below, and counts 1 as a fact.  pb and bq act on it in one
  batch, which counts 1; their product bag Ba counts 1 as a fact, and bq acts on it in the next
  round, at the limit 4.  The table of the theory has bag (bprod Bc Bd), and of pb nothing;
  handed over, the forward-use rules act on it as on any root, whatever the limit: their batch is
  a step at the fact itself.  A batch refused at the node below is made anew where the relation
  fact is handed over again at a higher limit: the fact is taken apart again (4A.5).  Where pb
  gives that node from bag (bprod (bprod Ba Bb) Bc), it is not activated and only meets its
  entry, and the piece is continued: bag Ba comes from the piece alone.\<close>

concept 'a bag = elems :: "'a set"

axiomatization bprod :: "'a bag \<Rightarrow> 'b bag \<Rightarrow> ('a \<times> 'b) bag"
  and relb :: "'a bag \<Rightarrow> bool" and rbag :: "'a bag \<Rightarrow> bool"
  where pb: "bag (bprod B C) \<Longrightarrow> bag B"
    and bq: "bag B \<Longrightarrow> relb B"
    and rbag_bag: "rbag B \<Longrightarrow> bag B"

axiomatization Ba :: "int bag" and Bb :: "int bag" and Bc :: "int bag" and Bd :: "int bag"
  where bcd: "bag (bprod Bc Bd)"

declare bcd [concept_intro]
declare pb [concept_extraction] and bq [concept_extraction] and rbag_bag [concept_extraction]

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
  val _ = check "a root that the table has: its batch, a step at the fact itself, is made at 0"
    (root = SOME 0);
  val _ = check "the table has nothing of pb: no bag Bc" (not (IT.has ctxt0 "bag Bc"));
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

text \<open>The item bag (bag_holder.hb Bh) is moved to bag (bprod Bc Bd), which the theory has: pb acts
  there all the same, and not where the context has the fact, handed over before pb is declared
  (28)\<close>

declare pb [concept_extraction del] and bq [concept_extraction del]
  and rbag_bag [concept_extraction del]

concept 'a bag_holder = hb: "'a bag"

axiomatization Bh :: "(int \<times> int) bag_holder" where bh: "bag_holder.hb Bh = bprod Bc Bd"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms bh}))\<close>

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_known.out";
  fun gives facts =
    IT.has (FU.handed ["bag_holder Bh"] (FU.handed_before ["pb"] facts \<^theory>)) "bag Bc";
  val _ = check "the theory has bag (bprod Bc Bd): pb acts at the item, bag Bc" (gives []);
  val _ = check "the context has it: pb is not asked at the item"
    (not (gives ["bag (bprod Bc Bd)"]));
  val _ = finish ();
\<close>


section \<open>The estimate of an activation and the limit (31.5)\<close>

text \<open>h5 is asked at the last of the five items of hf5.  There the count is 1, the fact itself;
  the items formed before are not counted yet, and the five items of the activation wait in the
  estimate: the batch begins where 1 + 5 is below the limit, at 7.  Without the estimate it would
  begin sooner, with the items counted twice later.\<close>

axiomatization B1 :: "int monoid" and B2 :: "int monoid" and B3 :: "int monoid"
  and B4 :: "int monoid" and A5 :: "int group" and r5 :: "int group \<Rightarrow> bool"

concept 'a hf5 = "'a monoid" +
  assumes b1: "Items_Base.comm_monoid B1" and b2: "Items_Base.comm_monoid B2"
    and b3: "Items_Base.comm_monoid B3" and b4: "Items_Base.comm_monoid B4"
    and a5: "Items_Base.group A5"

axiomatization where h5: "Items_Base.group G \<Longrightarrow> r5 G"

declare h5 [concept_extraction]

lemma
  fixes G :: "int monoid"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_estimate.out";
    val least = FU.least_in_hand \<^context> "r5 A5" "hf5 G";
    val _ = note ("the least limit: " ^ IT.limit_text least);
    val _ = check "the batch at the last item is refused at the limit 6 and begins at 7"
      (least = SOME 7);
    val _ = finish ();
  \<close>
  show True ..
qed

declare h5 [concept_extraction del]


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

ML \<open>
(*the lines of the message on the round that this rule, as the message prints it, makes at
  group g*)
fun round_lines rule g =
  ["  the round:",
   "    Items_Base.group " ^ g,
   "    by " ^ rule ^ ": comm_group (center " ^ g ^ ")",
   "    by the definition of \"comm_group\": Items_Base.group (center " ^ g ^ ")",
   "  in general: \"Items_Base.group ?G\" becomes \"Items_Base.group (center ?G)\""];
\<close>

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
    val _ = check "the loop is stopped after one round: the message"
      (member (op =) warnings (cat_lines
        ("concept extraction stopped a loop of rules after one round: repeated, the round below \
          \would make larger and larger facts without end" ::
         "  fact: Items_Base.group G" :: round_lines "center_comm" "G")));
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

text \<open>A rule without a name is printed as its proposition; it acts on t9 only, so that it can stay.
  A fact with four loops: the message counts them and shows three\<close>

typedecl t9

lemma [concept_extraction]: "Items_Base.group (G :: t9 group) \<Longrightarrow> comm_group (center G)"
  by (rule center_comm)

lemma
  fixes A B C D E :: "t9 group"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_loops.out";
    val four = "Items_Base.group A \<and> Items_Base.group B \<and> Items_Base.group C \<and> Items_Base.group D";
    fun said fact =
      let val (_, warnings) = IT.warned (FU.handed [fact]) \<^context>
      in List.app note warnings; warnings end;
    val _ = check "four loops of a rule without a name: the message"
      (said four = [cat_lines
        (["concept extraction stopped loops of rules after one round, at 4 places: repeated, each \
          \round below would make larger and larger facts without end",
          "  fact: " ^ four] @
         maps (round_lines "\"Items_Base.group ?G \<Longrightarrow> comm_group (center ?G)\"") ["A", "B", "C"] @
         ["  and 1 more place"])]);
    val _ = check "five: 2 more places"
      (map (List.last o split_lines) (said (four ^ " \<and> Items_Base.group E")) =
        ["  and 2 more places"]);
    val _ = finish ();
  \<close>
  show True ..
qed


section \<open>A selector rewrite interrupts the detection, not the count (31.5)\<close>

text \<open>Qh gives hder (mk G) on comm_group G, whose item comm_group (derived (mk G)) begins the round
  again.  Where the selector Simpset moves that item to comm_group (st G), the detection does not
  see the round, and the limit ends it.\<close>

axiomatization derived :: "'a group \<Rightarrow> 'a group" and mk :: "'a group \<Rightarrow> 'a group"
  and st :: "'a group \<Rightarrow> 'a group" and Zl :: "int group"

concept 'a hder = "'a group" + assumes hd_i: "comm_group (derived \<S>)"

axiomatization where
  derived_mk: "derived (mk G) = st G"
  and Qh: "comm_group (G :: int group) \<Longrightarrow> hder (mk G)"

declare Qh [concept_extraction]

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "forward_use_rewritten_loop.out";
  val ctxt = Config.put Concept_Reasoner.extraction_trace true \<^context>;
  val moved = Context.proof_map
    (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms derived_mk})) ctxt;
  fun handed n ctxt =
    let val (result, warnings) = IT.warned (IT.assumed_at_limit n ctxt) "comm_group Zl"
    in (List.app note warnings; (not (null (FU.stopped result)), warnings)) end;
  val loop = exists (String.isSubstring "stopped a loop of rules");
  val _ = [4, 12] |> List.app (fn n =>
    let
      val at = " at the limit " ^ string_of_int n;
      val (stopped, said) = handed n ctxt;
      val (stopped', said') = handed n moved;
    in
      check ("as it stands" ^ at ^ ": the detection stops the round, the limit nothing")
        (loop said andalso not stopped);
      check ("the item moved" ^ at ^ ": the limit stops it, the detection nothing")
        (stopped' andalso not (loop said'))
    end);
  val _ = finish ();
\<close>

declare Qh [concept_extraction del]


section \<open>A continuation leaves out the rules that the detection withheld (31.5)\<close>

text \<open>At group (derived A), the product of Qr at group A, the round of Qr would make larger facts,
  so that the detection withholds it there; Sr is a repeat, so that the batch counts, and the limit
  1 refuses it.  Another fact that contains group A continues the piece: Sr is used at derived A,
  and Qr is left out.\<close>

typedecl t8

axiomatization rr :: "t8 group \<Rightarrow> bool" where
  Qr: "Items_Base.group (G :: t8 group) \<Longrightarrow> comm_group (derived G)"
  and Sr: "Items_Base.group (G :: t8 group) \<Longrightarrow> rr G"

declare Qr [concept_extraction] and Sr [concept_extraction]

lemma
  fixes A :: "t8 group"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_use_withheld.out";
    val ctxt0 = Config.put Concept_Reasoner.extraction_trace true \<^context>;
    val low = FU.handed_at 1 ctxt0 "Items_Base.group A";
    val _ = check "at the limit 1 the batch at derived A is refused"
      (not (null (FU.stopped low)) andalso not (FU.in_hand low "rr (derived A)"));
    val (next, warnings) =
      IT.warned (FU.handed_at 100 low) "Items_Base.group A \<and> comm_monoid (undefined :: int monoid)";
    val _ = List.app note warnings;
    val _ = check "another fact that contains group A: the piece is continued, none is left"
      (exists (String.isSubstring "continued 1 piece") warnings andalso null (FU.stopped next));
    val _ = check "the detection is not asked again"
      (not (exists (String.isSubstring "stopped a loop of rules") warnings));
    val _ = check "the continuation uses Sr" (FU.in_hand next "rr (derived A)");
    val _ = check "the continuation leaves Qr out"
      (not (IT.has next "comm_group (derived (derived A))"));
    val _ = finish ();
  \<close>
  show True ..
qed

declare Qr [concept_extraction del] and Sr [concept_extraction del]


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
  that premise.  Where the context has cg2 (holder.h Yd), handed over before gr is declared, gr is
  not asked at that item, at any limit; what the theory has, here cg2 (holder.h Yc), does not
  count.\<close>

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
    val _ = finish ();
  \<close>
  show True ..
qed

declare gr [concept_extraction del] and relg_ex [concept_extraction del]

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "forward_use_skip.out";
  fun least facts Y =
    FU.least_in_hand (FU.handed_before ["gr"] facts \<^theory>) ("relg (holder.h " ^ Y ^ ")")
      ("holder " ^ Y);
  val (new, in_theory) = (least [] "Yd", least [] "Yc");
  val in_context = least ["cg2 (holder.h Yd)"] "Yd";
  val _ =
    note ("the least limits for relg: " ^
      commas (map IT.limit_text [new, in_theory, in_context]));
  val _ = check "the skip: where the context has the item, gr is not asked there"
    (is_none in_context);
  val _ = check "where the theory has it, gr is asked as where nothing has it"
    (is_some new andalso in_theory = new);
  val _ = finish ();
\<close>

text \<open>holder2 has two items on one view, cg2 (holder2.h S) and kg (holder2.h S), and gr is
  filed under group, which both give.  Where the context has one of them, gr is left out there.
  That item is on the path of the other, but with the name group as not asked, so that gr is
  asked at the other and acts there, whichever the context has and whichever comes first.  In
  holder3 the other item has a premise of its own: gr acts at Ph ==> kg (holder3.h Y3), and
  relg_comm makes of its product Ph ==> comm_group (holder3.h Y3).\<close>

axiomatization Ph :: bool

concept 'a holder2 = h: "'a cg2" + assumes hk: "kg h"
concept 'a holder3 = h: "'a cg2" + assumes hk3: "Ph \<Longrightarrow> kg h"

axiomatization Yg :: "int holder2" and Y3 :: "int holder3"
  where relg_comm: "relg G \<Longrightarrow> comm_group G"

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_names.out";
  fun known rules s = FU.handed_before rules [s] \<^theory>;
  val _ = ["cg2 (holder2.h Yg)", "kg (holder2.h Yg)"] |> List.app (fn s =>
    let val ctxt = known ["gr"] s in
      check ("the context has " ^ s ^ " alone: gr acts at the other item")
        (not (FU.in_hand ctxt "relg (holder2.h Yg)") andalso
          FU.in_hand (FU.handed ["holder2 Yg"] ctxt) "relg (holder2.h Yg)")
    end);
  val ctxt = FU.handed ["holder3 Y3"] (known ["gr", "relg_comm"] "cg2 (holder3.h Y3)");
  val product = "comm_group (holder3.h Y3)";
  val _ = check ("the context has cg2 (holder3.h Y3): gr acts at Ph ==> kg (holder3.h Y3): " ^
      "Ph ==> " ^ product ^ ", and not without Ph")
    (IT.has_rule ctxt product ("Ph \<Longrightarrow> " ^ product) andalso not (IT.has ctxt product));
  val _ = finish ();
\<close>


section \<open>A root on an instance term; the premises of the theorem in the record of a use (28;
  part_d_plan.md 3.2)\<close>

text \<open>The table of the theory has ring (zz 0): handed over, alone or as a part of a
  conjunction, uz acts on it as a fact that came in, and its instance
  term is taken apart, which gives Pz 0; both are steps at the fact itself, which begin
  whatever the limit, so that at the limits 0 and 1 nothing is stopped and handed over again at
  100 it is passed over.  The table has cring zc, which takes the place of
  ring zc (strengthen), and uz acts on ring zc all the same.  Pz 1 \<Longrightarrow> ufield Rr, taken apart
  first, uses uz through the definition of ufield under its premise; ufield Rr itself, without
  premises, still gets qz Rr.\<close>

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

axiomatization qz :: "'a ring \<Rightarrow> bool"
  where rz0: "ring (zz 0)"
    and uz: "ring R \<Longrightarrow> qz R"

declare rz0 [concept_intro]
declare uz [concept_extraction]

lemma
  fixes Rr :: "'a ring"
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
    val _ = check "a use under a premise does not keep uz from ufield Rr itself"
      (FU.in_hand (FU.handed ["(Pz 1 \<longrightarrow> ufield Rr) \<and> ufield Rr"] ctxt0) "qz Rr");
    val _ = finish ();
  \<close>
  show True ..
qed

declare uz [concept_extraction del]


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


section \<open>The table of a theory has nothing of a forward-use rule (28)\<close>

text \<open>Each case declares something at whose entries a forward-use rule could act, in both orders
  with the rule, and by merges with the parents in both orders: each table is that without the
  rule, so is it after the rule is deleted, and at the limit 0 the theory keeps no batch.  gm is
  a concept whose item comm_group (gprod (gm.a S) (gm.b S)) gf matches; the item of ring is one
  of qa, whose product qk acts on; walked is a fact, chained one of which the entailment ccg
  makes a comm_group fact; passed has an item that the activation passes over; s_kt stores an
  item with its base fact beside it; and dw_rule and dw_eq complete each other.  In a proof, as
  a fact handed over, each gives the product wherever the theory has the rules, and not after
  they are deleted\<close>

axiomatization Pw :: bool and Mw :: "int monoid" and Hw :: "int group"
  and Gk :: "int group" and Hk :: "int group" and Uf :: "int ring" and Ze :: "int ring"
  and Pa :: "nat \<Rightarrow> bool" and dw :: "nat \<Rightarrow> (int \<times> int) group" and ug :: "nat \<Rightarrow> int group"
  and mw :: "nat \<Rightarrow> int monoid"

concept 'a kmon = "'a monoid" + assumes km: "carrier \<noteq> {}"

axiomatization
  where ccg: "cyc G \<Longrightarrow> comm_group G"
    and ukm: "comm_group (Items_Base.units M) \<Longrightarrow> kmon M"
    and qk: "qr R \<Longrightarrow> kmon (ring.monoid R)"
    and walked: "Pw \<Longrightarrow> comm_group (gprod (Items_Base.units Mw) Hw)"
    and chained: "cyc (gprod Gk Hk)"
    and passed: "ufield Uf"
    and dw_rule: "Pa n \<Longrightarrow> comm_group (dw n)"
    and dw_eq: "dw (Suc n) = gprod (Items_Base.units (mw n)) (ug n)"

ML \<open>
structure FC =
struct

structure R = Concept_Reasoner;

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

(*the equation of this name fed as this declaration feeds it*)
fun feed declaration name thy =
  Context.theory_map
    (R.add_instance_equations
      {declaration = declaration, conditioned = false, rewrites = [Global_Theory.get_thm thy name],
       pos = Position.none}) thy;

(*the entries of two theories, each with its sources: alike*)
fun same_table thys =
  let
    fun table thy = map (fn p => (p, the (R.entry_sources thy p))) (R.theory_propositions thy);
    fun eq_sources ({rules, given, completions_of},
        {rules = rules', given = given', completions_of = completions_of'}) =
      eq_set (op aconv) (rules, rules') andalso given = given' andalso
      eq_set (op aconv) (completions_of, completions_of');
  in eq_set (eq_pair (op aconv) eq_sources) (apply2 table thys) end;

(*how many batches the theory keeps*)
fun batches thy =
  length (filter (fn {kind, ...} => kind = 3) (#pieces (R.stored_work thy)));

val limit = Config.put_global R.extraction_limit;

end
\<close>

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_table.out";
  val base = \<^theory>;
  val dw_rule = FU.intro "dw_rule";
  fun dw_eq declaration = FC.feed (declaration "dw_eq") "dw_eq";
  val gm = FC.like_gp "gm";
  (*the declaration, the rules, a fact that the theory has of it, and what the rules give of it in
    a proof*)
  val cases =
    [("the item rule of a concept", gm, ["gf"], "gm (undefined :: int gm)",
      "comm_group (gm.a (undefined :: int gm))"),
     ("an item rule on a view", I, ["qk", "qa"], "ring Ze", "kmon (ring.monoid Ze)"),
     ("a fact", FU.intro "walked", ["gf"], "Pw \<Longrightarrow> comm_group (gprod (Items_Base.units Mw) Hw)",
      "Pw \<Longrightarrow> Items_Base.monoid Mw"),
     ("through an entailment", FU.intro "ccg" #> FU.intro "chained", ["gf"],
      "comm_group (gprod Gk Hk)", "comm_group Gk"),
     ("an item passed over", FU.intro "passed", ["ukm"], "ufield Uf", "kmon (ring.monoid Uf)"),
     ("the base fact of a stored item", FU.intro "s_kt", ["fc"], "kt zm", "comm_monoid (wc 3)"),
     ("a completion, by a concept", dw_rule #> dw_eq FC.R.Concept_Definition, ["gf"],
      "Pa (Suc n) \<Longrightarrow> comm_group (gprod (Items_Base.units (mw n)) (ug n))",
      "Pa (Suc n) \<Longrightarrow> Items_Base.monoid (mw n)"),
     ("a completion, by an instance", dw_rule #> dw_eq FC.R.Instance, ["gf"],
      "Pa (Suc n) \<Longrightarrow> comm_group (gprod (Items_Base.units (mw n)) (ug n))",
      "Pa (Suc n) \<Longrightarrow> Items_Base.monoid (mw n)")];
  val _ =
    cases |> List.app (fn (what, declaration, names, fact, product) =>
      let
        val rules = fold FU.extraction names;
        val without = declaration base;
        val rules_last = rules without;
        val with_rules = IT.child "FC_Rules" [base] rules;
        val declared = IT.child "FC_Declared" [base] declaration;
        (*each theory, the one without the rules that its table is that of, and whether the rules
          act in it*)
        val _ =
          [("the rules first", declaration (rules base), without, true),
           ("the rules last", rules_last, without, true),
           ("the rules' parent first", IT.child "FC_M" [with_rules, declared] I, declared, true),
           ("the rules' parent last", IT.child "FC_N" [declared, with_rules] I, declared, true),
           ("the rules deleted", fold (FU.declared "concept_extraction del") names rules_last,
             without, false)]
          |> List.app (fn (order, thy, thy0, act) =>
           (check (what ^ ", " ^ order ^ ": the table without the rules")
              (FC.same_table (thy, thy0));
            check (what ^ ", " ^ order ^ ": the indexes agree") (FC.R.index_agrees thy);
            check (what ^ ", " ^ order ^ ", handed over in a proof: " ^
                (if act then "" else "not ") ^ product)
              (IT.proves (FC.R.extract_concepts [IT.fake thy fact] (Proof_Context.init_global thy))
                product = act)));
        val low = declaration (rules (FC.limit 0 base));
      in check (what ^ ", at the limit 0: no batch is kept") (FC.batches low = 0) end);
  val _ = finish ();
\<close>


section \<open>The limit at the declaration of a concept (32.4; DECISION.md 4.7, test 7)\<close>

text \<open>At the limit 0 the declaration of gm prints one limit line more than without gf (13.4), for
  the fact gm \<S> of the block that the command opens as it ends, also without "begin": gf is
  refused at its item, a node below.  The trace names that fact\<close>

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "forward_use_limit_concept.out";
  val base = \<^theory>;
  val line = "concept extraction stopped at its limit (concept_extraction_limit = 0)";
  (*what the declaration of gm at the limit 0 warns of: the limit lines, and the trace of each fact
    on which the limit has stopped work*)
  fun declare_gm what thy =
    let
      val (_, warnings) =
        IT.warned (FC.like_gp "gm")
          (thy |> FC.limit 0 |> Config.put_global FC.R.extraction_trace true);
      val _ = note ("the declaration of gm " ^ what ^ " warns:");
      val _ = List.app note warnings;
      fun those s = filter (String.isSubstring s) warnings;
    in
      (length (those line),
       those "concept extraction stopped the work on a fact at its limit (0)")
    end;
  val (lines, facts) = declare_gm "with gf" (FU.extraction "gf" base);
  val (lines0, facts0) = declare_gm "without gf" base;
  val _ = check "without gf the limit stops nothing" (lines0 = 0 andalso null facts0);
  val _ = check "with gf: one limit line, and one fact, without premises"
    (lines = 1 andalso map (String.isSubstring "\<Longrightarrow>") facts = [false]);
  val _ = finish ();
\<close>


section \<open>A forward-use rule declared in a block (28, 32.7)\<close>

text \<open>It acts on what is handed over after it: in the block of gx, whose fact gx \<S> is there
  before the rule, comm_group (gx.a \<S>) is not proved.  The
  block opened again takes gx \<S> apart with gf.\<close>

concept 'a gx = a: "'a group" + b: "'a group" + assumes ab: "comm_group (gprod a b)"

context gx
begin

declare gf [concept_extraction]

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_block.out";
  val goal = "comm_group (gx.a \<S>)";
  val _ = check "the block has gx S from before gf: comm_group (gx.a S) is not proved"
    (not (IT.proves \<^context> goal));
  val _ = finish ();
\<close>

end

context gx
begin

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_use_block_again.out";
  val _ = check "opened again, the block has comm_group (gx.a S)"
    (IT.has \<^context> "comm_group (gx.a \<S>)");
  val _ = finish ();
\<close>

end

declare gf [concept_extraction del]


section \<open>A companion kept beside its fact (31.4)\<close>

text \<open>zcm and zq are instances under the condition Pz: the theory has comm_monoid (zcm ?n) and
  group (zq ?n) under it alone, so that km (zcm 3) goes into the table with the companion
  comm_monoid (zcm 3) kept beside it, and km (group.monoid (zq 3)) with group (zq 3); kz's item
  km (tw \<S>) is moved onto the first at zs.  Under a premise, with the forward-use rules,
  km (zcm 3) is complete at the limit 0.  The forward-use rules that the companion asks
  act: rcm (zcm 3), rg (zq 3), and rbg (zq 3) under the predicate concept at the type of
  groups.  fmp under monoid, at the companion's item on the view under a premise, stores
  Pz 7 ==> pt (pw (group.monoid (zq 3))) and not its instance under group (zq 3);
  concept_fact leaves Pz 7.\<close>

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
    and fm: "monoid M \<Longrightarrow> rm M"
    and fcm: "comm_monoid M \<Longrightarrow> rcm M"
    and fkm: "km M \<Longrightarrow> rkm M"
    and fg: "Items_Base.group G \<Longrightarrow> rg G"
    and fb: "concept (M :: 'a monoid) \<Longrightarrow> rb M"
    and fbg: "concept (G :: 'a group) \<Longrightarrow> rbg G"
    and fmp: "monoid M \<Longrightarrow> pt (pw M)"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms tzs}))\<close>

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
    val _ = check "concept_fact leaves Pz 7"
      (eq_list (eq_list (op aconv)) (conditions, [[IT.prop ctxt "Pz 7"]]));
    val _ = finish ();
  \<close>
  show True ..
qed

declare fmp [concept_extraction del]

end
