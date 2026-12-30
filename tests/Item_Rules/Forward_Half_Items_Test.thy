(*The extra items from an introduction rule about an arbitrary structure (31.1, 31.2).*)
theory Forward_Half_Items_Test
  imports Items_Base
begin

concept 'a domain = "'a cring" + assumes one_in: "one \<in> carrier"
axiomatization units :: "'a monoid \<Rightarrow> 'a group"
concept 'a ufield = "'a field" + assumes uc: "comm_group (units (ring.monoid \<S>))"

axiomatization where
  fdu: "domain R \<Longrightarrow> finite (monoid.carrier (ring.monoid R)) \<Longrightarrow> ufield R"

section \<open>The extra items at the fact of an activation (31.1, 31.2)\<close>

text \<open>The selector Simpset rewrites ring.monoid Zr to Zm.
  The item comm_group (units (ring.monoid ?S)) of ufield's list is moved, so it is stored;
  with the fact domain Zr it stores ufield Zr \<Longrightarrow> comm_group (units Zm), by which the goal is
  proved.  On the variable R the fast step passes the item over: nothing is made.  Backward use
  alone does not prove comm_group (units Zm) (31.1)\<close>

declare fdu [concept_intro]

axiomatization Zr :: "int ring" and Zm :: "int monoid"
  where zm: "ring.monoid Zr = Zm"

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms zm}))\<close>

lemma
  fixes R :: "int ring"
  shows True
proof -
  ML_val \<open>
    val ctxt0 = \<^context>;
    val {check, finish, ...} = IT.checker \<^theory> "forward_half_items_test.out";
    val goal = "comm_group (units Zm)";
    val big = IT.assumed ["domain Zr"] ctxt0;
    val _ = check "fdu on Zr: the moved item is stored under ufield Zr"
      (IT.has_rule big goal "ufield Zr \<Longrightarrow> comm_group (units Zm)");
    val _ = check "fdu on Zr: ufield Zr is neither stored nor a context fact"
      (not (IT.has big "ufield Zr") andalso
        null (IT.given big \<^const_name>\<open>ufield\<close>) andalso
        null (IT.facts true big \<^const_name>\<open>ufield\<close>));
    val _ = check "fdu on Zr: the moved item is proved" (IT.proves big ("finite (monoid.carrier (ring.monoid Zr)) \<Longrightarrow> " ^ goal));
    val var = IT.assumed ["domain R"] ctxt0;
    (*the entries that conclude the goal, with premises or without*)
    fun concluding ctxt goal =
      IT.rules_for ctxt goal |> filter (fn r =>
        Logic.strip_imp_concl r aconv Concept_Reasoner.canonical (IT.prop ctxt goal));
    val _ = check "fdu on R: nothing stored, with premises or without"
      (null (concluding var "comm_group (units (ring.monoid R))") andalso
        null (concluding var "ufield R"));
    val _ = check "fdu on R: comm_group (units (ring.monoid R)) proved backward"
      (IT.proves var
        "finite (monoid.carrier (ring.monoid R)) \<Longrightarrow> comm_group (units (ring.monoid R))");
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>Rules fetched at an item of the activation list (31.4)\<close>

concept 'a domain_holder = d: "'a domain"

axiomatization W :: "int domain_holder" and Wm :: "int monoid"
  where wm: "ring.monoid (domain_holder.d W) = Wm"

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms wm}))\<close>

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_half_item_fetch.out";
  val ctxt = IT.assumed ["domain_holder W"] \<^context>;
  val _ = check "the domain item is not stored"
    (not (IT.has ctxt "domain (domain_holder.d W)"));
  val _ = check "fdu is fetched at that item and stores the moved item"
    (IT.has_rule ctxt "comm_group (units Wm)"
      "ufield (domain_holder.d W) \<Longrightarrow> comm_group (units Wm)");
  val _ = finish ();
\<close>

section \<open>The theorem of a passed item on a moved premise (31.4)\<close>

concept 'a outer_holder = h: "'a domain_holder"

axiomatization Outer :: "int outer_holder"
  where outer_h: "outer_holder.h Outer = W"
    and domain_ufield: "domain (R :: int ring) \<Longrightarrow> ufield R"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms outer_h}))\<close>

declare domain_ufield [concept_intro]

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_half_passed_item_proof.out";
  val ctxt = IT.assumed ["outer_holder Outer"] \<^context>;
  val goal = "comm_group (units Wm)";
  val _ = check "the moved premise is stored and the nested item is passed over"
    (IT.has ctxt "domain_holder W" andalso not (IT.has ctxt "domain (domain_holder.d W)"));
  val _ = check "the extra item is proved from the outer assumption without premises"
    (IT.entries_for ctxt goal |> exists (fn {rule, ...} =>
      Thm.no_prems rule andalso Thm.concl_of rule aconv IT.prop ctxt goal andalso
        member (op aconv) (Thm.hyps_of rule) (IT.prop ctxt "outer_holder Outer")));
  val _ = check "the extra item is a context fact with its theorem"
    (let
      val facts = IT.given ctxt \<^const_name>\<open>comm_group\<close>;
      val p = IT.prop ctxt goal;
    in
      exists (fn (q, prove) => q aconv p andalso Thm.prop_of (prove ()) aconv p) facts
    end);
  val _ = check "the conclusion of the forward rule is not stored"
    (not (IT.has ctxt "ufield (domain_holder.d W)"));
  val _ = finish ();
\<close>

declare domain_ufield [concept_intro del]

section \<open>Rules fetched at a relation fact (31.3)\<close>

axiomatization qr :: "'a ring \<Rightarrow> bool"
  where qr_ufield: "qr R \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> ufield R"

declare fdu [concept_intro del]
declare qr_ufield [concept_extraction]

axiomatization where qr_zr: "qr Zr"

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_half_relation_fetch.out";
  val ctxt0 = \<^context>;
  val goal = "comm_group (units Zm)";
  val ([qr], assumed) = Assumption.add_assumes [\<^cprop>\<open>qr Zr\<close>] ctxt0;
  val ctxt = Concept_Reasoner.extract_concepts [qr] assumed;
  val _ = check "the relation fetches the rule and the moved item is stored"
    (IT.has_rule ctxt goal "ufield Zr \<Longrightarrow> comm_group (units Zm)");
  val _ = check "an item marked by the rule of the ancestor cring is stored under cring Zr"
    (IT.has_rule ctxt "Items_Base.comm_monoid Zm" "Items_Base.cring Zr \<Longrightarrow> Items_Base.comm_monoid Zm");
  val _ = check "it is proved through the rule"
    (IT.proves ctxt "comm_group (ring.add Zr) \<Longrightarrow> Items_Base.comm_monoid Zm");
  val _ = check "a fact on the owner alone does not store the moved item"
    (not (IT.has_rule (IT.assumed ["ring Zr"] ctxt0) goal
      "ufield Zr \<Longrightarrow> comm_group (units Zm)"));
  (*in a theory, which keeps no relation fact, qr_ufield filled by qr Zr goes into the table
    (31.2), so that what is stored under ufield Zr serves*)
  val extract =
    Attrib.attribute_global \<^theory>
      (Attrib.check_src ctxt0 (Token.make_src ("extract_concepts", Position.none) []));
  val tctxt =
    Proof_Context.init_global (#2 (Thm.theory_attributes [extract] @{thm qr_zr} \<^theory>));
  val premised = "comm_group (ring.add Zr) \<Longrightarrow> " ^ goal;
  val _ = check "in a theory: the product and the moved item stored, the item proved"
    (IT.has_rule tctxt "ufield Zr" "comm_group (ring.add Zr) \<Longrightarrow> ufield Zr" andalso
      IT.has_rule tctxt goal "ufield Zr \<Longrightarrow> comm_group (units Zm)" andalso
      IT.proves tctxt premised);
  val _ = check "in a theory without the declaration: the item not proved"
    (not (IT.proves ctxt0 premised));
  val _ = finish ();
\<close>

section \<open>A typed premise of the predicate concept (31.4)\<close>

axiomatization mark_group :: "'a monoid \<Rightarrow> 'a group"
axiomatization Marked :: "int group"
  and qm :: "int monoid \<Rightarrow> bool"
  where mark_zm: "mark_group Zm = Marked"

concept 'a rich = "'a monoid" + assumes marked: "Items_Base.group (mark_group \<S>)"

axiomatization where rich_intro: "concept (M :: int monoid) \<Longrightarrow> qm M \<Longrightarrow> rich M"

declare rich_intro [concept_intro]
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms mark_zm}))\<close>

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_half_typed_concept.out";
  val ctxt = IT.assumed ["domain Zr"] \<^context>;
  val _ = check "the typed concept premise reads a major-parent view of Zr"
    (IT.has_rule ctxt "Items_Base.group Marked"
      "rich Zm \<Longrightarrow> Items_Base.group Marked");
  (*that the rule is used once is counted in the world of rich_w below*)
  val _ = check "one entry, its premise in the form rich Zm"
    (IT.rules_for ctxt "Items_Base.group Marked" =
      [Concept_Reasoner.canonical (IT.prop ctxt "rich Zm \<Longrightarrow> Items_Base.group Marked")]);
  val _ = finish ();
\<close>

text \<open>On the variable R the item of rich is a new monoid each time, which rich_intro reads again
  on the view group.monoid: a loop.  The step from the fact to the predicate concept on the view
  is a step of the chain, so the detection stops the loop after one round, as for hd (31.5).  It
  does so at the item group (mark_group M) of rich, for ring.monoid R and for
  group.monoid (ring.add R) as M: 2 places.  At the item after it,
  monoid (group.monoid (mark_group M)), the item before is on the path (31.4), so the name of the
  predicate concept is not fetched again; else there would be 4.\<close>

lemma
  fixes R :: "int ring"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_half_typed_loop.out";
    val (_, warnings) = IT.warned (IT.assumed ["domain R"])
      (Config.put Concept_Reasoner.extraction_trace true \<^context>);
    val _ = List.app note warnings;
    val _ = check "the limit does not stop it"
      (not (exists (String.isSubstring "at its limit") warnings));
    val _ = check "the loop through rich_intro is stopped after one round"
      (exists (fn w =>
        String.isSubstring "stopped loops of rules after one round, at 2 places" w andalso
        String.isSubstring "by rich_intro:" w andalso
        String.isSubstring "by the definition of \"rich\":" w) warnings);
    val _ = check "no term has mark_group twice"
      (not (exists (String.isSubstring "mark_group (mark_group") warnings));
    val _ = finish ();
  \<close>
  show True ..
qed

declare rich_intro [concept_intro del]

text \<open>The count: every use of the rule forms the same item, moved onto an instance, so the
  further work of the item waits for the limit, which sees every item formed before it.\<close>

axiomatization mark_w :: "int monoid \<Rightarrow> int group"
axiomatization where mw: "mark_w Zm = Items_Base.units Zm"

concept 'a rich_w = "'a monoid" + assumes rw: "Items_Base.group (mark_w Zm)"

axiomatization where rich_w_intro: "concept (M :: int monoid) \<Longrightarrow> rich_w M"

axiomatization Zf :: "nat \<Rightarrow> int ring" and Zfm :: "nat \<Rightarrow> int monoid"
  where zfm: "ring.monoid (Zf n) = Zfm n"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms mw zfm}))\<close>

declare rich_w_intro [concept_intro]

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_half_used_once.out";
  val ctxt0 = Config.put Concept_Reasoner.extraction_trace true \<^context>;
  fun further_refused n =
    exists (String.isSubstring "without its further work: Items_Base.group (Items_Base.units Zm)")
      (#2 (IT.warned (IT.assumed_at_limit n ctxt0) "domain Zr"));
  (*read on ring.monoid Zr and again at the item on Zm as two uses, the rule would form the
    item group (mark_w Zm) once more, one more count: limit 8*)
  val _ = check "the further work of the item begins at limit 7: the rule is used once on rich_w Zm"
    (further_refused 6 andalso not (further_refused 7));
  val opened = IT.assumed ["\<forall>n. domain (Zf n)"] \<^context>;
  val _ = check "on a fact with a schematic variable the product is brought to its form"
    (IT.has opened "Items_Base.group (Items_Base.units Zm)");
  val _ = finish ();
\<close>

declare rich_w_intro [concept_intro del]

section \<open>The relation route takes apart a conditioned instance (31.2)\<close>

axiomatization P :: "nat \<Rightarrow> bool"

concept_instance zr: "int ring"
  where carrier = "UNIV" (transparent) mult = "(*)" (transparent) one = "1" (transparent)
    add.mult = "(+)" (transparent) add.one = "0" (transparent) add.inv = "uminus" (transparent)
  if p: "P n" for n :: nat
  sorry

axiomatization witness :: "nat \<Rightarrow> int group"
  where p_group: "P n \<Longrightarrow> Items_Base.group (witness n)"

declare p_group [concept_extraction]

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_half_relation_instance.out";
  val ctxt0 = \<^context>;
  val ctxt = IT.assumed ["qr (zr 0)"] ctxt0;
  val _ = check "the instance condition is taken apart under ufield"
    (IT.has_rule ctxt "Items_Base.group (witness 0)"
      "ufield (zr 0) \<Longrightarrow> Items_Base.group (witness 0)");
  val _ = check "ufield is not stored" (not (IT.has ctxt "ufield (zr 0)"));
  val _ = finish ();
\<close>

section \<open>A relation on a term that the selector Simpset rewrites (31.3)\<close>

text \<open>The relation is never formed: what the row gives is known by its form ufield Zr.\<close>

axiomatization Zr' :: "int ring" where zr': "Zr' = Zr"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms zr'}))\<close>

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_half_relation_rewritten.out";
  val ctxt = IT.assumed ["qr Zr'"] \<^context>;
  val goal = "comm_group (units Zm)";
  val _ = check "the moved item is stored under the form ufield Zr, not under ufield Zr'"
    (IT.has_rule ctxt goal ("ufield Zr \<Longrightarrow> " ^ goal) andalso
      not (IT.has_rule ctxt goal ("ufield Zr' \<Longrightarrow> " ^ goal)));
  val _ = finish ();
\<close>

text \<open>Counted: qr Zr' and qr Zr read the rows of qr on one form each, so the second relation
  uses no rule again; the extraction rule p_group at P 0, after them, is refused at the same
  limits as after qr Zr twice.  P 0 is a node below, which pq_p gives of Pq 0, the third part:
  at a part of the fact itself its rules would begin whatever the limit.\<close>

concept 'a ru = "'a ring" + assumes ru_i: "Items_Base.group (mark_w Zm)"

axiomatization Pq :: "nat \<Rightarrow> bool"
  where qr_ru: "qr R \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> ru R"
    and pq_p: "Pq n \<Longrightarrow> P n"

declare qr_ru [concept_extraction] and pq_p [concept_extraction]

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_half_relation_counted.out";
  val ctxt0 = Config.put Concept_Reasoner.extraction_trace true \<^context>;
  fun refused fact n =
    exists (String.isSubstring "not taken further: P 0")
      (#2 (IT.warned (IT.assumed_at_limit n ctxt0) fact));
  val limits = 0 upto 20;
  val _ = check "after qr Zr' and qr Zr, P 0 is refused exactly where after qr Zr twice"
    (forall (fn n =>
        refused "qr Zr' \<and> qr Zr \<and> Pq 0" n = refused "qr Zr \<and> qr Zr \<and> Pq 0" n) limits andalso
      exists (refused "qr Zr \<and> qr Zr \<and> Pq 0") limits andalso
      exists (not o refused "qr Zr \<and> qr Zr \<and> Pq 0") limits);
  val _ = finish ();
\<close>

declare qr_ru [concept_extraction del] and pq_p [concept_extraction del]

section \<open>A second rule fetched at the conclusion of the first (31.4)\<close>

axiomatization guard :: "'a ring \<Rightarrow> bool" and side :: "'a ring \<Rightarrow> bool"
  where domain_field: "domain R \<Longrightarrow> guard R \<Longrightarrow> field R"
    and field_ufield: "field R \<Longrightarrow> side R \<Longrightarrow> ufield R"

declare qr_ufield [concept_extraction del]
declare domain_field [concept_intro] and field_ufield [concept_intro]

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_half_chain.out";
  val ctxt = IT.assumed ["domain Zr"] \<^context>;
  val _ = check "the second rule stores the moved item"
    (IT.has_rule ctxt "comm_group (units Zm)"
      "ufield Zr \<Longrightarrow> comm_group (units Zm)");
  val _ = check "neither conclusion is stored"
    (not (IT.has ctxt "field Zr") andalso not (IT.has ctxt "ufield Zr"));
  val _ = finish ();
\<close>

declare domain_field [concept_intro del] and field_ufield [concept_intro del]

section \<open>A loop through an item of the activation list (13.6, 31.5)\<close>

axiomatization derived :: "'a group \<Rightarrow> 'a group" and enabled :: "'a group \<Rightarrow> bool"

concept 'a has_derived = "'a group" + assumes derived_group: "Items_Base.group (derived \<S>)"

axiomatization where
  hd: "Items_Base.group G \<Longrightarrow> enabled G \<Longrightarrow> has_derived G"

declare hd [concept_intro]

lemma
  fixes G :: "int group"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_half_loop.out";
    val (_, warnings) = IT.warned (IT.assumed ["Items_Base.group G"])
      (Config.put Concept_Reasoner.extraction_trace true \<^context>);
    val _ = List.app note warnings;
    val _ = check "the loop is stopped after one round"
      (exists (String.isSubstring "stopped a loop of rules after one round") warnings);
    val _ = check "the round names the rule and the concept definition"
      (exists (fn msg => String.isSubstring "by hd:" msg andalso
        String.isSubstring "by the definition of \"has_derived\":" msg) warnings);
    val _ = check "the limit did not stop this loop"
      (not (exists (String.isSubstring "at its limit") warnings));
    (*the name skip is by path: on the path of comm_group (derived G), hd is fetched on
      derived G again and stopped there too.  group G is the left conjunct: the other order
      gives one report under either kind of skip*)
    val (_, both) = IT.warned (IT.assumed ["Items_Base.group G \<and> comm_group (derived G)"])
      (Config.put Concept_Reasoner.extraction_trace true \<^context>);
    val _ = List.app note both;
    val _ = check "on a second path hd is fetched again on derived G"
      (exists (fn w => String.isSubstring "at 2 places" w andalso
        String.isSubstring "by hd: has_derived (derived G)" w) both);
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>A selector rewrite interrupts detection but not repeat counting (31.5)\<close>

axiomatization step_group :: "'a group \<Rightarrow> 'a group" and Zg_step :: "int group"
axiomatization where derived_step: "derived G = step_group G"

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_half_rewritten_loop.out";
  val ctxt = Context.proof_map
    (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms derived_step})) \<^context>;
  val (result, warnings) = IT.warned (IT.assumed_at_limit 4 ctxt) "Items_Base.group Zg_step";
  val _ = check "the shared limit stops the rewritten recursion"
    (not (null (#stopped (Concept_Reasoner.destruction_state result))) andalso
      not (exists (String.isSubstring "stopped a loop of rules") warnings));
  val _ = finish ();
\<close>

section \<open>An entailment that makes a loop with a definition (13.1, 13.6, 15.3, 30, 31.5)\<close>

text \<open>hd_all has no premise but group G: it is an entailment that the user registers (30), and
  the definition of has_derived gives group (derived G) back.  group G, handed over by
  extract_concepts, which warns as a command does: hd_all gives has_derived G, whose item
  group (derived G) the fast step passes over; at it hd_all would begin the round again, and the
  detection withholds it before the limit is reached.  So group G is stored and nothing of the
  round, and the one warning, with the trace on, is the report.  The same at the theory on a
  constant; on a variable of the fact nothing is activated (31.4).  The search proves the facts
  of the rounds backward: has_derived G and group (derived (derived G)); has_derived (derived G),
  which needs the round once; has_derived (derived (derived (derived G))), two rounds further.\<close>

axiomatization where hd_all: "Items_Base.group G \<Longrightarrow> has_derived G"

declare hd [concept_intro del]
declare hd_all [concept_intro]

axiomatization G0 :: "int group" where g0: "Items_Base.group G0"

ML \<open>
  val {check = check_stop, note = note_stop, finish = finish_stop} =
    IT.checker \<^theory> "forward_half_entailment_stop.out";
  (*the warning of the loop on group g*)
  fun loop_report g =
    cat_lines
     ["concept extraction stopped a loop of rules after one round: repeated, the round below \
      \would make larger and larger facts without end",
      "  fact: Items_Base.group " ^ g,
      "  the round:",
      "    Items_Base.group " ^ g,
      "    by hd_all: has_derived " ^ g,
      "    by the definition of \"has_derived\": Items_Base.group (derived " ^ g ^ ")",
      "  in general: \"Items_Base.group ?G\" becomes \"Items_Base.group (derived ?G)\""];
  (*those of the facts of the first rounds on g that the table has*)
  fun stored_rounds ctxt g =
    filter (IT.has ctxt)
      ["Items_Base.group " ^ g, "has_derived " ^ g, "Items_Base.group (derived " ^ g ^ ")",
       "has_derived (derived " ^ g ^ ")", "Items_Base.group (derived (derived " ^ g ^ "))"];
  (*a proposition with something of the round*)
  val of_round = Term.exists_Const (fn (c, _) =>
    member (op =) [\<^const_name>\<open>derived\<close>, \<^const_name>\<open>has_derived\<close>] c);
  (*facts of the first two rounds, and two rounds further*)
  fun round_goals g =
    ["has_derived " ^ g, "Items_Base.group (derived (derived " ^ g ^ "))",
     "has_derived (derived " ^ g ^ ")", "has_derived (derived (derived (derived " ^ g ^ ")))"];
\<close>

lemma
  fixes G :: "int group"
  shows True
proof -
  ML_val \<open>
    val ctxt0 = \<^context>;
    val _ = check_stop "hd_all is no rule that the search reads: an entailment"
      (not (exists (fn {rule, ...} =>
          Concept_Reasoner.rule_prop rule aconv Concept_Reasoner.rule_prop @{thm hd_all})
        (Concept_Reasoner.arbitrary_structure_rules ctxt0)));
    val ([th], assumed) = Assumption.add_assumes [\<^cprop>\<open>Items_Base.group G\<close>] ctxt0;
    val (ctxt, warnings) =
      IT.warned (Concept_Reasoner.extract_concepts [th])
        (Config.put Concept_Reasoner.extraction_trace true assumed);
    val _ = List.app note_stop warnings;
    val stored = stored_rounds ctxt "G";
    val _ = note_stop ("in a proof, stored: " ^ commas stored);
    val _ = check_stop "in a proof: the report of the loop, no limit line, no line of the trace"
      (warnings = [loop_report "G"]);
    val _ = check_stop "in a proof: group G is stored, nothing of the round"
      (stored = ["Items_Base.group G"] andalso
        not (exists of_round (#entries (Concept_Reasoner.contextual_contents ctxt))));
    val _ = check_stop "in a proof: the facts of the rounds are proved from group G"
      (forall (IT.proves ctxt) (round_goals "G") andalso
        not (exists (IT.proves ctxt0) (round_goals "G")));
  \<close>
  show True ..
qed

ML_val \<open>
  val base = \<^theory>;
  fun extract thy =
    #2 (Thm.theory_attributes
      (map (Attrib.attribute_global thy) @{attributes [extract_concepts]}) @{thm g0} thy);
  val (thy, warnings) = IT.warned extract base;
  val ctxt = Proof_Context.init_global thy;
  val _ = List.app note_stop warnings;
  val stored = stored_rounds ctxt "G0";
  val _ = note_stop ("at the theory, stored: " ^ commas stored);
  val _ = check_stop "at the theory: the report of the loop, and no limit line"
    (warnings = [loop_report "G0"]);
  val _ = check_stop "at the theory: group G0 is stored, nothing of the round"
    (stored = ["Items_Base.group G0"] andalso
      not (exists of_round
        (subtract (op aconv) (Concept_Reasoner.theory_propositions base)
          (Concept_Reasoner.theory_propositions thy))));
  val _ = check_stop "at the theory: the facts of the rounds are proved"
    (forall (IT.proves ctxt) (round_goals "G0"));
  val _ = finish_stop ();
\<close>

section \<open>A repeated batch refused at the limit (31.5)\<close>

text \<open>The item leads to the same fixed group every time, so the repeated rule does
  not make the facts grow.  The limit, not the loop detector, refuses the second batch.\<close>

axiomatization Anchor :: "int group"
concept 'a has_fixed = "'a group" + assumes anchor_group: "Items_Base.group Anchor"

axiomatization where
  hf: "Items_Base.group G \<Longrightarrow> enabled G \<Longrightarrow> has_fixed G"

declare hd_all [concept_intro del]
declare hf [concept_intro]

lemma
  fixes G :: "int group"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_half_stopped_batch.out";
    val ctxt0 = Config.put Concept_Reasoner.extraction_trace true \<^context>;
    val anchor = "Items_Base.group Anchor \<Longrightarrow> Items_Base.group Anchor";
    val seeded = IT.assumed_at_limit 100 ctxt0 anchor;
    val (ctxt, warnings) = IT.warned (IT.assumed_at_limit 1 seeded) "Items_Base.group G";
    val _ = List.app note warnings;
    val {stopped, ...} = Concept_Reasoner.destruction_state ctxt;
    val place = IT.prop ctxt "Items_Base.group Anchor \<Longrightarrow> Items_Base.group Anchor";
    val _ = check "the batch is stopped at the fixed group, not at its parent"
      (exists (fn (key, _) => key aconv Concept_Reasoner.canonical place) stopped);
    val _ = check "the trace names the place where the batch stopped"
      (exists (String.isSubstring "not taken further: Items_Base.group Anchor") warnings);
    val (continued, later) = IT.warned (IT.assumed_at_limit 100 ctxt) anchor;
    val _ = List.app note later;
    val _ = check "meeting the stopped place takes up its piece"
      (exists (String.isSubstring "continued 1 piece of work") later andalso
        null (#stopped (Concept_Reasoner.destruction_state continued)));
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>A normal batch continues matching work saved in the theory (31.5)\<close>

axiomatization Saved :: "int group" where saved_group: "Items_Base.group Saved"

declare [[concept_extraction_limit = 1]]
declare saved_group [extract_concepts]
declare [[concept_extraction_limit = 100]]

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "forward_half_saved_batch.out";
  val ctxt0 = Config.put Concept_Reasoner.extraction_trace true \<^context>;
  val place = Concept_Reasoner.canonical
    (IT.prop ctxt0 "Items_Base.group Anchor \<Longrightarrow> Items_Base.group Anchor");
  fun is_batch (kind, key) = kind = 3 andalso key aconv place;
  val {pieces, begun} = Concept_Reasoner.stored_work \<^theory>;
  val _ = check "the theory saves the batch at the fixed group"
    (exists (fn {kind, key, ...} => is_batch (kind, key)) pieces andalso
      not (exists is_batch begun));
  val (ctxt, warnings) = IT.warned (IT.assumed_at_limit 1 ctxt0)
    "enabled Saved \<Longrightarrow> has_fixed Saved";
  val _ = List.app note warnings;
  val _ = check "the first use of the batch replaces the saved work at the limit"
    (exists is_batch (Concept_Reasoner.taken_pieces ctxt) andalso
      not (exists (fn (key, _) => key aconv place)
        (#stopped (Concept_Reasoner.destruction_state ctxt))) andalso
      exists (String.isSubstring "while taking the fact apart") warnings);
  val _ = finish ();
\<close>

section \<open>A rule restricted by type or by sort is used only where it matches (31.4)\<close>

concept 'a tfield = "'a ring" + assumes tu: "comm_group (units (ring.monoid \<S>))"

axiomatization tq :: "'a ring \<Rightarrow> bool"
  and Zn :: "nat ring" and Znm :: "nat monoid" and Zb :: "bool ring" and Zbm :: "bool monoid"

axiomatization where znm: "ring.monoid Zn = Znm" and zbm: "ring.monoid Zb = Zbm"
  and t_int: "domain (R :: int ring) \<Longrightarrow> tq R \<Longrightarrow> tfield R"

axiomatization where t_zero: "domain (R :: 'a::zero ring) \<Longrightarrow> tq R \<Longrightarrow> tfield R"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms znm zbm}))\<close>

declare t_int [concept_intro]

ML \<open>
  val {check = check_typed, finish = finish_typed, ...} =
    IT.checker \<^theory> "forward_half_type_sort.out";
  fun moved ctxt s m = IT.has_rule (IT.assumed ["domain " ^ s] ctxt)
    ("comm_group (units " ^ m ^ ")") ("tfield " ^ s ^ " \<Longrightarrow> comm_group (units " ^ m ^ ")");
  val _ = check_typed "a rule at int ring is used on an int ring" (moved \<^context> "Zr" "Zm");
  val _ = check_typed "a rule at int ring is not used on a nat ring" (not (moved \<^context> "Zn" "Znm"));
\<close>

declare t_int [concept_intro del] and t_zero [concept_intro]

ML_val \<open>
  val _ = check_typed "a rule at sort zero is used on a nat ring" (moved \<^context> "Zn" "Znm");
  val _ = check_typed "a rule at sort zero is not used on a bool ring" (not (moved \<^context> "Zb" "Zbm"));
  val _ = finish_typed ();
\<close>

declare t_zero [concept_intro del]

section \<open>Two concepts that give each other through rules stop by themselves (31.5)\<close>

text \<open>The second rule's conclusion is on the path already, so it is not used (check 2 of 31.4):
  neither the loop detection nor the limit is needed.\<close>

concept 'a ca = "'a ring" + assumes ca_u: "comm_group (units (ring.monoid \<S>))"
concept 'a cb = "'a ring" + assumes cb_u: "Items_Base.group (units (ring.monoid \<S>))"

axiomatization pab :: "'a ring \<Rightarrow> bool"
  where ab: "ca R \<Longrightarrow> pab R \<Longrightarrow> cb R" and ba: "cb R \<Longrightarrow> pab R \<Longrightarrow> ca R"

declare ab [concept_intro] and ba [concept_intro]

ML_val \<open>
  val {check, note, finish} = IT.checker \<^theory> "forward_half_mutual.out";
  val (ctxt, warnings) = IT.warned (IT.assumed ["ca Zr"]) \<^context>;
  val _ = List.app note warnings;
  val _ = check "the first rule stores the moved item of the other concept"
    (IT.has_rule ctxt "Items_Base.group (units Zm)" "cb Zr \<Longrightarrow> Items_Base.group (units Zm)");
  val _ = check "no loop warning and no limit warning"
    (not (exists (String.isSubstring "stopped a loop") warnings) andalso
      not (exists (String.isSubstring "at its limit") warnings));
  val _ = check "the second rule is not used on ca Zr, which the path gives"
    (not (IT.has_rule ctxt "comm_group (units Zm)" "ca Zr \<Longrightarrow> comm_group (units Zm)"));
  val _ = finish ();
\<close>

declare ab [concept_intro del] and ba [concept_intro del]

section \<open>A rule whose concept premises are all on views (31.3)\<close>

text \<open>Lp and Lpw have a row under the owner ring, facing ring ?S, and one under comm_group,
  their premise 1.  The item of wx is on no view or field, so it is formed wherever wx is
  activated.\<close>

axiomatization ExtraW :: "int group"
concept 'a wx = "'a ring" + assumes wx_e: "Items_Base.group ExtraW"

axiomatization pp :: "'a ring \<Rightarrow> bool"
axiomatization where
  Lp: "comm_group (ring.add R) \<Longrightarrow> monoid (ring.monoid R) \<Longrightarrow> pp R \<Longrightarrow> ufield R"
  and Lpw: "comm_group (ring.add R) \<Longrightarrow> monoid (ring.monoid R) \<Longrightarrow> pp R \<Longrightarrow> wx R"

declare Lp [concept_intro]

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_half_parts.out";
  val ctxt = IT.assumed ["domain Zr"] \<^context>;
  val _ = check "the owner row at domain Zr stores the moved item, as fdu does"
    (IT.has_rule ctxt "comm_group (units Zm)" "ufield Zr \<Longrightarrow> comm_group (units Zm)" andalso
      not (IT.has ctxt "ufield Zr"));
  val _ = finish ();
\<close>

declare Lp [concept_intro del] and Lpw [concept_intro]

lemma
  fixes R :: "int ring"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_half_parts_variable.out";
    val ctxt0 = \<^context>;
    val stored = "wx R \<Longrightarrow> Items_Base.group ExtraW";
    val parts = ["comm_group (ring.add R)", "monoid (ring.monoid R)", "pp R"];
    (*what the context stores, beside what the theory has: Lpw has walked the item rows of the
      concepts above (32.5)*)
    fun stored_here ctxt =
      subtract (op aconv) (IT.rules_for ctxt0 "Items_Base.group ExtraW")
        (IT.rules_for ctxt "Items_Base.group ExtraW");
    val v = IT.assumed parts ctxt0;
    val _ = check "the facts on views store the item on R, not wx R"
      (stored_here v = [Concept_Reasoner.canonical (IT.prop v stored)]
        andalso not (IT.has v "wx R"));
    val w = IT.assumed ("domain R" :: parts) ctxt0;
    val _ = check "domain R with the facts on views: the item once"
      (stored_here w = [Concept_Reasoner.canonical (IT.prop w stored)]);
    val later = IT.assumed ["wx R"] v;
    val _ = check "a later wx R is put and activated"
      (IT.has later "wx R" andalso IT.has later "Items_Base.group ExtraW");
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>An earlier item is on the path of a later one (31.4)\<close>

text \<open>At the item wx (wh.w U) of wh's list the path refuses Lpw, read under the owner ring.
  Lpw is read again under comm_group at the later item comm_group (ring.add (wh.w U)): there the
  earlier item, which gives wx (wh.w U), is on the path.  Were it not, Lpw would be used there:
  it would form the item group ExtraW once more, one more count, and store
  wx (wh.w U) ==> group ExtraW beside group ExtraW.\<close>

concept 'a wh = w: "'a wx"

lemma
  fixes U :: "int wh"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_half_earlier_item.out";
    val ctxt = IT.assumed ["wh U"] \<^context>;
    val goal = "Items_Base.group ExtraW";
    val _ = note ("the entries for group ExtraW: " ^
      commas (map (IT.show ctxt) (IT.rules_for ctxt goal)));
    val _ = check "the item group ExtraW is stored without premises" (IT.has ctxt goal);
    val _ = check "Lpw is not used at the later item comm_group (ring.add (wh.w U))"
      (not (IT.has_rule ctxt goal ("wx (wh.w U) \<Longrightarrow> " ^ goal)));
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>The same where a forward-use rule is left out at the earlier item (28): uq matches
  wx (wh.w U), which the table has.  The item is on the path all the same, so that the path
  refuses Lpw at the later item.\<close>

axiomatization qw :: "'a ring \<Rightarrow> bool" where uq: "ring R \<Longrightarrow> qw R"

declare uq [concept_extraction]

lemma
  fixes U :: "int wh"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_half_earlier_item_left_out.out";
    val ctxt0 = \<^context>;
    val goal = "Items_Base.group ExtraW";
    fun handed ctxt =
      let val ([th], assumed) = Assumption.add_assumes [\<^cprop>\<open>wh U\<close>] ctxt
      in Concept_Reasoner.extract_concepts [th] assumed end;
    fun uq_acts ctxt =
      is_some (Concept_Reasoner.lookup_fact ctxt (IT.prop ctxt "qw (wh.w U)"));
    val with_item = handed (IT.assumed ["wx (wh.w U)"] ctxt0);
    val _ = check "where the table does not have wx (wh.w U), uq acts at it"
      (uq_acts (handed ctxt0));
    val _ = check "where the table has wx (wh.w U), uq is left out at it"
      (not (uq_acts with_item));
    val _ = check "Lpw is not used at the later item comm_group (ring.add (wh.w U))"
      (not (IT.has_rule with_item goal ("wx (wh.w U) \<Longrightarrow> " ^ goal)));
    val _ = finish ();
  \<close>
  show True ..
qed

declare uq [concept_extraction del]

declare Lpw [concept_intro del]

section \<open>The place where no fact on the structure term was walked (31.2)\<close>

text \<open>Lq's one concept premise is on ring.add, no view of a major parent, so no fact on the
  structure term is walked.  There the place D s ==> D s is strengthened: its base fact and its
  companion go in, and the companion's list is activated although no other work is left.\<close>

axiomatization ExtraC :: "int group"
concept 'a wxc = "'a ring" + assumes wxc_e: "Items_Base.group ExtraC"

concept_instance zw: "int wxc"
  where carrier = "UNIV" (transparent) mult = "(*)" (transparent) one = "1" (transparent)
    add.mult = "(+)" (transparent) add.one = "0" (transparent) add.inv = "uminus" (transparent)
  sorry

axiomatization where Lq: "comm_group (ring.add R) \<Longrightarrow> pp R \<Longrightarrow> wx R"

declare Lq [concept_intro]

concept 'a rx = "'a ring" + tag :: 'a

lemma
  fixes F :: "int rx" and R :: "int ring"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_half_place.out";
    val ctxt0 = \<^context>;
    val view = IT.assumed ["comm_group (ring.add (rx.ring F))"] ctxt0;
    val _ = check "under a view of a major parent: the item, and concept F below the view"
      (IT.has_rule view "Items_Base.group ExtraW" "wx (rx.ring F) \<Longrightarrow> Items_Base.group ExtraW"
        andalso IT.has_rule view "concept F" "wx (rx.ring F) \<Longrightarrow> concept F"
        andalso not (IT.has view "wx (rx.ring F)"));
    val inst = IT.assumed ["comm_group (ring.add zw)"] ctxt0;
    val _ = check "on an instance: the companion, and the item of its list in the round after"
      (IT.has_rule inst "wxc zw" "wx zw \<Longrightarrow> wxc zw" andalso
        IT.has_rule inst "Items_Base.group ExtraC" "wx zw \<Longrightarrow> Items_Base.group ExtraC"
        andalso not (IT.has inst "wx zw"));
    val var = IT.assumed ["comm_group (ring.add R)"] ctxt0;
    val _ = check "on a variable: the item and nothing more"
      (IT.has_rule var "Items_Base.group ExtraW" "wx R \<Longrightarrow> Items_Base.group ExtraW" andalso
        null (IT.rules_for var "concept R") andalso null (IT.rules_for var "wx R"));
    val _ = finish ();
  \<close>
  show True ..
qed

declare Lq [concept_intro del]

section \<open>An item marked through another extra item (26, 31.2)\<close>

text \<open>On Zu the item of ufield's list on units (ring.monoid Zu) is moved to Uu, and the item of
  comm_group's list below it to UuM: the second is stored under the first.\<close>

axiomatization Zu :: "int ring" and Zum :: "int monoid" and Uu :: "int group" and UuM :: "int monoid"
axiomatization where zum: "ring.monoid Zu = Zum" and uu: "units Zum = Uu"
  and uum: "group.monoid Uu = UuM"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms zum uu uum}))\<close>

declare fdu [concept_intro]

ML_val \<open>
  val {check, finish, ...} = IT.checker \<^theory> "forward_half_stored_forms.out";
  val ctxt = IT.assumed ["domain Zu"] \<^context>;
  val _ = check "the extra item is stored under ufield Zu"
    (IT.has_rule ctxt "comm_group Uu" "ufield Zu \<Longrightarrow> comm_group Uu");
  val _ = check "the item marked through it is stored under comm_group Uu"
    (IT.has_rule ctxt "Items_Base.comm_monoid UuM" "comm_group Uu \<Longrightarrow> Items_Base.comm_monoid UuM");
  val _ = check "both are proved through fdu"
    (IT.proves ctxt "finite (monoid.carrier (ring.monoid Zu)) \<Longrightarrow> comm_group Uu" andalso
      IT.proves ctxt "finite (monoid.carrier (ring.monoid Zu)) \<Longrightarrow> Items_Base.comm_monoid UuM");
  val _ = finish ();
\<close>

declare fdu [concept_intro del]

section \<open>A goal gets no value from these rules (31.7 item 4)\<close>

axiomatization where fd_int: "domain (S :: int ring) \<Longrightarrow> Items_Base.field S"

declare fd_int [concept_intro]

lemma
  fixes R :: "int ring"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_half_no_values.out";
    val ctxt = IT.assumed ["domain R"] \<^context>;
    val _ = check "field R is proved, but field ?A gets no value R"
      (IT.proves ctxt "Items_Base.field R" andalso
        not (member (op =) (IT.instances ctxt "Items_Base.field ?A") "Items_Base.field R"));
    val _ = finish ();
  \<close>
  show True ..
qed

declare fd_int [concept_intro del]

section \<open>Nothing is activated on a variable of a fact declared in the theory (31.4)\<close>

text \<open>The item of wx is on no view or field of the structure, so it is formed wherever wx is
  activated.  On the relation route and on the route where premise 1 faces a fact on a view,
  the rule reaches wx R on the fact's own variable R: nothing is activated there.\<close>

axiomatization qx :: "'a ring \<Rightarrow> bool" and qy :: "'a ring \<Rightarrow> bool"
  where wx_rel: "qx R \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> wx R"
    and wx_part: "comm_group (ring.add R) \<Longrightarrow> qy R \<Longrightarrow> wx R"

axiomatization where qx_R: "qx (R :: int ring)"
  and cg_R: "comm_group (ring.add (R :: int ring))"

declare wx_rel [concept_extraction] and wx_part [concept_intro]

ML \<open>
  (*what the theory has before the facts on R: wx_part has walked the item rows of the concepts
    above (32.5)*)
  val before_R = IT.rules_for \<^context> "Items_Base.group ExtraW";
  fun new_on_R ctxt = subtract (op aconv) before_R (IT.rules_for ctxt "Items_Base.group ExtraW");
\<close>

declare qx_R [extract_concepts]

ML \<open>
  val {check = check_own, finish = finish_own, ...} =
    IT.checker \<^theory> "forward_half_own_variable.out";
  val stored_on_Zr = "wx Zr \<Longrightarrow> Items_Base.group ExtraW";
  val _ = check_own "on Zr in a proof both routes store the item"
    (IT.has_rule (IT.assumed ["qx Zr"] \<^context>) "Items_Base.group ExtraW" stored_on_Zr andalso
      IT.has_rule (IT.assumed ["comm_group (ring.add Zr)"] \<^context>) "Items_Base.group ExtraW"
        stored_on_Zr);
  val _ = check_own "the relation route activates nothing on the own variable"
    (null (new_on_R \<^context>));
\<close>

declare cg_R [extract_concepts]

ML_val \<open>
  val _ = check_own "the route of premise 1 on a view activates nothing on the own variable"
    (null (new_on_R \<^context>));
  val _ = finish_own ();
\<close>

declare wx_rel [concept_extraction del] and wx_part [concept_intro del]

section \<open>Deletion takes back the moved item in the theory (31.6)\<close>

axiomatization where at_Zr: "domain Zr"

declare fdu [concept_intro]
declare at_Zr [extract_concepts]

ML \<open>
  val {check = check_source, finish = finish_source, ...} =
    IT.checker \<^theory> "forward_half_source.out";
  val moved_goal = "comm_group (units Zm)";
  val moved_rule = "ufield Zr \<Longrightarrow> comm_group (units Zm)";
  val _ = check_source "the declaration stores the moved item"
    (IT.has_rule \<^context> moved_goal moved_rule);
  val _ = check_source "the stored item records fdu as its source"
    (case Concept_Reasoner.entry_sources \<^theory>
        (Concept_Reasoner.canonical (IT.prop \<^context> moved_rule)) of
      SOME {rules, given, ...} =>
        not given andalso member (op aconv) rules (Concept_Reasoner.rule_prop @{thm fdu})
    | NONE => false);
\<close>

declare fdu [concept_intro del]

ML_val \<open>
  val _ = check_source "deleting fdu removes the moved item"
    (not (IT.has_rule \<^context> moved_goal moved_rule));
  val _ = check_source "deleting fdu keeps the fact that reached it"
    (IT.has \<^context> "domain Zr");
  val _ = finish_source ();
\<close>

section \<open>Deletion with two sources (31.6)\<close>

text \<open>fdu and Lp store the same item on Zs, moved onto the instance ci, whose companion cg2 ci
  strengthening puts in its place.  The work below it, the supplementary activation of cg2 ci, is
  given.  Each deletion takes back only its own source.\<close>

axiomatization ExtraG :: "int group"
concept 'a cg2 = "'a comm_group" + assumes cg2_e: "Items_Base.group ExtraG"

concept_instance ci: "int cg2"
  where carrier = "UNIV" (transparent) mult = "(+)" (transparent) one = "0" (transparent) inv = "uminus" (transparent)
  sorry

axiomatization Zs :: "int ring" and Zt :: "int ring" and Zsm :: "int monoid"

axiomatization where zsm: "ring.monoid Zs = Zsm" and ztm: "ring.monoid Zt = Zsm"
  and ug: "units Zsm = ci" and at_Zs: "domain Zs" and at_Zt: "domain Zt"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms zsm ztm ug}))\<close>

declare fdu [concept_intro] and Lp [concept_extraction]
declare at_Zs [extract_concepts]

ML \<open>
  val {check = check_two, finish = finish_two, ...} =
    IT.checker \<^theory> "forward_half_two_sources.out";
  val extra = "ufield Zs \<Longrightarrow> cg2 ci";
  val below = "ufield Zs \<Longrightarrow> Items_Base.group ExtraG";
  fun sources ctxt s =
    Concept_Reasoner.entry_sources (Proof_Context.theory_of ctxt)
      (Concept_Reasoner.canonical (IT.prop ctxt s));
  fun from_rules ctxt s ths =
    (case sources ctxt s of
      SOME {rules, given, ...} =>
        not given andalso length rules = length ths andalso
          forall (fn th => member (op aconv) rules (Concept_Reasoner.rule_prop th)) ths
    | NONE => false);
  fun given ctxt s = (case sources ctxt s of SOME {given, ...} => given | NONE => false);
  val _ = check_two "the item has both rules as its sources"
    (from_rules \<^context> extra [@{thm fdu}, @{thm Lp}]);
  val _ = check_two "the work below the item is given"
    (IT.has_rule \<^context> "Items_Base.group ExtraG" below andalso given \<^context> below);
\<close>

declare fdu [concept_intro del]

ML_val \<open>
  val _ = check_two "deleting fdu keeps the item, with Lp as its source"
    (from_rules \<^context> extra [@{thm Lp}]);
\<close>

declare Lp [concept_extraction del]

ML_val \<open>
  val _ = check_two "deleting Lp too takes the item back"
    (not (IT.has_rule \<^context> "cg2 ci" extra) andalso is_none (sources \<^context> extra));
  val _ = check_two "the work below the item stays"
    (IT.has_rule \<^context> "Items_Base.group ExtraG" below);
\<close>

declare at_Zt [extract_concepts]

ML_val \<open>
  val _ = check_two "a declaration after the deletions stores nothing of the rules"
    (not (IT.has_rule \<^context> "cg2 ci" "ufield Zt \<Longrightarrow> cg2 ci"));
  val _ = finish_two ();
\<close>

declare hf [concept_intro del]

section \<open>The estimate of an activation and the limit (31.5)\<close>

text \<open>h5 on group G stores the five items of hf5; the last, group A5, fetches h5 again, a
  batch with a repeat at the place group A5 \<Longrightarrow> group A5 (size 7, the fact group G size 3).  There
  the count is 1, group G itself; the four items formed before are not counted yet, and the five
  items of the activation wait in the estimate: the batch begins where 1 + 5 is below the limit,
  at 7.  Without the estimate it would begin at 4, with the four items counted twice at 11.\<close>

axiomatization B1 :: "int monoid" and B2 :: "int monoid" and B3 :: "int monoid"
  and B4 :: "int monoid" and A5 :: "int group" and A6 :: "int group"

concept 'a hf5 = "'a group" +
  assumes b1: "Items_Base.comm_monoid B1" and b2: "Items_Base.comm_monoid B2"
    and b3: "Items_Base.comm_monoid B3" and b4: "Items_Base.comm_monoid B4"
    and a5: "Items_Base.group A5"

axiomatization where h5: "Items_Base.group G \<Longrightarrow> enabled G \<Longrightarrow> hf5 G"

declare h5 [concept_intro]

lemma
  fixes G :: "int group"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_half_estimate.out";
    val ctxt0 = Config.put Concept_Reasoner.extraction_trace true \<^context>;
    fun refused n =
      exists (String.isSubstring "not taken further: Items_Base.group A5")
        (#2 (IT.warned (IT.assumed_at_limit n ctxt0) "Items_Base.group G"));
    val _ = check "the batch at the last item is refused at limit 6" (refused 6);
    val _ = check "the batch at the last item begins at limit 7" (not (refused 7));
    val _ = finish ();
  \<close>
  show True ..
qed

declare h5 [concept_intro del]

section \<open>Two stopped batches, each continued at its place (31.5)\<close>

text \<open>hf6 has two items that fetch h6 again, group E5 and group E6: at limit 1 both batches
  are refused, two pieces, both named under group G.  Another fact that meets group G continues
  each at its place, where h6 gives hf6 on that group, whose item comm_monoid (b6 X) the selector
  Simpset moves to comm_monoid B5 on E5 and to comm_monoid B6 on E6.  h6 is on the test's own type
  t6 and has no other premise, so the proof stores these items without premises; the theory,
  whose late pass walks the item rows of hf6 (32.5), has them only with premises.\<close>

typedecl t6
consts b6 :: "'a group \<Rightarrow> 'a monoid"
axiomatization E5 :: "t6 group" and E6 :: "t6 group" and B5 :: "t6 monoid" and B6 :: "t6 monoid"
  where b65: "b6 E5 = B5" and b66: "b6 E6 = B6"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms b65 b66}))\<close>

concept 'a hf6 = "'a group" +
  assumes c1: "Items_Base.comm_monoid (b6 \<S>)" and c5: "Items_Base.group E5"
    and c6: "Items_Base.group E6"

axiomatization where h6: "Items_Base.group (G :: t6 group) \<Longrightarrow> hf6 G"

declare h6 [concept_intro]

lemma
  fixes G :: "t6 group"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_half_two_pieces.out";
    val ctxt0 = Config.put Concept_Reasoner.extraction_trace true \<^context>;
    fun place ctxt a = Concept_Reasoner.canonical (IT.prop ctxt ("Items_Base.group " ^ a));
    fun stopped ctxt = map #1 (#stopped (Concept_Reasoner.destruction_state ctxt));
    fun witness ctxt b = IT.has ctxt ("Items_Base.comm_monoid " ^ b);
    val (ctxt, ws) = IT.warned (IT.assumed_at_limit 1 ctxt0) "Items_Base.group G";
    val _ = List.app note ws;
    val _ = check "two pieces, one at each place"
      (length (stopped ctxt) = 2 andalso member (op aconv) (stopped ctxt) (place ctxt "E5") andalso
        member (op aconv) (stopped ctxt) (place ctxt "E6"));
    val _ = check "before the continuations nothing is stored on E5 or E6"
      (not (witness ctxt "B5") andalso not (witness ctxt "B6"));
    val (continued, later) = IT.warned (IT.assumed_at_limit 100 ctxt)
      "Items_Base.group G \<and> Items_Base.comm_monoid B2";
    val _ = List.app note later;
    val _ = check "meeting group G in another fact continues both pieces, each at its place"
      (exists (fn w => String.isSubstring "continued 2 pieces of work" w andalso
          String.isSubstring "entry: Items_Base.group G" w) later andalso
        null (stopped continued));
    val _ = check "the continuations store the items of hf6 on E5 and on E6"
      (witness continued "B5" andalso witness continued "B6");
    val _ = finish ();
  \<close>
  show True ..
qed

declare h6 [concept_intro del]

section \<open>The loop message for other rounds (13.6, 15.3)\<close>

text \<open>A rule without a name is printed as its proposition.  A round may go through the row of
  the owner concept, or through a step along an entailment given by definition.\<close>

axiomatization dm :: "'a monoid \<Rightarrow> 'a monoid" and en3 :: "'a monoid \<Rightarrow> bool"
concept 'a pm = "'a monoid"
concept 'a hdn = "'a pm" + assumes hdn_i: "pm (dm \<S>)"

lemma [concept_intro]: "pm M \<Longrightarrow> en3 M \<Longrightarrow> hdn M"
  sorry

ML \<open>
  val {check = check_round, note = note_round, finish = finish_round} =
    IT.checker \<^theory> "forward_half_rounds.out";
  fun round_warnings ctxt s =
    let val (_, ws) = IT.warned (IT.assumed [s]) (Config.put Concept_Reasoner.extraction_trace true ctxt)
    in List.app note_round ws; ws end;
  fun loop_with parts ws =
    exists (fn w => (String.isSubstring "stopped a loop of rules" w orelse
        String.isSubstring "stopped loops of rules" w) andalso
      forall (fn part => String.isSubstring part w) parts) ws andalso
    not (exists (String.isSubstring "at its limit") ws);
\<close>

lemma
  fixes M :: "int monoid"
  shows True
proof -
  ML_val \<open>
    val ws = round_warnings \<^context> "pm M";
    val _ = check_round "a rule without a name: the round prints its proposition"
      (loop_with ["by \"", "hdn ?x\": hdn M", "by the definition of \"hdn\": pm (dm M)"] ws);
  \<close>
  show True ..
qed

axiomatization rd :: "'a ring \<Rightarrow> 'a ring" and en2 :: "'a ring \<Rightarrow> bool"
concept 'a hro = "'a ring" + assumes hro_i: "ring (rd \<S>)"
concept 'a hre = "'a ring" + assumes hre_i: "cring (rd \<S>)"

axiomatization where ho: "comm_group (ring.add R) \<Longrightarrow> en2 R \<Longrightarrow> hro R"
  and he: "ring R \<Longrightarrow> en2 R \<Longrightarrow> hre R"

declare ho [concept_intro]

lemma
  fixes R :: "int ring"
  shows True
proof -
  ML_val \<open>
    val ws = round_warnings \<^context> "ring R";
    val _ = check_round "a round through the row of the owner ring"
      (loop_with ["by ho: hro R", "by the definition of \"hro\": ring (rd R)"] ws);
  \<close>
  show True ..
qed

declare ho [concept_intro del] and he [concept_intro]

lemma
  fixes R :: "int ring"
  shows True
proof -
  ML_val \<open>
    val ws = round_warnings \<^context> "ring R";
    val _ = check_round "a round through a step along the entailment of cring to ring"
      (loop_with ["by he: hre R", "by the definition of \"hre\": cring (rd R)",
        "by the definition of \"cring\": ring (rd R)"] ws);
    val _ = finish_round ();
  \<close>
  show True ..
qed

declare he [concept_intro del]

section \<open>A stopped batch met through its own place (31.5)\<close>

text \<open>h7, restricted to t7, has no other premise, so its items are stored without premises.
  At limit 1 the batch of h7 at the stored item group A7 is refused; its piece is named under
  that entry.  Meeting group A7 later continues it: h7 runs there and stores the moved item
  group A7'.  The continuation's path holds only what is before the meeting node, so the name
  skip leaves the batch's names.  The type t7 is the test's own: h7 walks the entries of the
  theory on that type alone (32.5), and the only one is the item row of hf7 with its premise\<close>

typedecl t7
axiomatization A7 :: "t7 group" and A7' :: "t7 group" and f7 :: "'a group \<Rightarrow> 'a group"
axiomatization where f7a: "f7 A7 = A7'"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms f7a}))\<close>

concept 'a hf7 = "'a group" +
  assumes h7a: "Items_Base.group A7" and h7f: "Items_Base.group (f7 \<S>)"

axiomatization where h7: "Items_Base.group (G :: t7 group) \<Longrightarrow> hf7 G"

declare h7 [concept_intro]

lemma
  fixes G :: "t7 group"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "forward_half_own_place.out";
    val ctxt0 = Config.put Concept_Reasoner.extraction_trace true \<^context>;
    val stopped = IT.assumed_at_limit 1 ctxt0 "Items_Base.group G";
    val _ = check "at limit 1 the batch at group A7 is refused, group A7' not stored"
      (IT.has stopped "Items_Base.group A7" andalso not (IT.has stopped "Items_Base.group A7'"));
    val continued = IT.assumed_at_limit 100 stopped "Items_Base.group A7";
    val _ = check "meeting group A7 continues the batch, which stores group A7'"
      (IT.has continued "Items_Base.group A7'");
    val _ = finish ();
  \<close>
  show True ..
qed

declare h7 [concept_intro del]

section \<open>A continuation leaves out the rules the detection withheld (31.5)\<close>

text \<open>On group A: rc by Rr, its item group Bc; there qc by Qr, its item group (derived Bc).
  At that item Qr's round makes larger facts, so the detection withholds it; Rr is a repeat, so
  the batch counts and the limit can refuse it.  At the least limit at which the batch at group Bc
  begins, the batch at group (derived Bc) is refused.  Its continuation runs Rr and leaves Qr
  out.  Rr and Qr are on the test's own type t8 and have no other premise, so the proof stores
  their items without premises; the theory, whose late pass walks the item rows of rc and qc
  (32.5), has them only with premises.  Rr's work at derived Bc is witnessed by the item
  comm_monoid (br X) of rc, which the selector Simpset moves to comm_monoid Br there alone; Qr's
  by the item comm_monoid (bq X) of qc, moved to comm_monoid Bq there alone\<close>

typedecl t8
consts br :: "'a group \<Rightarrow> 'a monoid" bq :: "'a group \<Rightarrow> 'a monoid"
axiomatization Bc :: "t8 group" and ExtraQ :: "t8 group" and Br :: "t8 monoid" and Bq :: "t8 monoid"
  where brd: "br (derived Bc) = Br" and bqd: "bq (derived Bc) = Bq"
setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms brd bqd}))\<close>

concept 'a rc = "'a group" +
  assumes rc_i: "Items_Base.group Bc" and rc_w: "Items_Base.comm_monoid (br \<S>)"
concept 'a qc = "'a group" +
  assumes qc_d: "Items_Base.group (derived \<S>)" and qc_e: "Items_Base.group ExtraQ"
    and qc_w: "Items_Base.comm_monoid (bq \<S>)"

axiomatization where
  Rr: "Items_Base.group (G :: t8 group) \<Longrightarrow> rc G" and
  Qr: "Items_Base.group (G :: t8 group) \<Longrightarrow> qc G"

declare Rr [concept_intro] and Qr [concept_intro]

lemma
  fixes A :: "t8 group"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "forward_half_withheld.out";
    val ctxt0 = Config.put Concept_Reasoner.extraction_trace true \<^context>;
    val place = Concept_Reasoner.canonical (IT.prop ctxt0 "Items_Base.group (derived Bc)");
    fun at n = IT.assumed_at_limit n ctxt0 "Items_Base.group A";
    fun stopped_at_place ctxt =
      exists (fn (k, _) => k aconv place) (#stopped (Concept_Reasoner.destruction_state ctxt));
    fun r_stored ctxt = IT.has ctxt "Items_Base.comm_monoid Br";
    fun q_stored ctxt = IT.has ctxt "Items_Base.comm_monoid Bq";
    val high = at 100;
    val _ = check "at a high limit Qr is withheld at derived Bc, Rr used"
      (r_stored high andalso not (q_stored high));
    val least = find_first (fn n => stopped_at_place (at n)) (1 upto 20);
    val _ = note ("the least limit at which the batch at group (derived Bc) is refused: " ^
      (case least of SOME n => string_of_int n | NONE => "none"));
    val low = at (the_default 0 least);
    val _ = check "at that limit the batch at group (derived Bc) is refused, Rr not used there"
      (stopped_at_place low andalso not (r_stored low));
    val (continued, ws) = IT.warned (IT.assumed_at_limit 100 low)
      "Items_Base.group A \<and> Items_Base.comm_monoid B1";
    val _ = List.app note ws;
    val _ = check "the continuation runs Rr and leaves Qr out"
      (not (stopped_at_place continued) andalso r_stored continued andalso
        not (q_stored continued));
    val _ = finish ();
  \<close>
  show True ..
qed

declare Rr [concept_intro del] and Qr [concept_intro del]

section \<open>The work below an item stays at a deletion inside a block (31.6, 32.7)\<close>

text \<open>As in the theory above, on a level: at its fact domain Zv fdu stores the item on Zv moved
  onto ci, whose companion cg2 ci strengthening puts in its place; the supplementary activation
  of cg2 ci gives what is below it.  fdu deleted in the block: the item goes, what is below it,
  given, stays (block_deletion_plan.md 6)\<close>

axiomatization Zv :: "int ring" where zvm: "ring.monoid Zv = Zsm" and at_Zv: "domain Zv"

setup \<open>Context.theory_map
  (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms zvm}))\<close>

ML \<open>
  val {check = check_block, finish = finish_block, ...} =
    IT.checker \<^theory> "forward_half_block.out";
  val block_item = "ufield Zv \<Longrightarrow> cg2 ci";
  val block_below = "ufield Zv \<Longrightarrow> Items_Base.group ExtraG";
\<close>

declare fdu [concept_intro]

context notes [[auto_concept_extraction]] notes zv_fact = at_Zv
begin
ML_val \<open>
  val _ = check_block "on the level the item is stored" (IT.has_rule \<^context> "cg2 ci" block_item);
  val _ = check_block "on the level the work below the item is there"
    (IT.has_rule \<^context> "Items_Base.group ExtraG" block_below);
\<close>
declare fdu [concept_intro del]
ML_val \<open>
  val _ = check_block "fdu deleted in the block: the item goes"
    (not (IT.has_rule \<^context> "cg2 ci" block_item));
  val _ = check_block "fdu deleted in the block: the work below the item stays"
    (IT.has_rule \<^context> "Items_Base.group ExtraG" block_below);
\<close>
end

ML_val \<open>finish_block ()\<close>

end
