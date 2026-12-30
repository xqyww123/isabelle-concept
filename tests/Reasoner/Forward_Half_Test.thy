(*The forward half (31 of CONCEPT_DESIGN_B_REASONING.md): the rows of introduction rules about an
  arbitrary structure that only activation reads (31.3, 31.6), and their deletion; a refusal by
  the path, which is not a use (31.4); and the one walk of a D s in a traversal (31.7).  Each
  check is an assertion; what is checked goes to forward_half_test.out next to this theory*)
theory Forward_Half_Test
  imports Concept.Concept
begin

ML_file "../thread_messages.ML"

concept 'a monoid = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + one :: 'a
concept 'a comm_monoid = "'a monoid"
concept 'a group = "'a monoid" + inv :: "'a \<Rightarrow> 'a"
concept 'a comm_group = "'a group" + assumes cm: "comm_monoid (group.monoid \<S>)"
concept 'a ring = "'a monoid" + add: "'a comm_group" where carrier = carrier
concept 'a cring = "'a ring" + assumes cm: "comm_monoid (ring.monoid \<S>)"
concept 'a domain = "'a cring" + assumes nontrivial: "carrier \<noteq> {}"
concept 'a field = "'a domain" + assumes one_in: "one \<in> carrier"
concept 'a graded = comp :: "nat \<Rightarrow> 'a group" + assumes gc: "comm_group (comp i)"

axiomatization units :: "'a monoid \<Rightarrow> 'a group"
concept 'a ufield = "'a field" + assumes uc: "comm_group (units (ring.monoid \<S>))"

axiomatization q :: "'a ring \<Rightarrow> bool" and qg :: "'a graded \<Rightarrow> nat \<Rightarrow> bool"
  and qm :: "'a monoid \<Rightarrow> bool"
  where fdu: "domain R \<Longrightarrow> finite (monoid.carrier (ring.monoid R)) \<Longrightarrow> ufield R"
    and fdc_swapped: "finite (monoid.carrier (ring.monoid R)) \<Longrightarrow> domain R \<Longrightarrow> field R"
    and ringI: "comm_group (ring.add R) \<Longrightarrow> monoid (ring.monoid R) \<Longrightarrow> q R \<Longrightarrow> ring R"
    and ringI_q:
      "q R \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> monoid (ring.monoid R) \<Longrightarrow> ring R"
    and gI: "(\<And>i. i < n \<Longrightarrow> comm_group (graded.comp Gr i)) \<Longrightarrow> qg Gr n \<Longrightarrow> graded Gr"
    and fdc_r: "concept R \<Longrightarrow> domain R \<Longrightarrow>
      finite (monoid.carrier (ring.monoid R)) \<Longrightarrow> field R"
    and cmc: "concept M \<Longrightarrow> qm M \<Longrightarrow> comm_monoid M"

ML \<open>
structure FH =
struct
  val out = Path.append (Resources.master_directory \<^theory>) (Path.basic "forward_half_test.out");
  val _ = File.write out "";
  fun note s = File.append out (s ^ "\n");
  fun check name b = (note ((if b then "PASS " else "FAIL ") ^ name); \<^assert> b);
  fun show ctxt t = Protocol_Message.clean_output (Syntax.string_of_term ctxt t);
  (*the rows under the name, each as the concept or predicate of its premise 1 and its
    conclusion's concept*)
  fun rows ctxt name =
    Concept_Reasoner.activation_rules ctxt name |> map (fn {rule, ...} =>
      let val prop = Thm.prop_of rule
      in (Logic.nth_prem (1, prop), Logic.strip_imp_concl prop) end);
  fun head_name t =
    (case Term.head_of (HOLogic.dest_Trueprop t) of Const (c, _) => c | _ => "?");
  fun row_heads ctxt name =
    map (fn (p, c) => (head_name p, head_name c)) (rows ctxt name);
  fun report ctxt name =
    note ("  rows under " ^ name ^ ": " ^
      commas (map (fn (p, c) => show ctxt p ^ " => " ^ show ctxt c) (rows ctxt name)));
end
\<close>

section \<open>The three kinds of row (31.3)\<close>

declare fdu [concept_intro] and fdc_swapped [concept_intro] and ringI [concept_intro]
  and ringI_q [concept_extraction] and gI [concept_intro] and fdc_r [concept_intro]
  and cmc [concept_intro]

ML \<open>
  val ctxt = \<^context>;
  val _ = List.app (FH.report ctxt)
    [\<^const_name>\<open>domain\<close>, \<^const_name>\<open>q\<close>, \<^const_name>\<open>ring\<close>,
     \<^const_name>\<open>comm_group\<close>, \<^const_name>\<open>graded\<close>];
  (*kind 1: a concept premise on ?S itself faces the fact, moved first where it is not*)
  val domain_rows = Concept_Reasoner.activation_rules ctxt \<^const_name>\<open>domain\<close>;
  fun has_row th facing =
    let
      val source = Concept_Reasoner.rule_prop th;
      val prop = Concept_Reasoner.rule_prop (Drule.rearrange_prems [facing] th);
    in
      exists (fn {rule, source = p, ...} =>
        p aconv source andalso Concept_Reasoner.rule_prop rule aconv prop) domain_rows
    end;
  val _ = FH.check "kind 1: fdu, fdc_swapped and fdc_r under domain, domain ?S first"
    (length domain_rows = 3 andalso has_row @{thm fdu} 0 andalso
      has_row @{thm fdc_swapped} 1 andalso has_row @{thm fdc_r} 1);
  (*concept ?S faces the fact only where no other concept premise on ?S does (cmc)*)
  val _ = FH.check "kind 1: cmc under concept, fdc_r not"
    (FH.row_heads ctxt \<^const_name>\<open>concept\<close> =
      [(\<^const_name>\<open>concept\<close>, \<^const_name>\<open>comm_monoid\<close>)]);
  (*kind 2: premise 1 a relation: under its predicate only, no row under the owner*)
  val _ = FH.check "kind 2: ringI_q under q"
    (FH.row_heads ctxt \<^const_name>\<open>q\<close> = [(\<^const_name>\<open>q\<close>, \<^const_name>\<open>ring\<close>)]);
  (*kind 3: all concept premises on parts: under the owner concept, facing O ?S, and under the
    concept of premise 1; gI's premise 1 is nested: the owner row alone*)
  val _ = FH.check "kind 3: ringI under the owner ring, as ring ?S ==> the rule"
    (FH.row_heads ctxt \<^const_name>\<open>ring\<close> = [(\<^const_name>\<open>ring\<close>, \<^const_name>\<open>ring\<close>)]);
  val _ = FH.check "kind 3: ringI under comm_group, its premise 1"
    (FH.row_heads ctxt \<^const_name>\<open>comm_group\<close> =
      [(\<^const_name>\<open>comm_group\<close>, \<^const_name>\<open>ring\<close>)]);
  val _ = FH.check "kind 3: gI under the owner graded alone"
    (FH.row_heads ctxt \<^const_name>\<open>graded\<close> =
      [(\<^const_name>\<open>graded\<close>, \<^const_name>\<open>graded\<close>)]);
  (*each row keeps its rule's name hint, for the loop message*)
  val _ = FH.check "the rows keep the rules' names"
    (map (Thm_Name.short o Thm.get_name_hint o #rule)
        (Concept_Reasoner.activation_rules ctxt \<^const_name>\<open>comm_group\<close> @
         Concept_Reasoner.activation_rules ctxt \<^const_name>\<open>ring\<close>) =
      ["Forward_Half_Test.ringI", "Forward_Half_Test.ringI"]);
  (*the search reads none of them: the rules it reads are those it read before*)
  val _ = FH.check "the search's rules: one row each"
    (length (Concept_Reasoner.arbitrary_structure_rules ctxt) = 7);
\<close>

section \<open>Deletion takes every row of the rule (31.6)\<close>

declare ringI [concept_intro del] and fdu [concept_intro del] and ringI_q [concept_extraction del]

ML \<open>
  val ctxt = \<^context>;
  val _ = FH.check "after the deletions: domain has the rows of fdc_swapped and fdc_r"
    (FH.row_heads ctxt \<^const_name>\<open>domain\<close> =
      [(\<^const_name>\<open>domain\<close>, \<^const_name>\<open>field\<close>),
       (\<^const_name>\<open>domain\<close>, \<^const_name>\<open>field\<close>)]);
  val _ = FH.check "after the deletions: nothing under ring, comm_group, q"
    (null (FH.rows ctxt \<^const_name>\<open>ring\<close>) andalso
      null (FH.rows ctxt \<^const_name>\<open>comm_group\<close>) andalso
      null (FH.rows ctxt \<^const_name>\<open>q\<close>));
  val _ = FH.check "after the deletions: the search reads fdc_swapped, gI, fdc_r and cmc"
    (length (Concept_Reasoner.arbitrary_structure_rules ctxt) = 4);
  val _ = FH.check "the table's indexes agree with a scan"
    (Concept_Reasoner.index_agrees \<^theory> andalso Concept_Reasoner.sources_agree \<^theory>);
\<close>

section \<open>A premise 1 that is no concept premise and no relation: the owner row alone (31.3)\<close>

text \<open>Premise 1 under !!, under a quantifier of HOL that the traversal opens, or without ?S:
  no relation fact reads it, so the owner row is the rule's only row.\<close>

axiomatization pb :: "nat \<Rightarrow> bool"
  where bI: "(\<And>i. pb i) \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> monoid (ring.monoid R) \<Longrightarrow> cring R"
    and Lq: "(\<forall>i. pb i) \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> monoid (ring.monoid R) \<Longrightarrow> cring R"
    and Lz: "finite (UNIV :: 'a set) \<Longrightarrow> comm_group (ring.add (R :: 'a ring)) \<Longrightarrow>
      monoid (ring.monoid R) \<Longrightarrow> cring R"

declare bI [concept_intro] and Lq [concept_intro] and Lz [concept_intro]

ML \<open>
  val ctxt = \<^context>;
  val _ = FH.report ctxt \<^const_name>\<open>ring\<close>;
  val owner_row = (\<^const_name>\<open>ring\<close>, \<^const_name>\<open>cring\<close>);
  val _ = FH.check "kind 3 with a premise 1 that no relation fact reads: under the owner ring alone"
    (FH.row_heads ctxt \<^const_name>\<open>ring\<close> = [owner_row, owner_row, owner_row] andalso
      null (FH.rows ctxt \<^const_name>\<open>comm_group\<close>) andalso
      null (FH.rows ctxt \<^const_name>\<open>All\<close>) andalso
      null (FH.rows ctxt \<^const_name>\<open>finite\<close>));
\<close>

declare bI [concept_intro del] and Lq [concept_intro del] and Lz [concept_intro del]

section \<open>A projection equation changes the view in the facing premise (31.3)\<close>

concept 'a kk = m: "'a monoid" + r: "'a ring" where monoid = m

axiomatization Extra :: "int group"
concept 'a with_extra = "'a ring" + assumes extra: "group Extra"

axiomatization where
  Lm: "monoid (ring.monoid R) \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> q R \<Longrightarrow> ufield R"
  and Lm_extra:
    "monoid (ring.monoid R) \<Longrightarrow> comm_group (ring.add R) \<Longrightarrow> q R \<Longrightarrow> with_extra R"

declare Lm [concept_intro] and Lm_extra [concept_intro]

context
  notes [[auto_concept_extraction]]
begin

lemma
  fixes X :: "int kk"
  assumes m: "monoid (ring.monoid (kk.r X))"
    and a: "comm_group (ring.add (kk.r X))"
    and q: "q (kk.r X)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val p = \<^prop>\<open>monoid (kk.m X)\<close>;
    val goal = \<^prop>\<open>comm_group (units (kk.m X))\<close>;
    val moved = \<^prop>\<open>ufield (kk.r X) \<Longrightarrow> comm_group (units (kk.m X))\<close>;
    val _ = FH.check "the projection equation changes the form of the first fact"
      (Concept_Reasoner.form_prop
        (the (Concept_Reasoner.form_of_goal ctxt (Thm.prop_of @{thm m}))) aconv p);
    val _ = FH.check "the forward half did not store the moved item in the context"
      (not (exists (fn {rule, ...} => Thm.prop_of rule aconv moved)
        (Concept_Reasoner.entries_for ctxt goal)));
    val _ = FH.check "the item without an item rule is not proved before activation"
      (is_none (Seq.pull (Concept_Fact.concept_fact_tac
        {instantiate = false, conditions = false, max_distance = NONE, warn_goal_limit = false}
        ctxt 1 (Goal.init \<^cprop>\<open>group Extra\<close>))));
  \<close>
  have "comm_group (units (kk.m X))" by concept_fact
  have "ufield (kk.r X)" by concept_fact
  have "with_extra (kk.r X)" by concept_fact
  have "group Extra" by concept_fact
  show True ..
qed

end

section \<open>The step to the predicate concept on a fact of a schematic type (31.5)\<close>

text \<open>Inside a proof a fact keeps its schematic type variables.  The step from ring Zp to the
  predicate concept on ring.monoid Zp is made on the type scheme of ring, so pc_intro, polymorphic,
  is read there and its item stored.\<close>

axiomatization Zp :: "'a ring" and ExtraP :: "int group" and pq :: "'a monoid \<Rightarrow> bool"
axiomatization where zp: "ring Zp"

concept 'a pc = "'a monoid" + assumes pc_e: "group ExtraP"

axiomatization where pc_intro: "concept (M :: 'a monoid) \<Longrightarrow> pq M \<Longrightarrow> pc M"

declare pc_intro [concept_intro]

lemma True
proof -
  ML_val \<open>
    val ctxt = Concept_Reasoner.extract_concepts [@{thm zp}] \<^context>;
    val item = Logic.varify_types_global \<^prop>\<open>pc (ring.monoid Zp) \<Longrightarrow> group ExtraP\<close>;
    val _ = FH.check "on ring Zp of a schematic type, pc_intro is read on ring.monoid Zp"
      (exists (fn {rule, ...} =>
        Concept_Reasoner.canonical (Thm.prop_of rule) aconv Concept_Reasoner.canonical item)
        (Concept_Reasoner.entries_for ctxt \<^prop>\<open>group ExtraP\<close>));
  \<close>
  show True ..
qed

declare pc_intro [concept_intro del]

section \<open>A refusal by the path is not a use (31.4)\<close>

text \<open>The item group Extra of with_x is on no view or field, so that each use of dx stores
  with_x R ==> group Extra.  A: below A ==> with_x R the path refuses dx; below B ==> domain R it
  does not.  B: on ring R, gx walks rich_x R, where the path refuses dx, and gd walks domain R,
  where it does not.  gx' and gd' are gx and gd with p1 and p2 exchanged, so that the rows under
  ring are read in the other order.  The item is stored whichever comes first.\<close>

declare fdc_swapped [concept_intro del] and gI [concept_intro del] and fdc_r [concept_intro del]
  and cmc [concept_intro del] and Lm [concept_intro del] and Lm_extra [concept_intro del]

concept 'a with_x = "'a domain" + assumes x: "group Extra"
concept 'a rich_x = "'a with_x" + assumes rx: "one \<in> carrier"

axiomatization pd :: "'a ring \<Rightarrow> bool"
  and p1 :: "'a ring \<Rightarrow> bool" and p2 :: "'a ring \<Rightarrow> bool"
  where dx: "domain R \<Longrightarrow> pd R \<Longrightarrow> with_x R"
    and gx: "ring R \<Longrightarrow> p1 R \<Longrightarrow> rich_x R"
    and gd: "ring R \<Longrightarrow> p2 R \<Longrightarrow> domain R"
    and gx': "ring R \<Longrightarrow> p2 R \<Longrightarrow> rich_x R"
    and gd': "ring R \<Longrightarrow> p1 R \<Longrightarrow> domain R"

declare dx [concept_intro]

ML \<open>
structure FP =
struct
  (*whether the table has prop after the facts are handed over, one after the other*)
  fun stores ctxt facts prop =
    let
      val handed =
        fold (fn fact => fn ctxt' =>
          let val ([th], assumed) = Assumption.add_assumes [Thm.cterm_of ctxt' fact] ctxt'
          in Concept_Reasoner.extract_concepts [th] assumed end) facts ctxt;
    in
      exists (fn {rule, ...} =>
          Concept_Reasoner.canonical (Thm.prop_of rule) aconv Concept_Reasoner.canonical prop)
        (Concept_Reasoner.entries_for handed (Logic.strip_imp_concl prop))
    end;
  (*the concepts that the rows under ring give, in the order in which they are read*)
  fun under_ring ctxt = map #2 (FH.row_heads ctxt \<^const_name>\<open>ring\<close>);
end
\<close>

lemma
  fixes R :: "int ring" and A :: bool and B :: bool
  shows True
proof -
  ML_val \<open>
    val item = \<^prop>\<open>with_x R \<Longrightarrow> group Extra\<close>;
    fun stores facts = FP.stores \<^context> facts item;
    val a = \<^prop>\<open>A \<Longrightarrow> with_x R\<close>;
    val b = \<^prop>\<open>B \<Longrightarrow> domain R\<close>;
    val a_b =
      \<^prop>\<open>(A \<longrightarrow> with_x R) \<and> (B \<longrightarrow> domain R)\<close>;
    val b_a =
      \<^prop>\<open>(B \<longrightarrow> domain R) \<and> (A \<longrightarrow> with_x R)\<close>;
    val _ = FH.check "A: with_x R alone: the path refuses dx" (not (stores [a]));
    val _ = FH.check "A: with_x R first, in one fact" (stores [a_b]);
    val _ = FH.check "A: domain R first, in one fact" (stores [b_a]);
    val _ = FH.check "A: with_x R first, in two facts" (stores [a, b]);
    val _ = FH.check "A: domain R first, in two facts" (stores [b, a]);
  \<close>
  show True ..
qed

declare gx [concept_intro] and gd [concept_intro]

ML \<open>val order_B = FP.under_ring \<^context>;\<close>

lemma
  fixes R :: "int ring"
  shows True
proof -
  ML_val \<open>
    val _ = FH.report \<^context> \<^const_name>\<open>ring\<close>;
    val item = \<^prop>\<open>with_x R \<Longrightarrow> group Extra\<close>;
    val _ = FH.check "B: gx and gd" (FP.stores \<^context> [\<^prop>\<open>ring R\<close>] item);
  \<close>
  show True ..
qed

declare gx [concept_intro del] and gd [concept_intro del]
declare gx' [concept_intro] and gd' [concept_intro]

lemma
  fixes R :: "int ring"
  shows True
proof -
  ML_val \<open>
    val _ = FH.report \<^context> \<^const_name>\<open>ring\<close>;
    val _ = FH.check "B: gx' and gd' are read in the other order"
      (length order_B = 2 andalso FP.under_ring \<^context> = rev order_B);
    val item = \<^prop>\<open>with_x R \<Longrightarrow> group Extra\<close>;
    val _ = FH.check "B: gx' and gd'" (FP.stores \<^context> [\<^prop>\<open>ring R\<close>] item);
  \<close>
  show True ..
qed

declare gx' [concept_intro del] and gd' [concept_intro del] and dx [concept_intro del]

section \<open>A D s is walked once, on the path that comes first (31.7, item 14)\<close>

text \<open>On ring R, gy walks yy R, and there yd walks domain R, where the path refuses dy, for yy
  gives with_y; gd walks domain R without yy on the path.  Only the first of the two walks of
  domain R is made, so with_y R ==> group Extra is stored only where gd is read before gy: an
  accepted cost, recorded here as it is today.  gy' and gd' are read in the other order.\<close>

concept 'a with_y = "'a ring" + assumes y: "group Extra"
concept 'a yy = "'a with_y" + assumes yy_one: "one \<in> carrier"

axiomatization p3 :: "'a ring \<Rightarrow> bool" and pe :: "'a ring \<Rightarrow> bool"
  where gy: "ring R \<Longrightarrow> p1 R \<Longrightarrow> yy R"
    and gy': "ring R \<Longrightarrow> p2 R \<Longrightarrow> yy R"
    and yd: "yy R \<Longrightarrow> pe R \<Longrightarrow> domain R"
    and dy: "domain R \<Longrightarrow> p3 R \<Longrightarrow> with_y R"

declare yd [concept_intro] and dy [concept_intro]
declare gy [concept_intro] and gd [concept_intro]

ML \<open>val order_once = FP.under_ring \<^context>;\<close>

lemma
  fixes R :: "int ring"
  shows True
proof -
  ML_val \<open>
    val _ = FH.report \<^context> \<^const_name>\<open>ring\<close>;
    val item = \<^prop>\<open>with_y R \<Longrightarrow> group Extra\<close>;
    val stored = FP.stores \<^context> [\<^prop>\<open>ring R\<close>] item;
    val _ = FH.check "walked once: gy and gd, stored only where gd is read first"
      (stored = (hd order_once = \<^const_name>\<open>domain\<close>));
  \<close>
  show True ..
qed

declare gy [concept_intro del] and gd [concept_intro del]
declare gy' [concept_intro] and gd' [concept_intro]

lemma
  fixes R :: "int ring"
  shows True
proof -
  ML_val \<open>
    val _ = FH.report \<^context> \<^const_name>\<open>ring\<close>;
    val order = FP.under_ring \<^context>;
    val _ = FH.check "walked once: gy' and gd' are read in the other order"
      (length order = 2 andalso order = rev order_once);
    val item = \<^prop>\<open>with_y R \<Longrightarrow> group Extra\<close>;
    val stored = FP.stores \<^context> [\<^prop>\<open>ring R\<close>] item;
    val _ = FH.check "walked once: gy' and gd', stored only where gd' is read first"
      (stored = (hd order = \<^const_name>\<open>domain\<close>));
  \<close>
  show True ..
qed

declare gy' [concept_intro del] and gd' [concept_intro del]
  and yd [concept_intro del] and dy [concept_intro del]

section \<open>The product of the relation route (31.2)\<close>

text \<open>ringI_q filled by a relation fact goes into the table, its source ringI_q, with its other
  premises and those of the fact: a relation fact seldom reaches the lookup table, and the
  search would else leave the relation as a condition.  So in a theory, in a proof (beside the
  lookup entry of q c4), under a premise that simp, auto or concept_fact assumes, and on the
  level of a block.  It is not counted: where qE, pzE and pwE take q c13 and what comes of it
  apart, steps that count, the limits that cap the hand-over are those without the row.  Not on
  a variable of the theorem, nor where ring c5 is on the
  path, nor where the product's own premise gives it (ring c7 \<Longrightarrow> q c7).  A deletion of
  the rule takes the product with its row; a merge with a parent that has the rule brings both
  back.  A rule under ring declared after the product stores on c6 what it stores declared
  before: the late pass (32.5) reaches the product as an entry; wx's item group Extra, which
  has no mark, is stored on every structure.\<close>

axiomatization c :: "int ring" and c2 :: "int ring" and c3 :: "int ring" and c4 :: "int ring"
  and c5 :: "int ring" and c6 :: "int ring" and c7 :: "int ring" and A :: bool
  where cg: "comm_group (ring.add c)" and m: "monoid (ring.monoid c)" and qc: "q c"
    and cg2: "comm_group (ring.add c2)" and m2: "monoid (ring.monoid c2)" and aq: "A \<Longrightarrow> q c2"
    and cg3: "comm_group (ring.add c3)" and m3: "monoid (ring.monoid c3)"
    and fq: "comm_group (ring.add R) \<Longrightarrow> q R"
    and cg4: "comm_group (ring.add c4)" and m4: "monoid (ring.monoid c4)" and qc4: "q c4"
    and qa: "A \<Longrightarrow> q R" and crq: "cring R \<Longrightarrow> q R" and cc5: "cring c5"
    and rq7: "ring c7 \<Longrightarrow> q c7"
    and cg6: "comm_group (ring.add c6)" and m6: "monoid (ring.monoid c6)" and qc6: "q c6"

axiomatization p :: "'a ring \<Rightarrow> bool" where qI: "p R \<Longrightarrow> q R"
axiomatization pz :: "'a ring \<Rightarrow> bool" and pw :: "'a ring \<Rightarrow> bool"
  and pv :: "'a ring \<Rightarrow> bool"
  where qE: "q R \<Longrightarrow> pz R" and pzE: "pz R \<Longrightarrow> pw R" and pwE: "pw R \<Longrightarrow> pv R"

axiomatization c8 :: "int ring" and c9 :: "int ring" and c10 :: "int ring" and c11 :: "int ring"
  and c12 :: "int ring" and c13 :: "int ring" and B :: bool
  where cg8: "comm_group (ring.add c8)" and m8: "monoid (ring.monoid c8)" and aq8: "A \<Longrightarrow> q c8"
    and cg9: "comm_group (ring.add c9)" and m9: "monoid (ring.monoid c9)" and pc9: "p c9"
    and cg10: "comm_group (ring.add c10)" and m10: "monoid (ring.monoid c10)"
    and qconj10: "B \<and> q c10"
    and cg11: "comm_group (ring.add c11)" and m11: "monoid (ring.monoid c11)"
    and qimp11: "A \<longrightarrow> q c11"
    and cg12: "comm_group (ring.add c12)" and m12: "monoid (ring.monoid c12)"
    and aq12: "A \<Longrightarrow> q c12"

concept 'a wx = "'a ring" + assumes ge: "group Extra"
axiomatization where wxI: "ring R \<Longrightarrow> qm (ring.monoid R) \<Longrightarrow> wx R"

declare ringI_q [concept_extraction]
  and cg [extract_concepts] and m [extract_concepts] and cg2 [extract_concepts]
  and m2 [extract_concepts] and cg4 [extract_concepts] and m4 [extract_concepts]
  and m3 [extract_concepts] and cg6 [extract_concepts] and m6 [extract_concepts]
  and cg8 [extract_concepts] and m8 [extract_concepts] and cg9 [extract_concepts]
  and m9 [extract_concepts] and cg10 [extract_concepts] and m10 [extract_concepts]
  and cg11 [extract_concepts] and m11 [extract_concepts] and qI [concept_extraction]

ML \<open>
structure RP =
struct
  fun prop ctxt s = Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt) s;
  (*whether the table has the entry p among those for the goal*)
  fun has ctxt goal p =
    Concept_Reasoner.entries_for ctxt (prop ctxt goal) |> exists (fn {rule, ...} =>
      Concept_Reasoner.canonical (Thm.prop_of rule) aconv Concept_Reasoner.canonical (prop ctxt p));
  (*the rules that the entry p has as sources*)
  fun sources thy p =
    Concept_Reasoner.entry_sources thy
      (Concept_Reasoner.canonical (prop (Proof_Context.init_global thy) p))
    |> Option.map #rules;
  (*what the method concept_fact leaves of the goal*)
  fun left ctxt s =
    let
      val tac =
        Concept_Fact.concept_fact_tac
          {instantiate = false, conditions = true, max_distance = NONE, warn_goal_limit = false}
          ctxt 1;
    in
      (case Seq.pull (tac (Goal.init (Thm.cterm_of ctxt (prop ctxt s)))) of
        NONE => "not proved"
      | SOME (st, _) =>
          if Thm.no_prems st then "proved"
          else "left: " ^ commas (map (FH.show ctxt) (Thm.prems_of st)))
    end;
  (*the theory that the attribute text gives on th*)
  fun declared text th thy =
    let
      val ctxt = Proof_Context.init_global thy;
      val toks =
        Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
      val src =
        Attrib.check_src ctxt (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
    in #2 (Thm.theory_attributes [Attrib.attribute_global thy src] th thy) end;
  fun child name parents f =
    Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));
  val product = "comm_group (ring.add c) \<Longrightarrow> monoid (ring.monoid c) \<Longrightarrow> ring c";
end
\<close>

ML \<open>
  val _ = FH.note "== the product of the relation route in a theory";
  val _ = FH.check "before q c: ring c leaves q c" (RP.left \<^context> "ring c" = "left: q c");
\<close>

declare qc [extract_concepts] and aq [extract_concepts]

ML \<open>
  val ctxt = \<^context>;
  val _ = FH.check "q c: the product in the table, its source ringI_q"
    (RP.has ctxt "ring c" RP.product andalso
      RP.sources \<^theory> RP.product = SOME [Concept_Reasoner.rule_prop @{thm ringI_q}]);
  val _ = FH.check "q c: ring c proved" (RP.left ctxt "ring c" = "proved");
  (*the product keeps the fact's premise A; ringI_q backward is the other way, leaving q c2*)
  val _ = FH.check "A \<Longrightarrow> q c2: the product with A, ring c2 leaves A or q c2"
    (RP.has ctxt "ring c2"
        "A \<Longrightarrow> comm_group (ring.add c2) \<Longrightarrow> monoid (ring.monoid c2) \<Longrightarrow> ring c2" andalso
      RP.left ctxt "ring c2" = "left: A \<or> q c2");
  (*a deletion of the rule, and merges with a parent that has it*)
  val thy = \<^theory>;
  fun has_product thy = RP.has (Proof_Context.init_global thy) "ring c" RP.product;
  fun agree thy = Concept_Reasoner.index_agrees thy andalso Concept_Reasoner.sources_agree thy;
  fun q_rows thy = FH.rows (Proof_Context.init_global thy) \<^const_name>\<open>q\<close>;
  val deleted =
    RP.child "Forward_Half_Deleted" [thy] (RP.declared "concept_extraction del" @{thm ringI_q});
  val _ = FH.check "ringI_q deleted: the product and the row gone"
    (not (has_product deleted) andalso null (q_rows deleted) andalso agree deleted);
  val kept = RP.child "Forward_Half_Kept" [thy] I;
  val _ =
    [("deleted, kept", "Forward_Half_DK", [deleted, kept]),
     ("kept, deleted", "Forward_Half_KD", [kept, deleted])]
    |> List.app (fn (name, theory_name, parents) =>
      let val merged = RP.child theory_name parents I in
        FH.check (name ^ ": the product and the row back")
          (has_product merged andalso length (q_rows merged) = 1 andalso agree merged)
      end);
  (*the propositions that the theory has and thy not, those on a variable and those on t*)
  fun added thy' = subtract (op aconv) (Concept_Reasoner.theory_propositions thy)
    (Concept_Reasoner.theory_propositions thy');
  fun on t = filter (Term.exists_subterm (fn u => u aconv t));
  val _ = FH.check "A \<Longrightarrow> q ?R: no product on the variable"
    (not (exists (fn p => Term.is_schematic (Logic.strip_imp_concl p) andalso
        FH.head_name (Logic.strip_imp_concl p) = \<^const_name>\<open>ring\<close>)
      (added (RP.declared "extract_concepts" @{thm qa} thy))));
  (*q c5 made by crq below cring c5, whose definitions give ring c5 on the path*)
  val _ = FH.check "q c5 below cring c5: no product, cring c5 alone on c5"
    (map (FH.show ctxt)
      (on \<^term>\<open>c5\<close>
        (added (thy |> RP.declared "concept_extraction" @{thm crq}
          |> RP.declared "extract_concepts" @{thm cc5}))) = ["cring c5"]);
  (*the product ring c7 \<Longrightarrow> \<dots> \<Longrightarrow> ring c7, which its own premise gives, is nothing*)
  val _ = FH.check "ring c7 \<Longrightarrow> q c7: no product"
    (null (on \<^term>\<open>c7\<close> (added (RP.declared "extract_concepts" @{thm rq7} thy))));
  val c6 = \<^term>\<open>c6\<close>;
  val later =
    thy |> RP.declared "extract_concepts" @{thm qc6} |> RP.declared "concept_intro" @{thm wxI};
  val earlier =
    thy |> RP.declared "concept_intro" @{thm wxI} |> RP.declared "extract_concepts" @{thm qc6};
  val stored_after = on c6 (added later) and stored_before = on c6 (added earlier);
  val _ = FH.note ("  on c6, wxI declared after qc6: " ^ commas (map (FH.show ctxt) stored_after));
  val _ = FH.check "wxI after q c6 stores on c6 what it stores before, group Extra among it"
    (eq_set (op aconv) (stored_after, stored_before) andalso
      exists (fn p => Logic.strip_imp_concl p aconv \<^prop>\<open>group Extra\<close>) stored_after);
\<close>

lemma True
proof -
  note qc4 [extract_concepts]
  ML_val \<open>
    val _ = FH.check "q c4 in a proof: the product beside the lookup entry, ring c4 proved"
      (RP.has \<^context> "ring c4"
          "comm_group (ring.add c4) \<Longrightarrow> monoid (ring.monoid c4) \<Longrightarrow> ring c4" andalso
        exists (fn th => Thm.prop_of th aconv \<^prop>\<open>q c4\<close>)
          (Concept_Reasoner.lookup_table \<^context>) andalso
        RP.left \<^context> "ring c4" = "proved");
  \<close>
  note aq8 [extract_concepts]
  ML_val \<open>
    val _ = FH.check "A \<Longrightarrow> q c8 in a proof: the product with A, ring c8 leaves A or q c8"
      (RP.has \<^context> "ring c8"
          "A \<Longrightarrow> comm_group (ring.add c8) \<Longrightarrow> monoid (ring.monoid c8) \<Longrightarrow> ring c8" andalso
        RP.left \<^context> "ring c8" = "left: A \<or> q c8");
  \<close>
  have "A \<Longrightarrow> ring c8" by concept_fact
  have "A \<Longrightarrow> ring c8" by simp
  have "A \<Longrightarrow> ring c8" by auto
  note qconj10 [extract_concepts] and qimp11 [extract_concepts]
  ML_val \<open>
    val _ = FH.check "B \<and> q c10 and A \<longrightarrow> q c11 in a proof: the products"
      (RP.has \<^context> "ring c10"
          "comm_group (ring.add c10) \<Longrightarrow> monoid (ring.monoid c10) \<Longrightarrow> ring c10" andalso
        RP.has \<^context> "ring c11"
          "A \<Longrightarrow> comm_group (ring.add c11) \<Longrightarrow> monoid (ring.monoid c11) \<Longrightarrow> ring c11");
  \<close>
  have "ring c10" by concept_fact
  have "A \<Longrightarrow> ring c11" by concept_fact
  show True ..
qed

text \<open>q c9, which qI makes of a premise p c9 that simp, auto or concept_fact assumes, gives the
  product under that premise alone\<close>

lemma "p c9 \<Longrightarrow> ring c9" by simp
lemma "p c9 \<Longrightarrow> ring c9" by auto
lemma "p c9 \<Longrightarrow> ring c9" by concept_fact
lemma "ring c9" using pc9 by simp
lemma "p c9 \<Longrightarrow> ring c9"
proof -
  assume a: "p c9"
  show "ring c9" using a by simp
qed

ML \<open>
  val _ = FH.check "p c9: no product in the theory, ring c9 leaves q c9"
    (not (RP.has \<^context> "ring c9"
        "comm_group (ring.add c9) \<Longrightarrow> monoid (ring.monoid c9) \<Longrightarrow> ring c9") andalso
      RP.left \<^context> "ring c9" = "left: q c9");
\<close>

text \<open>The product meets an equal entry of the table (13.3, 25): r14, the product of ringI_q on
  q c14 handed over at the limit 2, leaves a piece named under its entry, the rules on the
  relation wr c14 that rw makes; q c14 then continues it (A), also where rw is deleted in
  between, so that only the piece makes wr c14 (B); a hand-over whose count is used up when the
  piece comes up is at its limit (C).  In a proof q c14 continues the piece too\<close>

axiomatization wr :: "'a ring \<Rightarrow> bool"
  where rw: "ring R \<Longrightarrow> wr R" and wv: "wr R \<Longrightarrow> comm_monoid (ring.monoid R)"

axiomatization c14 :: "int ring" and e14 :: "int ring"
  where r14: "comm_group (ring.add c14) \<Longrightarrow> monoid (ring.monoid c14) \<Longrightarrow> ring c14"
    and qc14: "q c14" and conj14: "monoid (ring.monoid e14) \<and> q c14"

ML \<open>
  val base =
    \<^theory> |> RP.declared "concept_extraction" @{thm rw}
    |> RP.declared "concept_extraction" @{thm wv};
  fun at n = Config.put_global Concept_Reasoner.extraction_limit n;
  fun pieces thy = length (#pieces (Concept_Reasoner.stored_work thy));
  fun begun thy = length (#begun (Concept_Reasoner.stored_work thy));
  val premised =
    "comm_group (ring.add c14) \<Longrightarrow> monoid (ring.monoid c14) \<Longrightarrow> " ^
      "comm_monoid (ring.monoid c14)";
  fun on_c14 thy =
    Concept_Reasoner.theory_propositions thy
    |> filter (Term.exists_subterm (fn t => t aconv \<^term>\<open>c14\<close>));
  val stopped = base |> at 2 |> RP.declared "extract_concepts" @{thm r14};
  val _ = FH.check "r14 at the limit 2: a piece kept" (pieces stopped = 1 andalso begun stopped = 0);
  (*A*)
  val continued = stopped |> at 100 |> RP.declared "extract_concepts" @{thm qc14};
  val both =
    [[@{thm r14}, @{thm qc14}], [@{thm qc14}, @{thm r14}]]
    |> map (fn ths => on_c14 (fold (RP.declared "extract_concepts") ths base));
  val _ = FH.check "A: q c14 continues the piece; the entries on c14 those of both at 100"
    (begun continued = 1 andalso
      forall (fn props => eq_set (op aconv) (on_c14 continued, props)) both);
  (*B*)
  val deleted = stopped |> RP.declared "concept_extraction del" @{thm rw};
  val _ = FH.check "B: rw deleted, q c14 continues the piece and the goal is proved"
    (RP.left (Proof_Context.init_global (deleted |> at 100
        |> RP.declared "extract_concepts" @{thm qc14})) premised = "proved");
  (*C: the concept fact on e14 counts 1, so the piece finds the count used up at the limit 1*)
  fun conj n =
    Thread_Messages.warnings (fn () =>
      deleted |> at n |> RP.declared "extract_concepts" @{thm conj14});
  val (at1, said1) = conj 1 and (at2, _) = conj 2;
  val _ = FH.check "C: the conjunction at the limit 1 leaves the piece and says the limit"
    (begun at1 = 0 andalso
      exists (String.isPrefix "concept extraction stopped at its limit") said1);
  val _ = FH.check "C: at the limit 2 it continues the piece, the goal proved"
    (begun at2 = 1 andalso RP.left (Proof_Context.init_global at2) premised = "proved");
  (*in a proof: the piece gone, and what it makes there*)
  fun hand_over n th ctxt =
    Concept_Reasoner.extract_concepts [th] (Config.put Concept_Reasoner.extraction_limit n ctxt);
  val proof_stopped =
    hand_over 2 @{thm r14} (Variable.set_body true (Proof_Context.init_global base));
  val proof_continued = hand_over 100 @{thm qc14} proof_stopped;
  fun proof_pieces ctxt = length (#stopped (Concept_Reasoner.destruction_state ctxt));
  val _ = FH.check "in a proof: r14 at the limit 2 leaves a piece, q c14 continues it"
    (proof_pieces proof_stopped = 1 andalso proof_pieces proof_continued = 0 andalso
      RP.has proof_continued "comm_monoid (ring.monoid c14)" premised);
\<close>

text \<open>A relation that a forward-use rule makes on an entry gives the product too\<close>

declare fq [concept_extraction]
declare cg3 [extract_concepts]

ML \<open>
  val _ = FH.check "q c3 by fq: the product, ring c3 proved"
    (RP.has \<^context> "ring c3"
        "comm_group (ring.add c3) \<Longrightarrow> monoid (ring.monoid c3) \<Longrightarrow> ring c3" andalso
      RP.left \<^context> "ring c3" = "proved");
\<close>

ML \<open>
  (*the limits 1 to 4 at which p c13, handed over in a proof, is capped*)
  fun capped thy =
    let
      val ctxt0 = Proof_Context.init_global thy;
      val fact = \<^prop>\<open>p c13\<close>;
      val ([th], ctxt) = Assumption.add_assumes [Thm.cterm_of ctxt0 fact] ctxt0;
    in
      (1 upto 4) |> map (fn n =>
        Concept_Reasoner.extract_concepts [th]
          (Config.put Concept_Reasoner.extraction_limit n ctxt)
        |> Concept_Reasoner.destruction_state |> #capped
        |> (fn capped => AList.defined (op aconv) capped fact))
    end;
  val with_qE =
    fold (RP.declared "concept_extraction") [@{thm qE}, @{thm pzE}, @{thm pwE}] \<^theory>;
  val with_row = capped with_qE;
  val without_row = capped (RP.declared "concept_extraction del" @{thm ringI_q} with_qE);
  val _ = FH.note ("  p c13 capped at the limits 1 to 4: " ^ commas (map Bool.toString with_row));
  val _ = FH.check "p c13 at a limit: capped alike with the row and without"
    (member (op =) with_row true andalso member (op =) with_row false andalso
      with_row = without_row);
\<close>

text \<open>The host premise of an instance (C 7.4): the conditions q R, comm_group (ring.add R) and
  monoid (ring.monoid R) give the host ring R without a condition, as they did before the product:
  there q R is a premise in force\<close>

ML \<open>
  val host =
    Concept_Fact.host_premise \<^theory>
      {host = \<^prop>\<open>ring R\<close>,
       conditions =
        [\<^prop>\<open>q R\<close>, \<^prop>\<open>comm_group (ring.add R)\<close>, \<^prop>\<open>monoid (ring.monoid R)\<close>]};
  val _ = FH.note ("  the host premise: " ^
    (case host of SOME th => FH.show \<^context> (Thm.prop_of th) | NONE => "none"));
  val _ = FH.check "the host premise ring R from q R and its views" (is_some host);
\<close>

concept_instance (in ring) hq: ring = "\<S>"
  if r: "q \<S>" and a: "comm_group (ring.add \<S>)" and m: "monoid (ring.monoid \<S>)"
  .

text \<open>So the instance's iff has no conjunct ring S: the host is entailed\<close>

lemma "ring (ring.hq S) \<longleftrightarrow> q S \<and> comm_group (ring.add S) \<and> monoid (ring.monoid S)"
  by (rule ring.hq)

text \<open>On the level of a block; a deletion of the rule there, which is a declaration of the theory,
  takes the product from the level too\<close>

context notes cg12 [extract_concepts] and m12 [extract_concepts] and aq12 [extract_concepts]
begin
ML \<open>
  val product12 = "A \<Longrightarrow> comm_group (ring.add c12) \<Longrightarrow> monoid (ring.monoid c12) \<Longrightarrow> ring c12";
  val _ = FH.check "a block: the product on the level" (RP.has \<^context> "ring c12" product12);
\<close>
lemma "A \<Longrightarrow> ring c12" by concept_fact
declare ringI_q [concept_extraction del]
ML \<open>
  val _ = FH.check "ringI_q deleted in the block: the product gone from the level"
    (not (RP.has \<^context> "ring c12" product12));
\<close>
end

end
