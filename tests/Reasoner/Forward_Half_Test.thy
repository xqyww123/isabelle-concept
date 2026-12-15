(*The forward half (31 of CONCEPT_DESIGN_B_REASONING.md): the rows of introduction rules about an
  arbitrary structure that only activation reads (31.3, 31.6), and their deletion; a refusal by
  the path, which is not a use (31.4); and the one walk of a D s in a traversal (31.7).  Each
  check is an assertion; what is checked goes to forward_half_test.out next to this theory*)
theory Forward_Half_Test
  imports Concept.Concept
begin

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

section \<open>A node equation changes the part in the facing premise (31.3)\<close>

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
    val _ = FH.check "the node equation changes the form of the first fact"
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

text \<open>The item group Extra of with_x is on no part, so that each use of dx stores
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

end
