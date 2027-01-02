(*tests of the command concept_instance on the reasoner: what concept_fact knows of an instance
  that the command declares*)
theory Core_Test_Reasoner
  imports Core_Test3
begin

section \<open>The rule of an instance is in the intro table\<close>

text \<open>An instance without parameters and without conditions: its fact.\<close>

lemma "monoid zint" by concept_fact
lemma "group zg" by concept_fact
lemma "comm_group zadd" by concept_fact

text \<open>With the rules of the concepts: the part of a major parent, and the parent of a
  refinement.\<close>

lemma "monoid (group.monoid zg)" by concept_fact
lemma "group zadd" by concept_fact

text \<open>An instance with a condition: the rule from its condition.\<close>

lemma "monoid (capped 3)" by concept_fact
lemma "0 \<le> n \<Longrightarrow> monoid (capped n)" by concept_fact

text \<open>An instance in a concept: the rule from the predicate of the host and the conditions.\<close>

lemma "concept (group.sub G H) \<Longrightarrow> group (group.sub G H)" by concept_fact

text \<open>A member that defines no constant: its fact.\<close>

lemma "comm_group z.group" by concept_fact


section \<open>The facts of an instance\<close>

text \<open>From concept x as a premise of the goal: the declared concept, and the predicate of the
  host, by ambient.\<close>

lemma "concept (capped n) \<Longrightarrow> monoid (capped n)" by concept_fact
lemma "concept (group.sub G H) \<Longrightarrow> group G" by concept_fact


section \<open>The theorem of an instance is activated\<close>

text \<open>The theorem from concept x to the declared concept is taken apart.  A part that the
  selector Simpset moves is in the table as the rule of the view on x, under the declared
  concept (26 of CONCEPT_DESIGN_B_REASONING.md): for the instance cond, whose part is zint, the
  statement monoid zint under group (cond b).\<close>

ML \<open>
  val entries = Concept_Reasoner.entries_for \<^context> \<^prop>\<open>monoid zint\<close>;
  val _ = \<^assert> (entries |> exists (fn {rule, ...}: Concept_Reasoner.entry =>
    (case Thm.prems_of rule of
      [prem] =>
        (case try HOLogic.dest_Trueprop prem of
          SOME (Const (c, _) $ (Const (x, _) $ _)) =>
            c = \<^const_name>\<open>group\<close> andalso x = \<^const_name>\<open>cond\<close>
        | _ => false)
    | _ => false)));
\<close>


section \<open>The two stages of the command\<close>

text \<open>A rule one of whose premises is a goal under construction is not used.  The concept
  assumes a concept of the part of its major parent, so the intro table has the rule
  cgrp ?S ==> comm_monoid (group.monoid ?S).  The instance has all its fields from zg, of its
  own type: the statement cgrp zg has no rule, so it is under construction with the goal.
  What the concept says of the part, comm_monoid (group.monoid zg), has that rule alone, whose
  premise is cgrp zg: it is taken apart, and the user gets commutativity.  What it says of
  its parent, group zg, and what comm_monoid says of its parent have rules that can be used:
  the second stage proves them.\<close>

concept 'a cgrp = "'a group" + assumes cm: "comm_monoid (group.monoid \<S>)"

text \<open>A rule that the completion made by giving a variable of a rule the term of an instance is
  not counted.  The equation of same with its source, group.monoid (group.same ?S) =
  group.monoid ?S, gives the rule of cgrp at group.same ?S, which has the premise
  cgrp (group.same ?S); that rule matches comm_monoid (group.monoid zg), but its depth record is
  closed; nothing gives its premise, so concept_fact does not prove the goal, which is still
  taken apart.\<close>

ML \<open>
  val thy = \<^theory>;
  val goal = \<^prop>\<open>comm_monoid (group.monoid zg)\<close>;
  fun on_same h =
    (case try HOLogic.dest_Trueprop h of
      SOME (Const (c, _) $ (Const (s, _) $ _)) =>
        c = \<^const_name>\<open>cgrp\<close> andalso s = \<^const_name>\<open>group.same\<close>
    | _ => false);
  val narrowed =
    Concept_Reasoner.entries_for \<^context> goal
    |> filter (fn {rule, ...}: Concept_Reasoner.entry => exists on_same (Thm.prems_of rule));
  val _ = \<^assert> (not (null narrowed));
  val _ = narrowed |> List.app (fn {rule, ...} =>
    \<^assert>
      (case Concept_Reasoner.entry_note thy (Concept_Reasoner.rule_prop rule) of
        SOME (SOME {record = SOME {closed, ...}, ...}, _) => closed
      | _ => false));
  val _ = \<^assert> (Concept_Search.has_applicable_rule \<^context> [] goal);
  val _ =
    \<^assert> (not (Concept_Search.has_applicable_rule \<^context> [\<^prop>\<open>cgrp zg\<close>] goal));
\<close>

concept_instance zcg: cgrp = zg (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

lemma "cgrp zcg" by concept_fact
lemma "comm_monoid (group.monoid zcg)" by concept_fact


section \<open>A rule whose premise is a goal under construction, on groups and rings\<close>

text \<open>The examples of the plan of zone C (5.1, step 4): the obligation on the commutative monoid
  has a rule whose premise is a goal under construction, which cannot be used; it is
  constructed, its monoid is closed by the rule of the view, and the user proves only
  commutativity.  That goal is the goal at the top in ic and rs; in rs2 and csub it is the
  statement on the source, which has no rule.  Each first asserts that the rule is there and
  that this goal alone blocks it.  They come before cgrp2 below: its rule can be used on
  comm_monoid (group.monoid ic.group), which would then be left as it is (zcg2).  rgm is the ringm of Core_Test_View_Source, which this theory does not
  import: a ring whose major parent is the multiplicative monoid, the additive group a view.\<close>

concept 'a rgm = "'a monoid" + add: "'a comm_group" where carrier = carrier
concept 'a crgm = "'a rgm" + assumes rcm: "comm_monoid (rgm.monoid \<S>)"

text \<open>int: group, then int: comm_group, with no member of the monoid in the family.\<close>

concept_family ic

concept_instance ic: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  by (auto simp: algebra_simps)

ML \<open>
  val _ =
    \<^assert> (Concept_Search.has_applicable_rule \<^context> []
      \<^prop>\<open>comm_monoid (group.monoid ic.group)\<close>);
  val _ =
    \<^assert> (not (Concept_Search.has_applicable_rule \<^context> [\<^prop>\<open>cgrp ic.group\<close>]
      \<^prop>\<open>comm_monoid (group.monoid ic.group)\<close>));
\<close>

concept_instance ic: cgrp
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

text \<open>The same on rings: int: cring after int.ring, with no int.monoid.\<close>

concept_family rs

concept_instance rs: rgm
  where carrier = "UNIV :: int set" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)
    add.mult = "(+)" (transparent)  add.one = "0" (transparent)  add.inv = "uminus" (transparent)
  by (auto simp: algebra_simps)

ML \<open>
  val _ =
    \<^assert> (Concept_Search.has_applicable_rule \<^context> []
      \<^prop>\<open>comm_monoid (rgm.monoid rs.rgm)\<close>);
  val _ =
    \<^assert> (not (Concept_Search.has_applicable_rule \<^context> [\<^prop>\<open>crgm rs.rgm\<close>]
      \<^prop>\<open>comm_monoid (rgm.monoid rs.rgm)\<close>));
\<close>

concept_instance rs: crgm
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

text \<open>A family whose members have a parameter and a condition, as the family sub of the plan:
  sub: cring continues sub.ring.  The member defines a constant, and the member that it
  continues is its source.  The view equation, whose conditions hold, first says the obligation
  of the source, comm_monoid (rgm.monoid (rs2.rgm n)); its rule has the premise crgm (rs2.rgm n),
  the statement on the source, which has no rule and so is under construction.\<close>

consts qcond :: "int \<Rightarrow> bool"

concept_family rs2

concept_instance rs2: rgm
  where carrier = "UNIV :: int set" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)
    add.mult = "(+)" (transparent)  add.one = "0" (transparent)  add.inv = "uminus" (transparent)
  if q: "qcond n"
  for n :: int
  by (auto simp: algebra_simps)

ML \<open>
  val _ =
    \<^assert> (Concept_Search.has_applicable_rule \<^context> []
      \<^prop>\<open>comm_monoid (rgm.monoid (rs2.rgm n))\<close>);
  val _ =
    \<^assert> (not (Concept_Search.has_applicable_rule \<^context> [\<^prop>\<open>crgm (rs2.rgm n)\<close>]
      \<^prop>\<open>comm_monoid (rgm.monoid (rs2.rgm n))\<close>));
  val _ =
    \<^assert> (not (Concept_Search.has_applicable_rule \<^context> [] \<^prop>\<open>crgm (rs2.rgm n)\<close>));
\<close>

concept_instance rs2: crgm
  if q: "qcond n"
  for n
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

text \<open>An instance in the commutative ring whose fields come from the opposite ring of the host,
  an instance in the ring that stands for the subring of the plan, which the condition r
  states.  r says only that the term is a ring, so the goal at the top is not closed from the
  term but taken apart, and the statement on the term blocks the rule, as in rs2.  r alone
  gives the condition of the opposite ring; the axioms of its monoid are not proved again.
  The opposite ring takes its
  additive group from the host by its values, so the user proves only the five axioms of its
  monoid.\<close>

consts qc :: "'a rgm \<Rightarrow> bool"

concept_instance (in rgm) opp: rgm
  where mult = "\<lambda>x y. monoid.mult (rgm.monoid \<S>) y x" (transparent)  others = "\<S>" (transparent)
  if q: "qc \<S>"
  apply (tactic \<open>left (5, 0) \<^context>\<close>)
  using monoid.closed[of_concept _] monoid.assoc[of_concept _] monoid.unit[of_concept _]
  by auto

ML \<open>
  val _ =
    \<^assert> (Concept_Search.has_applicable_rule \<^context> []
      \<^prop>\<open>comm_monoid (rgm.monoid (rgm.opp S))\<close>);
  val _ =
    \<^assert> (not (Concept_Search.has_applicable_rule \<^context> [\<^prop>\<open>crgm (rgm.opp S)\<close>]
      \<^prop>\<open>comm_monoid (rgm.monoid (rgm.opp S))\<close>));
  val _ =
    \<^assert> (not (Concept_Search.has_applicable_rule \<^context> [] \<^prop>\<open>crgm (rgm.opp S)\<close>));
\<close>

concept_instance (in crgm) csub: crgm = "rgm.opp \<S>" (transparent)
  if r: "rgm.opp \<S>"
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  oops


section \<open>A source of the type of the instance\<close>

text \<open>All fields from a parameter of the same type, which the condition says is a monoid: what
  the concept says of its parent is said of the parameter, where the selector Simpset closes
  concept K by the condition; the second stage proves it.  The axiom of the refinement is
  left.\<close>

concept_instance ck: comm_monoid = K (transparent)
  if K: "'a monoid"
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  oops

text \<open>The part of the major parent, which has the type of the instance, from a term.  A
  condition says that the term is a group: what the concept says of its parent is said of the
  term, and the condition proves it.  What the concept assumes of the part has no rule that
  can be used, and is taken apart: its parent has the rule of the view, and commutativity is
  left.\<close>

concept_instance (in group) subcg: cgrp
  where group = "group.sub \<S> H" (transparent)
  if subgroup: "group (group.sub \<S> H)"
  for H
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  oops

text \<open>Without that condition nothing says that the term is a structure: the equation of the
  instance with it does not hold in the obligation, and everything is taken apart into the
  axioms on the fields: five of a monoid, two of a group, and commutativity.\<close>

concept_instance (in group) subcg: cgrp
  where group = "group.sub \<S> H" (transparent)
  for H
  apply (tactic \<open>left (8, 0) \<^context>\<close>)
  oops

text \<open>A rule whose premise is the subgoal itself cannot be used, and the subgoal is taken apart:
  only commutativity is left.  The question is asked of the beta-eta normal form of the subgoal,
  so the answer is the same where the value of the part is written eta-long.\<close>

axiomatization swp :: "(nat \<Rightarrow> 'a) \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> 'a group"
  where swp_r: "comm_monoid (group.monoid (swp E F)) \<Longrightarrow> comm_monoid (group.monoid (swp F E))"

declare swp_r [concept_intro]

concept_instance zsw: cgrp = "swp F F" (transparent) if g: "group (swp F F)" for F
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  oops

concept_instance zsw: cgrp = "swp (\<lambda>n. F n) (\<lambda>n. F n)" (transparent)
  if g: "group (swp (\<lambda>n. F n) (\<lambda>n. F n))" for F
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  oops

text \<open>A subgoal that has a rule which the second stage cannot use to the end stays as it is.
  Another concept assumes the same of the part, so comm_monoid (group.monoid zh) has a second
  rule, cgrp2 ?S ==> comm_monoid (group.monoid ?S), whose premise cgrp2 zh is no goal under
  construction: the rule can be used, the subgoal is left to the second stage, which does
  not prove it.\<close>

concept 'a cgrp2 = "'a group" + assumes cm2: "comm_monoid (group.monoid \<S>)"

concept_instance zh: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  by (auto simp: algebra_simps)

concept_instance zcg2: cgrp = zh (transparent)
  apply (tactic \<open>left (1, 1) \<^context>\<close>)
  apply (tactic \<open>mentions \<^context> "comm_monoid (group.monoid zh)"\<close>)
  oops

text \<open>On zg the same declaration leaves nothing: the instance zcg above has zg as its source,
  and what its fact gives of its part is known of that part of zg.\<close>

concept_instance zcg3: cgrp = zg (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

text \<open>The second stage searches at effective distance 0: no condition that it leaves comes of an
  unsafe rule.  On zd the part has an unsafe rule with a condition: the subgoal stays as it is,
  where a search without the limit would leave dcu.  On zd2 the rule is safe: its condition is
  left.\<close>

concept_instance zd: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  by (auto simp: algebra_simps)

concept_instance zd2: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  by (auto simp: algebra_simps)

definition dcu :: bool where "dcu \<longleftrightarrow> comm_monoid (group.monoid zd)"
definition dcs :: bool where "dcs \<longleftrightarrow> comm_monoid (group.monoid zd2)"

lemma dcu_rule [concept_intro]: "dcu \<Longrightarrow> comm_monoid (group.monoid zd)"
  by (simp add: dcu_def)

lemma dcs_rule [concept_intro!]: "dcs \<Longrightarrow> comm_monoid (group.monoid zd2)"
  by (simp add: dcs_def)

concept_instance zcd: cgrp = zd (transparent)
  apply (tactic \<open>left (1, 1) \<^context>\<close>)
  apply (tactic \<open>mentions \<^context> "comm_monoid (group.monoid zd)"\<close>)
  oops

concept_instance zcd2: cgrp = zd2 (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  apply (tactic \<open>mentions \<^context> "dcs"\<close>)
  oops

section \<open>The host premise of an instance in a concept\<close>

text \<open>The rule of an instance whose conditions give the predicate of the host is in the intro
  table.  That it is without the premise on the host is told by the equivalence of group.part
  in Core_Test2 and by the number of premises below.\<close>

lemma "group (group.sub G H) \<Longrightarrow> H \<noteq> {} \<Longrightarrow> group (group.part G H)" by concept_fact

text \<open>The part of the major parent from the host, and a condition that gives the predicate of
  the host: the table of premises is without the host, and the type layer still gets the
  implication from the instance to the host, by ambient.\<close>

context group begin
concept_instance at_sub: "'a pointed"
  where monoid = "\<S>" (transparent)  pt = "monoid.one (group.monoid \<S>)" (transparent)
  if s: "group (group.sub \<S> H)"
  for H
  using group_axiom by (simp add: group.monoid monoid.unit)
end

ML \<open>
  val thy = \<^theory>;
  val {premises, ...} = the (Concept_Type.get_instance thy \<^const_name>\<open>group.at_sub\<close>);
  val _ = \<^assert> (length premises = 1);
  val _ = \<^assert> (destruction_names thy \<^const_name>\<open>group.at_sub\<close> = ["ambient", "s"]);
  val _ = \<^assert> (exists (is_some o #forward) (sources thy \<^const_name>\<open>group.at_sub\<close>));
\<close>

text \<open>The user writes the predicate of the host as a condition: the table has that condition
  alone, and both destruction lemmas are there.\<close>

concept_instance (in group) own: "'a group"
  where monoid = "\<S>" (transparent)  inv = "group.inv \<S>" (transparent)
  if g: "group \<S>"
  apply (tactic \<open>left (2, 0) \<^context>\<close>)
  by (simp_all add: group.inv_closed group.l_inv g)

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (destruction_names thy \<^const_name>\<open>group.own\<close> = ["ambient", "g"]);
\<close>

lemma "group (group.own G) \<longleftrightarrow> group G" by (rule group.own)
lemma "concept (group.own G) \<Longrightarrow> group G" by (rule group.own.ambient)
lemma "concept (group.own G) \<Longrightarrow> group G" by (rule group.own.g)

text \<open>Conditions that are no concept facts do not give it: the table has the host.\<close>

ML \<open>
  val thy = \<^theory>;
  val _ = \<^assert> (hd (destruction_names thy \<^const_name>\<open>group.sub\<close>) = "ambient");
  val {premises, ...} = the (Concept_Type.get_instance thy \<^const_name>\<open>group.sub\<close>);
  val _ = \<^assert> (length premises = 5);
  val {premises, ...} = the (Concept_Type.get_instance thy \<^const_name>\<open>group.part\<close>);
  val _ = \<^assert> (length premises = 2);
  val {premises, ...} = the (Concept_Type.get_instance thy \<^const_name>\<open>group.own\<close>);
  val _ = \<^assert> (length premises = 1);
\<close>


section \<open>A part without a structure\<close>

text \<open>A part given by a term of which nothing says that it is a structure: the equation of
  the part with its source does not hold in the obligation, and the part is taken apart into
  the axioms on the fields.\<close>

concept_instance loose: "'a marked"
  where group = "group.sub G H" (transparent)  mark = "monoid.one (group.monoid G)" (transparent)
  for G H
  apply (tactic \<open>left (7, 0) \<^context>\<close>)
  oops


section \<open>The equations of rewrites complete the intro table\<close>

text \<open>A rule of the user says a concept of a term with the constant wrap at its head.  An
  instance declares an equation whose left side is such a term on the instance.  The rule at
  that term is stored once more as the equation writes it, so that a goal written with the
  right side finds it: nothing else gives that goal.\<close>

definition wrap :: "'a monoid \<Rightarrow> nat \<Rightarrow> 'a monoid" where "wrap M n = M"
definition wrap2 :: "'a monoid \<Rightarrow> 'a monoid" where "wrap2 M = M"

lemma wrap_monoid [concept_intro]: "monoid M \<Longrightarrow> monoid (wrap M n)" by (simp add: wrap_def)

ML \<open>
  (*whether the table has an entry for the goal with exactly two premises, the first concept of
    c applied to one argument; the second is the premise of wrap_monoid*)
  fun under_concept ctxt c goal =
    Concept_Reasoner.entries_for ctxt goal |> exists (fn {rule, ...}: Concept_Reasoner.entry =>
      (case Thm.prems_of rule of
        [first, _] =>
          (case try HOLogic.dest_Trueprop first of
            SOME (Const (c', _) $ (Const (x, _) $ _)) =>
              c' = \<^const_name>\<open>concept\<close> andalso x = c
          | _ => false)
      | _ => false));
\<close>

concept_instance zw: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites e: "wrap zw 1 = wrap2 zw"
  by (auto simp: algebra_simps wrap_def wrap2_def)

lemma "monoid (wrap2 zw)" by concept_fact

text \<open>Such a rule alone is not counted by the first stage: monoid (wrap2 zw) has only the rule
  that the equation of zw gave at zw, whose depth record is closed.  The first stage then tries
  concept_fact without conditions, which proves it: a declaration that takes wrap2 zw as its
  monoid leaves only the axioms of the group, and one that takes all its fields from wrap2 zw
  leaves nothing (ga is left unfinished: it would give gw a rule to use).\<close>

ML \<open>
  \<^assert> (not (Concept_Search.has_applicable_rule \<^context> [] \<^prop>\<open>monoid (wrap2 zw)\<close>))
\<close>

concept_instance ga: monoid = "wrap2 zw" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  oops

concept_instance gw: group
  where monoid = "wrap2 zw" (transparent)  inv = "uminus" (transparent)
  apply (tactic \<open>left (2, 0) \<^context>\<close>)
  by (auto simp: algebra_simps wrap2_def)

text \<open>A member that defines no constant states its concept of the member that it continues, a
  structure that exists: where concept_fact proves that without conditions, nothing is left.
  Here an earlier instance has given the group of zk as its commutative group.\<close>

concept_family zk

concept_instance zk: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  by (auto simp: algebra_simps)

concept_instance zkr: rgm
  where carrier = "UNIV :: int set" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)  add = zk.group (transparent)
  by (auto simp: algebra_simps)

lemma "comm_group zk.group" by concept_fact

concept_instance zk: comm_group
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

text \<open>A rule that the completion made without giving values is counted: the rule of the user on
  wrap wq.monoid 1 is rewritten as it stands by the equation of wq.\<close>

concept_family wq

concept_instance wq: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

lemma [concept_intro]: "monoid (wrap wq.monoid 1)" by concept_fact

concept_instance wq: comm_monoid
  rewrites e: "wrap wq.monoid 1 = wrap2 wq.monoid"
  by (auto simp: algebra_simps wrap_def wrap2_def)

ML \<open>
  \<^assert> (Concept_Search.has_applicable_rule \<^context> [] \<^prop>\<open>monoid (wrap2 wq.monoid)\<close>)
\<close>

text \<open>An instance with a condition: its stored equation has concept of the instance in front,
  and so has what the rule gives through it.\<close>

concept_instance cw: monoid
  where carrier = "{0..n}" (transparent)  mult = "max" (transparent)  one = "0" (transparent)
  rewrites e: "wrap (cw n) 1 = wrap2 (cw n)"
  if nonneg: "0 \<le> n"
  for n :: int
  using nonneg by (auto simp: max_def wrap_def wrap2_def)

lemma "concept (cw n) \<Longrightarrow> monoid (wrap2 (cw n))" by concept_fact

ML \<open>
  val _ =
    \<^assert> (under_concept \<^context> \<^const_name>\<open>cw\<close> \<^prop>\<open>monoid (wrap2 (cw n))\<close>);
\<close>

text \<open>The same for a member that defines no constant.  On a member without a condition its
  stored equation has no premise: the rule at wrap wa.monoid 1 is stored as it is.  On a member
  with a condition its stored equation has concept of that member in front, and so has what the
  rule gives through it.\<close>

concept_family wa

concept_instance wa: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

concept_instance wa: comm_monoid
  rewrites e: "wrap wa.monoid 1 = wrap2 wa.monoid"
  by (auto simp: algebra_simps wrap_def wrap2_def)

lemma "monoid (wrap2 wa.monoid)" by concept_fact
ML \<open>\<^assert> (Thm.no_prems @{thm wa.comm_monoid.e})\<close>

concept_family wb

concept_instance wb: monoid
  where carrier = "{0..n}" (transparent)  mult = "max" (transparent)  one = "0" (transparent)
  if nonneg: "0 \<le> n"
  for n :: int
  using nonneg by (auto simp: max_def)

concept_instance wb: comm_monoid
  rewrites e: "wrap (wb.monoid n) 1 = wrap2 (wb.monoid n)"
  for n
  by (auto simp: max.commute wrap_def wrap2_def)

lemma "concept (wb.monoid n) \<Longrightarrow> monoid (wrap2 (wb.monoid n))" by concept_fact

text \<open>The attributes on an equation of a member that defines no constant: OF acts on the
  equation as it is proved, and the argument naming the parameter leaves with the equation
  under concept of the member that is continued.\<close>

concept_family wv

concept_instance wv: monoid
  where carrier = "{0..n}" (transparent)  mult = "max" (transparent)  one = "0" (transparent)
  if nonneg: "0 \<le> n"
  for n :: int
  using nonneg by (auto simp: max_def)

concept_instance wv: comm_monoid
  rewrites e [OF TrueI, recorded "wv.monoid n"]:
    "True \<Longrightarrow> wrap (wv.monoid n) 1 = wrap2 (wv.monoid n)"
  for n
  by (auto simp: max.commute wrap_def wrap2_def)

ML \<open>
  val stored = Thm.prop_of @{thm wv.comm_monoid.e};
  val _ =
    \<^assert> (stored aconv
      schematic_prop \<^context>
        "concept (wv.monoid ?n) \<Longrightarrow> wrap (wv.monoid ?n) 1 = wrap2 (wv.monoid ?n)");
  val _ =
    \<^assert> (hd (Recorded.get (Context.Theory \<^theory>)) =
      (\<^Const>\<open>wv.monoid\<close> $ Var (("n", 0), \<^typ>\<open>int\<close>), stored));
\<close>

ML \<open>
  val _ =
    \<^assert> (under_concept \<^context> \<^const_name>\<open>wb.monoid\<close>
      \<^prop>\<open>monoid (wrap2 (wb.monoid n))\<close>);
\<close>

text \<open>The same for an instance in a concept with a condition: concept of the instance in front,
  and not the host, as the context of the declaration is built from the theory (plan of zone C,
  5.1, step 7).\<close>

concept_instance (in monoid) mwp: monoid = "\<S>" (transparent)
  rewrites e: "wrap (monoid.mwp \<S>) 1 = wrap2 (monoid.mwp \<S>)"
  if fin: "finite (monoid.carrier \<S>)"
  by (simp add: wrap_def wrap2_def)

ML \<open>
  val _ =
    \<^assert> (under_concept \<^context> \<^const_name>\<open>monoid.mwp\<close>
      \<^prop>\<open>monoid (wrap2 (monoid.mwp (M :: int monoid)))\<close>);
\<close>

section \<open>The hook Concept_Instance.Declared: called for each instance, a member too\<close>

text \<open>The hook gets the whole name of the instance (a.D for a member that defines no
  constant), the binding of its facts, the theorem that gives its concept fact, and whether
  an equation of rewrites was kept. It runs after the equations are stored: the copies of the
  import use them.\<close>

ML \<open>
structure Declared_Log = Theory_Data
  (type T = (string * string * bool * thm) list val empty = [] val merge = #1);
\<close>

setup \<open>
  Context.theory_map (Concept_Instance.Declared.add 0
    (fn {name, binding, theorem, has_rewrites} => fn lthy =>
      let
        val thy = Proof_Context.theory_of lthy;
        val _ = \<^assert> (not has_rewrites orelse Global_Theory.defined_fact thy
          (Sign.full_name thy (Binding.qualify_name true binding "rewrites")));
      in
        lthy |> Local_Theory.raw_theory
          (Declared_Log.map (cons (name, Binding.long_name_of binding, has_rewrites, theorem)))
      end))
\<close>

concept_family wc

concept_instance wc: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites e: "wrap wc.monoid 1 = wrap2 wc.monoid"
  by (auto simp: algebra_simps wrap_def wrap2_def)

concept_instance wc: comm_monoid
  by (auto simp: algebra_simps)

concept_family wd

concept_instance wd: monoid
  where carrier = "{0..n}" (transparent)  mult = "max" (transparent)  one = "0" (transparent)
  if nonneg: "0 \<le> n"
  for n :: int
  using nonneg by (auto simp: max_def)

concept_instance wd: comm_monoid
  rewrites e: "wrap (wd.monoid n) 1 = wrap2 (wd.monoid n)"
  for n
  by (auto simp: max.commute wrap_def wrap2_def)

ML \<open>
  (*premises and conclusion of a theorem: concept names and the head of the structure term*)
  fun shape th =
    let
      fun dest t =
        (case HOLogic.dest_Trueprop t of
          Const (c, _) $ x => (c, #1 (dest_Const (head_of x))))
    in (map dest (Thm.prems_of th), dest (Thm.concl_of th)) end;
  val log = rev (Declared_Log.get \<^theory>);
  val concept = \<^const_name>\<open>concept\<close>;
  val _ = \<^assert> (map (fn (name, b, rewrites, th) => (name, b, rewrites, shape th)) log =
    [(\<^const_name>\<open>wc.monoid\<close>, "wc.monoid", true,
       ([(concept, \<^const_name>\<open>wc.monoid\<close>)], (\<^const_name>\<open>monoid\<close>, \<^const_name>\<open>wc.monoid\<close>))),
     ("wc.comm_monoid", "wc.comm_monoid", false,
       ([], (\<^const_name>\<open>comm_monoid\<close>, \<^const_name>\<open>wc.monoid\<close>))),
     (\<^const_name>\<open>wd.monoid\<close>, "wd.monoid", false,
       ([(concept, \<^const_name>\<open>wd.monoid\<close>)], (\<^const_name>\<open>monoid\<close>, \<^const_name>\<open>wd.monoid\<close>))),
     ("wd.comm_monoid", "wd.comm_monoid", true,
       ([(concept, \<^const_name>\<open>wd.monoid\<close>)],
        (\<^const_name>\<open>comm_monoid\<close>, \<^const_name>\<open>wd.monoid\<close>)))]);
\<close>

section \<open>The names of instances in a concept\<close>

text \<open>The same checks of names in a later theory than that of the concept.  The fact of an
  instance in a concept is under the name of the concept: with the name of a fact that the
  declaration of the concept made, the approved error in the theory of the concept; in a later
  theory the approved warning, an error in strict mode.\<close>

ML \<open>
  val thy = \<^theory>;
  fun error_of s = complaint thy ("concept_instance " ^ s);
  val fields = " where carrier = \"UNIV :: int set\"  mult = \"(+)\"  one = \"0\"";
  val _ = check (error_of ("(in marked) group: monoid" ^ fields))
    "You cannot name an instance as \"group\"⌂ as it is the name of a concept";
  val _ = check (error_of ("(in holder) part: monoid" ^ fields))
    "The constant name \"part\" is already bound to the constant holder.part";
  val _ = check (error_of ("(in marked) free: monoid" ^ fields)) "no error";

  val (msg, warnings) =
    capturing "The theorem name" error_of ("(in group) equality: monoid" ^ fields);
  val _ = check msg "no error";
  val _ = check (cat_lines warnings)
    "The theorem name \"equality\"⌂ hides the existing fact group.equality⌂";
  val strict =
    complaint thy ("declare [[concept_strict_mode]]\nconcept_instance (in group) equality: monoid" ^ fields);
  val _ = check strict
    ("The theorem name \"equality\"⌂ hides the existing fact group.equality⌂\n" ^
      "Please use a different name");
\<close>

concept 'a pk = "'a monoid" + pk_mark :: 'a

ML \<open>
  val thy = \<^theory>;
  val fields = " where carrier = \"UNIV :: int set\"  mult = \"(+)\"  one = \"0\"";
  val msg = complaint thy ("concept_instance (in pk) equality: monoid" ^ fields);
  val _ =
    if String.isPrefix "The name \"equality\"" (#1 (marks msg)) then ()
    else error ("Unexpected text:\n" ^ msg);
\<close>

section \<open>The goal at the top of an instance taken whole from a source of its own type\<close>

text \<open>It is closed from the source where concept_fact proves the same concept of the source
  without conditions, and taken apart as before where it does not.\<close>

text \<open>The plain aliases are zg3 and zm2 (Core_Test2).  A source whose equation has the premise
  concept u for u not the source: group.monoid (cond b), with u = cond b, whose hidden field is
  not True.\<close>

concept_instance cm: monoid = "cond b" (transparent)
  for b
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

ML \<open>\<^assert> (member (op aconv)
  (Thm.prems_of (the (Concept_Type.source_equation \<^context> \<^term>\<open>cm p\<close>)))
  \<^prop>\<open>concept (cond p)\<close>)\<close>

concept_family m

concept_instance m: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  by (auto simp: algebra_simps)

concept_instance m: comm_monoid
  by (auto simp: algebra_simps)

concept_instance zcm: comm_monoid where monoid = m.monoid (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance zcm2: comm_monoid = m.monoid (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

text \<open>The condition of the rule of the source is closed by the simplifier: nothing is left.
  A condition that it does not close: the step is tried and fails, and the user gets the axioms
  on the values.\<close>

concept_instance cc: monoid = "capped 3" (transparent)
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_instance capq: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  if q: "qcond n"
  for n :: int
  by (auto simp: algebra_simps)

ML \<open>\<^assert> (Concept_Search.has_applicable_rule \<^context> [] \<^prop>\<open>monoid (capq n)\<close>)\<close>

concept_instance cc2: monoid = "capq n" (transparent)
  for n
  apply (tactic \<open>left (3, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

text \<open>comm_group zg has no rule that can be used on it (a rule of a refinement such as
  acg ?S \<Longrightarrow> comm_group ?S is not one on zg): the step is tried and fails, comm_group zg is a goal
  under construction, and the user gets commutativity.\<close>

ML \<open>\<^assert> (not (Concept_Search.has_applicable_rule \<^context> [] \<^prop>\<open>comm_group zg\<close>))\<close>

concept_instance zadd3: comm_group = zg (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  by (auto simp: algebra_simps)

text \<open>A member of a family whose obligation has the premise that the member it continues holds:
  the goal at the top is closed under that premise from a condition that says the same of the
  source; the statement on the continued member is proved by the second stage as before.  The
  same member without that condition (family sr): the user gets commutativity, and the condition
  closed of the statement on the continued member.\<close>

concept_family sq

concept_instance sq: monoid
  where carrier = "H" (transparent)  mult = "monoid.mult G" (transparent)  one = "monoid.one G" (transparent)
  if G: "'a monoid"
    and closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult G x y \<in> H"
    and one_in: "monoid.one G \<in> H"
    and subset: "H \<subseteq> monoid.carrier G"
  for H :: "'a set"
  by (simp_all add: closed one_in subsetD[OF subset] monoid.assoc[OF G] monoid.unit[OF G])

concept_instance sq: comm_monoid
  if G: "'a comm_monoid"
    and closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult G x y \<in> H"
    and one_in: "monoid.one G \<in> H"
    and subset: "H \<subseteq> monoid.carrier G"
    and c: "comm_monoid (sq.monoid G H)"
  for H
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done

concept_family sr

concept_instance sr: monoid
  where carrier = "H" (transparent)  mult = "monoid.mult G" (transparent)  one = "monoid.one G" (transparent)
  if G: "'a monoid"
    and closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult G x y \<in> H"
    and one_in: "monoid.one G \<in> H"
    and subset: "H \<subseteq> monoid.carrier G"
  for H :: "'a set"
  by (simp_all add: closed one_in subsetD[OF subset] monoid.assoc[OF G] monoid.unit[OF G])

concept_instance sr: comm_monoid
  if G: "'a comm_monoid"
    and closed: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> monoid.mult G x y \<in> H"
    and one_in: "monoid.one G \<in> H"
    and subset: "H \<subseteq> monoid.carrier G"
  for H
  apply (tactic \<open>left (2, 0) \<^context>\<close>)
   apply (simp add: subsetD[OF subset] comm_monoid.mcomm[OF G])
  by (simp add: closed)

section \<open>Equal subgoals after the second stage\<close>

text \<open>The second stage proves monoid (capq 5) and monoid (capq2 5), each by the rule of its
  instance, and each leaves the condition qcond 5: the user gets it once.\<close>

concept_instance capq2: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(*)" (transparent)  one = "1" (transparent)
  if q: "qcond n"
  for n :: int
  by (auto simp: algebra_simps)

concept 'a qpair = carrier :: "'a set" + n :: int
  + assumes a: "monoid (capq n)" and b: "monoid (capq2 n)"

concept_instance qp5: qpair where carrier = "UNIV :: nat set" (transparent)  n = 5 (transparent)
  apply (tactic \<open>left (1, 0) \<^context>\<close>)
  apply (tactic \<open>mentions \<^context> "qcond 5"\<close>)
  oops

section \<open>A concept fact inside a conjunction of a premise of an equation of rewrites\<close>

text \<open>The approved warning, at the equation; in strict mode the same text with cannot, as an
  error.  A premise that is a concept fact as a whole, a
  conjunction without one, and a concept fact under an implication get nothing.\<close>

ML \<open>
  val thy = \<^theory>;
  val fields = " where carrier = \"UNIV :: int set\"  mult = \"(+)\"  one = \"0\"";
  fun declared name equation =
    "concept_instance " ^ name ^ ": monoid" ^ fields ^ "\n  rewrites \"" ^ equation ^ "\"";
  fun warnings_of text = capturing "The rewriting" (complaint thy) text;

  val (msg, warnings) =
    warnings_of (declared "zj1" "comm_group K \<and> 0 < j \<Longrightarrow> wrap zj1 j = wrap2 zj1");
  val _ = check msg "no error";
  val _ = check (cat_lines warnings)
    ("The rewriting \"comm_group K \<and> 0 < j \<Longrightarrow> wrap zj1 j = wrap2 zj1\"⌂ should not have " ^
      "the concept fact \"comm_group K\" inside a conjunction. Please write it as a premise of its own");
  val _ = \<^assert> (maps places_of warnings = ["2"]);

  val (msg, warnings) =
    warnings_of
      (declared "zj2" "comm_group K \<and> (concept zint \<and> 0 < j) \<Longrightarrow> wrap zj2 j = wrap2 zj2");
  val _ = check msg "no error";
  val _ = check (cat_lines warnings)
    ("The rewriting \"comm_group K \<and> (concept zint \<and> 0 < j) \<Longrightarrow> wrap zj2 j = wrap2 zj2\"⌂ " ^
      "should not have the concept facts \"comm_group K\" and \"concept zint\" inside a " ^
      "conjunction. Please write each as a premise of its own");

  val _ =
    check
      (complaint thy
        ("declare [[concept_strict_mode]]\n" ^
          declared "zj3" "comm_group K \<and> 0 < j \<Longrightarrow> wrap zj3 j = wrap2 zj3"))
      ("The rewriting \"comm_group K \<and> 0 < j \<Longrightarrow> wrap zj3 j = wrap2 zj3\"⌂ cannot have " ^
        "the concept fact \"comm_group K\" inside a conjunction. Please write it as a premise of its own");

  (*the same concept fact in two premises is named once*)
  val (msg, warnings) =
    warnings_of
      (declared "zj5" "comm_group K \<and> 0 < j \<Longrightarrow> comm_group K \<and> j < 5 \<Longrightarrow> wrap zj5 j = wrap2 zj5");
  val _ = check msg "no error";
  val _ = check (cat_lines warnings)
    ("The rewriting \"comm_group K \<and> 0 < j \<Longrightarrow> comm_group K \<and> j < 5 \<Longrightarrow> wrap zj5 j = wrap2 zj5\"⌂ " ^
      "should not have the concept fact \"comm_group K\" inside a conjunction. Please write it as a " ^
      "premise of its own");

  val (msg, warnings) =
    warnings_of
      (declared "zj4"
        "comm_group K \<Longrightarrow> 0 < j \<and> j < 5 \<Longrightarrow> (comm_group K \<longrightarrow> 0 < j) \<and> j < 5 \<Longrightarrow> wrap zj4 j = wrap2 zj4");
  val _ = check msg "no error";
  val _ = check (cat_lines warnings) "";
\<close>


section \<open>The item rules of a concept at an instance\<close>

text \<open>C.item_rules has no copy at an instance, where an exported lemma of C has one.  The lemma
  is an implication so that its copy at ctw, where a and b are the same, is not trivial: a trivial
  copy gets no name.\<close>

concept 'a ctwin = a :: "'a group" + b :: "'a group" + assumes ab: "cgrp a \<and> cgrp b"

lemma (in ctwin) ctwin_same [concept_export]: "ctwin.a \<S> = ctwin.b \<S> \<longrightarrow> ctwin.a \<S> = ctwin.b \<S>"
  by simp

concept_instance ctw: ctwin where a = zcg (transparent)  b = zcg (transparent)
  using zcg by simp

ML \<open>
  val ctxt = \<^context>;
  val _ = \<^assert> (length (Proof_Context.get_thms ctxt "ctwin.item_rules") = 2);
  val _ = \<^assert> (can (Proof_Context.get_thms ctxt) "ctw.ctwin_same");
  val _ = \<^assert> (not (can (Proof_Context.get_thms ctxt) "ctw.item_rules"));
  val _ = \<^assert> (not (can (Proof_Context.get_thms ctxt) "ctw.ctwin.item_rules"));
  (*the import copies the notes of ctwin: the exported lemma is one, no item rule is*)
  val notes = Concept_Import.notes_of \<^theory> \<^const_name>\<open>ctwin\<close>;
  val items = map Concept_Reasoner.rule_prop (Proof_Context.get_thms ctxt "ctwin.item_rules");
  val _ = \<^assert> (exists (fn {binding, marked, ...}: Concept_Import.note =>
    marked andalso Option.map Binding.name_of binding = SOME "ctwin_same") notes);
  val _ = \<^assert> (not (exists (fn {rule, ...}: Concept_Import.note =>
    member (op aconv) items (Concept_Reasoner.rule_prop rule)) notes));
\<close>


section \<open>A subgoal under a parameter in the first stage\<close>

text \<open>An item rule over a parameter gives the obligation of mg the subgoal
  \<open>\<And>i. monoid (mcomp (mg n) i)\<close>, whose value is the abstraction \<open>\<lambda>i. capn n i\<close>.  The first
  stage asks whether a rule can be used on its conclusion with the parameter fixed: the rule of
  capn can, so the second stage proves it.  The question was asked of the conclusion with the
  parameter a loose bound variable before, and the command failed.\<close>

concept 'a mgraded = mcomp :: "nat \<Rightarrow> 'a monoid" + assumes mc: "monoid (mcomp i)"

concept_instance capn: monoid
  where carrier = "{0..int n + int i}" (transparent)  mult = "max" (transparent)  one = "0 :: int" (transparent)
  for n i :: nat
  by (auto simp: max_def)

concept_instance mg: mgraded where mcomp = "\<lambda>i. capn n i" (transparent) for n :: nat
  apply (tactic \<open>left (0, 0) \<^context>\<close>)
  done


section \<open>The declarations as they are written\<close>

text \<open>What print_concept and the search read of a declaration, by the name of the instance:
  the host, the concept declared with its type arguments, the if clauses (a structure clause
  by the concept as it is written, a proposition as it is read, with its \<open>\<And>\<close>) and
  the for variables, in the order written, over the parameters of the instance.\<close>

ML \<open>
  val thy = \<^theory>;
  fun declared name =
    the (find_first (fn {name = n, ...}: Concept_Instance.declared_instance => n = name)
      (Concept_Instance.declared_instances thy));
  fun params_of c = #params (the (Concept_Type.get_instance thy c));
  (*the term is over the parameters of the instance c*)
  fun over c t = subset (op aconv) (map Free (Term.add_frees t []), params_of c);
  fun is_all (Const (\<^const_name>\<open>Pure.all\<close>, _) $ _) = true
    | is_all _ = false;
  val monoid = \<^const_name>\<open>Core_Test.monoid\<close>;
  val group = \<^const_name>\<open>Core_Test.group\<close>;
  val comm_monoid = \<^const_name>\<open>Core_Test3.comm_monoid\<close>;
  val comm_group = \<^const_name>\<open>Core_Test2.comm_group\<close>;
  val pointed = \<^const_name>\<open>Core_Test2.pointed\<close>;

  (*where clauses alone, global; the theory and the position of the name*)
  val {name, theory, pos, host, concept, if_, for_} = declared \<^const_name>\<open>zint\<close>;
  val _ = \<^assert> (name = \<^const_name>\<open>zint\<close>);
  val _ = \<^assert> (Long_Name.base_name theory = "Core_Test");
  val _ = \<^assert> (Option.map (String.isSuffix "Core_Test.thy") (Position.file_of pos) = SOME true);
  val _ = \<^assert> (concept = ([\<^typ>\<open>int\<close>], monoid));
  val _ = \<^assert> (is_none host andalso null if_ andalso null for_);

  (*a proposition clause and a for variable*)
  val {if_, for_, ...} = declared \<^const_name>\<open>capped\<close>;
  val _ =
    \<^assert> (case if_ of
      [("nonneg", Concept_Instance.Proposition_Clause prop)] =>
        prop aconv \<^prop>\<open>0 \<le> (n :: int)\<close>
    | _ => false);
  val _ = \<^assert> (for_ = [\<^term>\<open>n :: int\<close>]);

  (*a structure clause: the concept and its type arguments as written; the for variable after*)
  val {concept, if_, for_, ...} = declared \<^const_name>\<open>opp\<close>;
  val _ = \<^assert> (concept = ([\<^typ>\<open>'a\<close>], monoid));
  val _ = \<^assert> (if_ = [("K", Concept_Instance.Structure_Clause ([\<^typ>\<open>'a\<close>], monoid))]);
  val _ = \<^assert> (for_ = [\<^term>\<open>tag :: nat\<close>]);
  (*the concept of the clause, not that of the instance*)
  val {concept, if_, ...} = declared \<^const_name>\<open>at_one\<close>;
  val _ = \<^assert> (concept = ([\<^typ>\<open>'a\<close>], pointed));
  val _ = \<^assert> (if_ = [("K", Concept_Instance.Structure_Clause ([\<^typ>\<open>'a\<close>], monoid))]);

  (*in a concept: the host, and propositions with \<And> over the host's structure*)
  val {host, concept, if_, for_, ...} = declared \<^const_name>\<open>group.sub\<close>;
  val _ = \<^assert> (host = SOME group andalso #2 concept = group);
  val _ = \<^assert> (map #1 if_ = ["closed", "one_in", "inv_in", "subset"]);
  val props = map (fn (_, Concept_Instance.Proposition_Clause p) => p | _ => error "structure") if_;
  val _ = \<^assert> (map is_all props = [true, false, true, false]);
  val _ = \<^assert> (forall (over \<^const_name>\<open>group.sub\<close>) props);
  val _ = \<^assert> (map (#1 o dest_Free) for_ = ["H"]);
  (*the host is not the concept declared*)
  val {host, concept, if_, ...} = declared \<^const_name>\<open>group.other\<close>;
  val _ = \<^assert> (host = SOME group andalso #2 concept = monoid);
  val _ = \<^assert> (if_ = [("K", Concept_Instance.Structure_Clause ([\<^typ>\<open>'a\<close>], monoid))]);

  (*a structure in an if clause: the proposition of its concept as read, in the order written*)
  val {if_, ...} = declared \<^const_name>\<open>group.part\<close>;
  val _ = \<^assert> (map #1 if_ = ["subgroup", "extra"]);
  val _ =
    \<^assert> (case if_ of
      ("subgroup", Concept_Instance.Proposition_Clause p) :: _ =>
        over \<^const_name>\<open>group.part\<close> p andalso
          (case HOLogic.dest_Trueprop p of
            Const (_, _) $ (Const (c, _) $ _ $ _) => c = \<^const_name>\<open>group.sub\<close>
          | _ => false)
    | _ => false);
  val {if_, ...} = declared \<^const_name>\<open>twice\<close>;
  val _ =
    \<^assert> (if_ =
      [("a", Concept_Instance.Proposition_Clause \<^prop>\<open>monoid zint\<close>),
       ("b", Concept_Instance.Proposition_Clause \<^prop>\<open>monoid (group.monoid zg)\<close>)]);

  (*a refinement as written, not the type it shares*)
  val {concept, if_, for_, ...} = declared \<^const_name>\<open>sq.comm_monoid\<close>;
  val _ = \<^assert> (#2 concept = comm_monoid);
  val _ = \<^assert> (map #1 if_ = ["G", "closed", "one_in", "subset", "c"]);
  val _ =
    \<^assert> (case if_ of
      ("G", Concept_Instance.Structure_Clause ([T], C)) :: _ => T = \<^typ>\<open>'a\<close> andalso C = comm_monoid
    | _ => false);
  val _ = \<^assert> (for_ = [\<^term>\<open>H :: 'a set\<close>]);

  (*members that define no constant, by their names a.D, with the concept declared*)
  val {name, host, concept, if_, for_, ...} = declared "z.comm_group";
  val _ = \<^assert> (name = "z.comm_group" andalso is_none host);
  val _ = \<^assert> (concept = ([\<^typ>\<open>int\<close>], comm_group));
  val _ = \<^assert> (null if_ andalso null for_);
  val {for_, ...} = declared "c.comm_monoid";
  val _ = \<^assert> (for_ = [\<^term>\<open>n :: int\<close>]);
\<close>

section \<open>An equation of rewrites on a view of a major parent gives the rule that it proves\<close>

text \<open>The equation rewrites the monoid part of vqf vqx, a group that no instance makes, to vqfoo.
  A fact on that part is then stored on vqfoo, where strengthening reads nothing of vqf vqx;
  the declaration has also stored concept vqfoo \<Longrightarrow> concept (vqf vqx), so the goal
  concept (vqf vqx) is proved however the fact is written.\<close>

axiomatization vqf :: "int \<Rightarrow> int group" and vqx :: int and vqfoo :: "int monoid"
    and vqm0 :: "int monoid"
  where vqf_monoid: "group.monoid (vqf vqx) = vqfoo"
    and vqm0_eq: "vqm0 = group.monoid (vqf vqx)"

concept_instance vqi: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites e: "group.monoid (vqf vqx) = vqfoo"
  by (auto simp: algebra_simps vqf_monoid)

lemma "monoid (group.monoid (vqf vqx)) \<Longrightarrow> concept (vqf vqx)" by concept_fact
lemma "monoid (group.monoid (vqf vqx)) \<Longrightarrow> monoid vqfoo" by concept_fact
lemma "monoid vqfoo \<Longrightarrow> concept (vqf vqx)" by concept_fact
lemma "monoid (group.monoid (vqf vqx)) \<Longrightarrow> concept (vqf vqx)" by (simp only: vqf_monoid)

ML \<open>
  (*the entries for the goal whose premises are exactly these, after the form*)
  fun entries_with ctxt goal prems =
    Concept_Reasoner.entries_for ctxt goal |> filter (fn {rule, ...}: Concept_Reasoner.entry =>
      eq_list (op aconv) (Thm.prems_of rule, prems));
  (*the rule: unsafe, with concept vqfoo as its only premise*)
  val _ =
    \<^assert>
      (map #safety (entries_with \<^context> \<^prop>\<open>concept (vqf vqx)\<close> [\<^prop>\<open>concept vqfoo\<close>]) =
        [Concept_Reasoner.Unsafe]);
  val _ = \<^assert> (Concept_Reasoner.sources_agree \<^theory>);
  val _ = \<^assert> (Concept_Reasoner.index_agrees \<^theory>);
\<close>

text \<open>Stored as a meta equation, after an attribute: the same.  Turned around by an attribute:
  the equation is read as it is stored.\<close>

axiomatization vqf2 vqf3 :: "int \<Rightarrow> int group"
  where vqf2_monoid: "group.monoid (vqf2 vqx) = vqfoo"
    and vqf3_monoid: "group.monoid (vqf3 vqx) = vqfoo"

concept_instance vqi2: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites e [THEN eq_reflection]: "group.monoid (vqf2 vqx) = vqfoo"
    and e3 [symmetric]: "vqfoo = group.monoid (vqf3 vqx)"
  by (auto simp: algebra_simps vqf2_monoid vqf3_monoid)

lemma "monoid (group.monoid (vqf2 vqx)) \<Longrightarrow> concept (vqf2 vqx)" by concept_fact
lemma "monoid vqfoo \<Longrightarrow> concept (vqf2 vqx)" by concept_fact
lemma "monoid (group.monoid (vqf3 vqx)) \<Longrightarrow> concept (vqf3 vqx)" by concept_fact

text \<open>An equation on bool that its attributes make a meta equation between propositions: the
  constant at the head of its left side is Trueprop, whose argument the selector Simpset rewrites
  as any such argument.  vqp has nothing to rewrite, so the equation is stored as its attributes
  leave it.\<close>

axiomatization vqp vqq :: bool
  where vqp_eq: "vqp = vqq"

concept_instance vqi3: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites e [THEN eq_reflection, THEN Meson.TruepropI]: "vqp = vqq"
  by (auto simp: algebra_simps vqp_eq)

ML \<open>
  val _ =
    \<^assert>
      (Thm.prop_of @{thm vqi3.e} aconv Logic.mk_equals (\<^prop>\<open>vqp\<close>, \<^prop>\<open>vqq\<close>));
\<close>

text \<open>A meta equation whose left side has a view with a source: the view is said of its source
  before the equation is stored, as in an equation of HOL, so that simp uses it.\<close>

concept_instance meqn: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)"  one = "0" (transparent)
  by (auto simp: algebra_simps)

concept_instance meqh: group
  where monoid = meqn (transparent)  inv = "uminus" (transparent)
  by (auto simp: meqn.mult)

concept_instance meqi: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites e [THEN eq_reflection]: "monoid.mult (group.monoid meqh) x y = x + y"
  by (auto simp: algebra_simps meqn.mult)

ML \<open>
  val _ =
    \<^assert>
      (case Thm.prop_of @{thm meqi.e} of
        Const (\<^const_name>\<open>Pure.eq\<close>, _) $ (_ $ m $ _ $ _) $ _ => m aconv \<^term>\<open>meqn\<close>
      | _ => false);
\<close>

lemma "monoid.mult (group.monoid meqh) a b = a + b" by simp

text \<open>Two equations: the first takes vqm0 to the monoid part of vqf vqx, which the equation of
  vqi takes to vqfoo.  A fact written on vqm0 gives concept (vqf vqx).\<close>

concept_instance vqi4: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites e: "vqm0 = group.monoid (vqf vqx)"
  by (auto simp: algebra_simps vqm0_eq)

lemma "monoid vqm0 \<Longrightarrow> concept (vqf vqx)" by concept_fact

text \<open>An instance with a condition on a parameter that the equation does not mention: its stored
  equation has concept (vqc ?n) in front, with ?n in no other place, which the search would
  leave schematic.  No rule is made; the selector Simpset does not rewrite with the equation
  either (its condition has a variable), so strengthening reads concept (vqf4 vqx) as before.
  Where a condition that the user wrote has ?n too, the rule is made.\<close>

axiomatization vqf4 vqf5 :: "int \<Rightarrow> int group"
  where vqf4_monoid: "group.monoid (vqf4 vqx) = vqfoo"
    and vqf5_monoid: "group.monoid (vqf5 vqx) = vqfoo"

concept_instance vqc: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites e: "group.monoid (vqf4 vqx) = vqfoo"
    and e5: "0 \<le> n \<Longrightarrow> group.monoid (vqf5 vqx) = vqfoo"
  if nonneg: "0 \<le> n"
  for n :: int
  by (auto simp: algebra_simps vqf4_monoid vqf5_monoid)

lemma "monoid (group.monoid (vqf4 vqx)) \<Longrightarrow> concept (vqf4 vqx)" by concept_fact

ML \<open>
  (*whether some entry for the goal has a concept premise on a term with the constant c at its
    head*)
  fun has_premise_on ctxt goal c =
    Concept_Reasoner.entries_for ctxt goal |> exists (fn {rule, ...}: Concept_Reasoner.entry =>
      Thm.prems_of rule |> exists (fn prem =>
        (case Concept_Package.dest_fact (Proof_Context.theory_of ctxt) prem of
          SOME (_, _, w) => (case Term.head_of w of Const (d, _) => d = c | _ => false)
        | NONE => false)));
  val _ =
    \<^assert>
      (not (has_premise_on \<^context> \<^prop>\<open>concept (vqf4 vqx)\<close> \<^const_name>\<open>vqfoo\<close>));
  (*a goal that nothing gives fails as without the equation*)
  val _ =
    \<^assert>
      (complaint \<^theory> "lemma \"monoid vqfoo \<Longrightarrow> concept (vqf4 vqx)\" by concept_fact" <>
        "no error");
  val _ =
    \<^assert>
      (Concept_Reasoner.entries_for \<^context> \<^prop>\<open>concept (vqf5 vqx)\<close>
        |> exists (fn {rule, safety, ...}: Concept_Reasoner.entry =>
          safety = Concept_Reasoner.Unsafe andalso
          (case map (Concept_Package.dest_fact \<^theory>) (Thm.prems_of rule) of
            [SOME (_, _, c), NONE, SOME (_, _, foo)] =>
              Term.head_of c aconv \<^Const>\<open>vqc\<close> andalso foo aconv \<^Const>\<open>vqfoo\<close>
          | _ => false)));
  val _ = \<^assert> (Concept_Reasoner.sources_agree \<^theory>);
  val _ = \<^assert> (Concept_Reasoner.index_agrees \<^theory>);
\<close>

text \<open>A rule of the theory with the conclusion on the monoid part.  Registered before the
  equation, strengthening has stored concept of the structure below the view beside it, and
  completion rewrites the entry itself to vqfoo.  Registered after it, the entry is stored on
  vqfoo, and only the rule of the equation gives the goal on the structure.\<close>

axiomatization vqP :: bool and vqf6 :: "int \<Rightarrow> int group"
  where vqf6_monoid: "group.monoid (vqf6 vqx) = vqfoo"
    and vqP_monoid: "vqP \<Longrightarrow> monoid vqfoo"

lemma [concept_intro]: "vqP \<Longrightarrow> monoid (group.monoid (vqf6 vqx))"
  by (simp add: vqf6_monoid vqP_monoid)

concept_instance vqi6: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites e: "group.monoid (vqf6 vqx) = vqfoo"
  by (auto simp: algebra_simps vqf6_monoid)

lemma [concept_intro]: "vqP \<Longrightarrow> monoid (group.monoid (vqf vqx))"
  by (simp add: vqf_monoid vqP_monoid)

lemma "vqP \<Longrightarrow> concept (vqf6 vqx)" by concept_fact
lemma "vqP \<Longrightarrow> concept (vqf vqx)" by concept_fact

text \<open>A view of a field at the head of the term below the views: strengthening reads nothing
  there, and no rule is made.\<close>

axiomatization vqR :: "int rgm"
  where vqR_monoid: "group.monoid (rgm.add vqR) = vqfoo"

concept_instance vqi7: monoid
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)
  rewrites e: "group.monoid (rgm.add vqR) = vqfoo"
  by (auto simp: algebra_simps vqR_monoid)

ML \<open>
  val _ =
    \<^assert> (is_some (Concept_Type.view_concept \<^theory> \<^const_name>\<open>rgm.add\<close>));
  val _ =
    \<^assert>
      (not (has_premise_on \<^context> \<^prop>\<open>concept (rgm.add vqR)\<close> \<^const_name>\<open>vqfoo\<close>));
\<close>

text \<open>An equation on the instance's own view, under its condition, as the reasoner gets it: the
  premise concept (vqg ?n) is the conclusion of the rule below the view, and no rule is made.\<close>

concept_instance vqg: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  if c: "0 \<le> n"
  for n :: int
  by (auto simp: algebra_simps)

axiomatization vqM :: "int \<Rightarrow> int monoid"
  where vqg_own: "concept (vqg n) \<Longrightarrow> group.monoid (vqg n) = vqM n"

setup \<open>
  Context.theory_map
    (Concept_Reasoner.add_instance_equations
      {declaration = Concept_Reasoner.Instance "test: vqg_own", conditioned = true,
       rewrites = @{thms vqg_own}, pos = Position.none})\<close>

ML \<open>
  val _ =
    \<^assert>
      (not (has_premise_on \<^context> \<^prop>\<open>concept (vqg n)\<close> \<^const_name>\<open>vqM\<close>) andalso
        not (has_premise_on \<^context> \<^prop>\<open>group (vqg n)\<close> \<^const_name>\<open>vqM\<close>));
\<close>

text \<open>The same through the command, which keeps an equation on the instance's own view where
  that view has no source (CONCEPT_DESIGN_C_INSTANCE.md 8.2): with a condition, the premise
  concept (vqg5 ?n) is the conclusion of the rule below the view; without one, the hidden field
  of vqg6 is True.  No rule is made in either case.\<close>

concept_instance vqg5: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  rewrites e: "group.monoid (vqg5 n) = vbase (vqg5 n)"
  if c: "0 \<le> n"
  for n :: int
  by (auto simp: algebra_simps vbase_def)

concept_instance vqg6: group
  where carrier = "UNIV :: int set" (transparent)  mult = "(+)" (transparent)  one = "0" (transparent)  inv = "uminus" (transparent)
  rewrites e: "group.monoid vqg6 = vbase vqg6"
  by (auto simp: algebra_simps vbase_def)

lemma "concept (vqg5 m) \<Longrightarrow> group.monoid (vqg5 m) = vbase (vqg5 m)" by (rule vqg5.e)
lemma "group.monoid vqg6 = vbase vqg6" by (rule vqg6.e)

ML \<open>
  val _ =
    \<^assert>
      (not (has_premise_on \<^context> \<^prop>\<open>concept (vqg5 n)\<close> \<^const_name>\<open>vbase\<close>) andalso
        not (has_premise_on \<^context> \<^prop>\<open>group (vqg5 n)\<close> \<^const_name>\<open>vbase\<close>) andalso
        not (has_premise_on \<^context> \<^prop>\<open>concept vqg6\<close> \<^const_name>\<open>vbase\<close>));
  val _ = \<^assert> (Concept_Reasoner.sources_agree \<^theory>);
  val _ = \<^assert> (Concept_Reasoner.index_agrees \<^theory>);
\<close>

text \<open>An instance in a concept: the rule passes through the instance.  The equation mentions
  the structure of the block, so the rule keeps it.\<close>

axiomatization vqf8 :: "'a group \<Rightarrow> 'a group" and vqfoo8 :: "'a group \<Rightarrow> 'a monoid"
  where vqf8_monoid: "group.monoid (vqf8 G) = vqfoo8 G"

concept_instance (in group) vqs: monoid = "group.monoid \<S>" (transparent)
  rewrites e: "group.monoid (vqf8 \<S>) = vqfoo8 \<S>"
  by (auto simp: vqf8_monoid)

ML \<open>
  val _ =
    \<^assert>
      (Concept_Reasoner.entries_for \<^context> \<^prop>\<open>concept (vqf8 (G :: int group))\<close>
        |> exists (fn {rule, ...}: Concept_Reasoner.entry =>
          has_premise_on \<^context> (Thm.concl_of rule) \<^const_name>\<open>vqfoo8\<close> andalso
          (case Concept_Reasoner.entry_note \<^theory> (Concept_Reasoner.rule_prop rule) of
            SOME (_, through_body) => through_body
          | NONE => false)));
  val _ = \<^assert> (Concept_Reasoner.sources_agree \<^theory>);
  val _ = \<^assert> (Concept_Reasoner.index_agrees \<^theory>);
\<close>

section \<open>The search of the first stage at the goal limit\<close>

text \<open>The goal at the top, from a source of the same type, is tried by concept_fact without
  conditions.  A rule that loops makes that search reach concept_fact_goal_limit: it gives up
  with the warning of the search, naming the rule, and the goal is taken apart as it is without
  the search, into the five axioms of a monoid.  Where no rule gives the goal, the search fails
  without a word.  The rule is on a type of its own, so that no other search meets it; the limit
  is set only in the text that is run.\<close>

typedecl lq
axiomatization lw :: "lq monoid \<Rightarrow> lq monoid" and lqm :: "lq monoid"
  where lw_loop: "monoid (lw (lw S)) \<Longrightarrow> monoid (lw S)"
declare lw_loop [concept_intro]

ML \<open>
  val thy = \<^theory>;
  (*the declaration under a limit of 20 goals, its five axioms checked: the messages of the
    search, and the error if any*)
  fun searched source =
    capturing "Tactic concept_fact" (complaint thy)
      ("declare [[concept_fact_goal_limit = 20]]\n" ^
        "concept_instance zlq: monoid = " ^ quote source ^ "\n" ^
        "  apply (tactic \<open>left (5, 0) \<^context>\<close>)");

  val (msg, warnings) = searched "lw lqm";
  val _ = check msg "no error";
  val _ =
    (case warnings of
      [w] =>
        (case split_lines w of
          [first, "The following rule may loop:", rule, last] =>
            (check first "Tactic concept_fact gave up after searching 20 goals";
             check last
              ("If you are sure that a larger search is needed, increase the limit by " ^
                "\"declare [[concept_fact_goal_limit = 40]]\"");
             \<^assert> (String.isSubstring "lw (lw" rule))
        | _ => error ("Unexpected warning: " ^ w))
    | _ => error ("Expected one warning, got " ^ string_of_int (length warnings)));

  (*no rule gives monoid lqm: the search fails, silently*)
  val (msg, warnings) = searched "lqm";
  val _ = check msg "no error";
  val _ = \<^assert> (null warnings);
\<close>

end
