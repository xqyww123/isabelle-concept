(*Tests 4, 8, 11, 16 and 17 of CONCEPT_ITEM_RULES_PLAN.md 13: what a fact handed over passes
  over, forms and stores on each shape; the count; a premise reached only through an item rule;
  the prediction walking the whole of over; facts on skeletons that count as variables.  Each
  case with fixed variables is a lemma.  What each case checks goes to items_steps_*.out next to
  this theory*)
theory Items_Steps
  imports Items_Base
begin

axiomatization hr :: "'b \<Rightarrow> 'a ring" and hg :: "'b \<Rightarrow> 'a graded" and ht :: "'b \<Rightarrow> 'a twin"
  and hq :: "'b \<Rightarrow> 'a quad"

text \<open>Skeletons with a view at the head (Concept_Type.dest_head answers for a view on one
  structure, so skeleton_is_variable is false and the fast step is off): hgr.h H, pg.x P.  hg, hgg,
  ht, hq, hr are ordinary constants: a term with one of them at the head counts as a variable
  skeleton, and the fast step passes its items over.  On such a skeleton the gate refuses an item
  on an indexed field (graded.comp, gg.gcomp): Concept_Type.may_rewrite_at_head answers "may" at a
  field.  The conditional rewrite egz, at graded.comp, adds an entry there too; its condition never
  holds.  The item formed is what the rule of its mark predicts, so it is found reached.\<close>

concept 'a gg = gcomp :: "nat \<Rightarrow> 'a graded" + assumes gq: "graded (gcomp i)"
concept 'a hgr = h: "'a graded"
concept 'a pg = x: "'a gg"

axiomatization hgg :: "'b \<Rightarrow> 'a gg" and hgz :: "nat \<Rightarrow> 'a graded" and gz :: "nat \<Rightarrow> nat \<Rightarrow> 'a group"
  where egz: "tp n \<Longrightarrow> graded.comp (hgz n) i = gz n i"

setup \<open>Context.theory_map
  (Concept_Reasoner.add_instance_equations
    {declaration = Concept_Reasoner.Instance "test: egz", conditioned = true,
     rewrites = @{thms egz}, pos = Position.none})\<close>

section \<open>Test 4: a fact handed over, on each shape\<close>

text \<open>(a) a variable skeleton: the fast step passes over the items of twin; nothing is stored, all
  are proved.  Mutation: the items stored (no item rules), or not proved (item rules not
  registered).\<close>

lemma
  fixes T :: "'a twin"
  assumes t: "twin T"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "items_steps_4a.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms t} \<^context>;
    val _ = check "4a the intro table has the fact handed over" (IT.has ctxt1 "twin T");
    val _ = IT.reached check ctxt1 "4a twin.a T" "comm_group (twin.a T)";
    val _ = IT.reached check ctxt1 "4a twin.b T" "comm_group (twin.b T)";
    val _ = IT.reached check ctxt1 "4a group.monoid (twin.a T)" "Items_Base.comm_monoid (group.monoid (twin.a T))";
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>(b) a view at the head, on a skeleton that is no variable: the gate passes the item of the
  view over.  Mutation: the gate not settled or refusing on a view without a source.\<close>

lemma
  fixes c :: 'b
  assumes r: "comm_group (ring.add (hr c :: 'a ring))"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "items_steps_4b.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms r} \<^context>;
    val _ = check "4b the intro table has the fact handed over" (IT.has ctxt1 "comm_group (ring.add (hr c :: 'a ring))");
    val _ = IT.reached check ctxt1 "4b group.monoid (ring.add (hr c))"
      "Items_Base.comm_monoid (group.monoid (ring.add (hr c :: 'a ring)))";
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>(c) an instance: twin.a has a source on pair G K, the gate refuses, the items are formed and
  stored moved, as comm_group G and comm_group K.  Mutation: the gate passing over an item at a view
  with a source.\<close>

lemma
  fixes G K :: "'a group"
  assumes p: "twin (pair G K)"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "items_steps_4c.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms p} \<^context>;
    val _ = check "4c comm_group G stored (moved)" (IT.has ctxt1 "comm_group G");
    val _ = check "4c comm_group K stored (moved)" (IT.has ctxt1 "comm_group K");
    val _ = check "4c comm_group (twin.a (pair G K)) proved" (IT.proves ctxt1 "comm_group (twin.a (pair G K))");
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>(d) an indexed field on a variable: passed over by the fast step.  (e) on hgr.h H, a skeleton
  with a view at the head: the gate refuses (a field), the item is formed and found reached: not
  stored.  Mutations: an item formed and reached stored (reached comparing with the views stripped
  instead of app over u, or without canonical), or the item lost (not proved).\<close>

lemma
  fixes Gr :: "'a graded" and H :: "'a hgr"
  assumes g: "graded Gr" and h: "graded (hgr.h H)"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "items_steps_4de.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms g h} \<^context>;
    val _ = check "4d the intro table has the fact handed over" (IT.has ctxt1 "graded Gr");
    val _ = IT.reached check ctxt1 "4d graded.comp Gr" "comm_group (graded.comp Gr j)";
    val _ = check "4d graded.comp Gr ?i not stored" (not (IT.has ctxt1 "comm_group (graded.comp Gr ?i)"));
    val _ = check "4e the intro table has the fact handed over" (IT.has ctxt1 "graded (hgr.h H)");
    val _ = IT.reached check ctxt1 "4e graded.comp (hgr.h H)" "comm_group (graded.comp (hgr.h H) j)";
    val _ = check "4e graded.comp (hgr.h H) ?i not stored"
      (not (IT.has ctxt1 "comm_group (graded.comp (hgr.h H) ?i)"));
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>(f) two levels of indexed fields on pg.x P, a skeleton with a view at the head.  The first
  level graded (gg.gcomp (pg.x P) ?i) is refused by the gate (gg.gcomp is a field), formed and found
  reached; its record, its form, has ?i.  The nested item comm_group (graded.comp (gg.gcomp (pg.x P)
  ?i) ?ia) is refused too, formed, and found reached: the prediction applies graded's over, whose
  own variable is also ?i, to that record.  Mutations: reached without canonical: not reached,
  stored.  Over applied without moving its schematic variables apart (apply_over without
  Logic.incr_indexes) is caught earlier, at the declaration: gg's nested item is then not marked
  by graded's item rule and registers its own (test 1 in Items_Register).\<close>

lemma
  fixes P :: "'a pg"
  assumes g: "gg (pg.x P)"
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_steps_4f.out";
    val _ = note ("4f the list of gg: " ^ commas (map (fn (p, m) => p ^ " [" ^ the_default "-" m ^ "]")
      (IT.items \<^theory> "gg")));
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms g} \<^context>;
    val _ = check "4f the intro table has the fact handed over" (IT.has ctxt1 "gg (pg.x P)");
    val _ = check "4f the first level not stored"
      (not (IT.has ctxt1 "graded (gg.gcomp (pg.x P) ?i)"));
    val _ = check "4f the nested item not stored"
      (not (IT.has ctxt1 "comm_group (graded.comp (gg.gcomp (pg.x P) ?i) ?j)"));
    val _ = check "4f the nested item proved"
      (IT.proves ctxt1 "comm_group (graded.comp (gg.gcomp (pg.x P) i) j)");
    val _ = finish ();
  \<close>
  show True ..
qed

text \<open>gg (hgg c): hgg is an ordinary constant, so the fast step passes every item over; the
  control of the variable skeleton.\<close>

lemma
  fixes c :: 'b
  assumes g: "gg (hgg c :: 'a gg)"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "items_steps_4f0.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms g} \<^context>;
    val _ = check "4f0 the nested item not stored"
      (not (IT.has ctxt1 "comm_group (graded.comp (gg.gcomp (hgg c :: 'a gg) ?i) ?j)"));
    val _ = check "4f0 the nested item proved"
      (IT.proves ctxt1 "comm_group (graded.comp (gg.gcomp (hgg c :: 'a gg) i) j)");
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>Test 8: the count\<close>

text \<open>A fact of dec on a variable counts 1: the fast step passes over every item of its list, and
  an item passed over counts nothing (7 of the plan).  Measured as the least limit at which the
  rule on the derived r1c (ffc c) applies beside dec D, against r0c c alone.  The step on a derived
  node begins while the count and what waits are below the limit: alone, from the limit 1; beside
  dec D, which counts 1 and leaves nothing waiting, from 2.  Before item rules the two unmarked
  items field (dec.d0 D) and field (dec.d1 D) were formed and counted too.  Mutation: passed items
  counted, or the estimate counting them.\<close>

axiomatization ffc :: "'b \<Rightarrow> 'b" and r0c :: "'b \<Rightarrow> bool" and r1c :: "'b \<Rightarrow> bool"
  and kkc :: "'b \<Rightarrow> 'b group"
  where r0_r1c: "r0c w0 \<Longrightarrow> r1c (ffc w0)" and r1_kkc: "r1c w0 \<Longrightarrow> Items_Base.group (kkc w0)"

declare r0_r1c [concept_extraction] and r1_kkc [concept_extraction]

lemma
  fixes D :: "'a dec" and c :: 'b
  shows True
proof -
  ML_val \<open>
    val {check, note, finish} = IT.checker \<^theory> "items_steps_8.out";
    (*the facts assumed by IT.assumed_at_limit, not as assumptions of the lemma, which a proof may
      take apart at its start under the default limit*)
    val goal = "Items_Base.group (kkc (ffc c) :: 'b group)";
    val beside = IT.least_limit \<^context> goal "dec D \<and> r0c c";
    val alone = IT.least_limit \<^context> goal "r0c c";
    val _ = note ("8: the least limits: beside dec D " ^ IT.limit_text beside ^ ", alone " ^
      IT.limit_text alone);
    val _ = check "8: dec D counts 1" (is_some alone andalso beside = Option.map (fn n => n + 1) alone);
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>Test 11: a premise reached only through an item rule\<close>

text \<open>The rule hh_rule needs comm_group (twin.a T), which is not stored (passed over); the search
  reaches it through the item rule of twin from twin T in hand.  Mutation: item rules not
  registered.\<close>

axiomatization hh :: "'a twin \<Rightarrow> 'a group"
  where hh_rule: "comm_group (twin.a T) \<Longrightarrow> Items_Base.group (hh T)"

declare hh_rule [concept_intro]

lemma
  fixes T :: "'a twin"
  assumes t: "twin T"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "items_steps_11.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms t} \<^context>;
    val _ = check "11: the intro table has the fact handed over" (IT.has ctxt1 "twin T");
    val _ = check "11: the premise is not stored" (not (IT.has ctxt1 "comm_group (twin.a T)"));
    val _ = check "11: the goal is proved" (IT.proves ctxt1 "Items_Base.group (hh T)");
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>Test 16: the prediction walks the whole of over\<close>

text \<open>The item of tf6 has over \<lambda>S. f6 m0 (twin.a S), with the constant m0 as a side argument; a
  rewrite on m0 is declared after the concept.  ht6 c counts as a variable skeleton (ht6 is an
  ordinary constant); the fast step is off because an entry of the selector Simpset other than
  the selector simprocs, m0 = m1, has every constant of its left side among those of the list
  (Concept_Type.other_rule_within).  The gate then asks every constant-headed term that over
  builds, m0 included, and refuses: the item is formed, moved to f6 m1 ..., and stored.
  Mutation: the gate asking along one chain of views only: it passes the item over and nothing is
  stored.\<close>

axiomatization f6 :: "nat \<Rightarrow> 'a group \<Rightarrow> 'a group" and m0 :: nat and m1 :: nat

concept 'a tf6 = "'a twin" + assumes tf6a: "Items_Base.group (f6 m0 (twin.a \<S>))"

axiomatization ht6 :: "'b \<Rightarrow> 'a tf6"
  where m0_m1: "m0 = m1"

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simps @{thms m0_m1}))\<close>

lemma
  fixes c :: 'b
  assumes t: "tf6 (ht6 c :: 'a tf6)"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "items_steps_16.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms t} \<^context>;
    val _ = check "16: the item is stored moved"
      (IT.has ctxt1 "Items_Base.group (f6 m1 (twin.a (ht6 c :: 'a tf6)))");
    val _ = check "16: the item is proved"
      (IT.proves ctxt1 "Items_Base.group (f6 m0 (twin.a (ht6 c :: 'a tf6)))");
    val _ = finish ();
  \<close>
  show True ..
qed

section \<open>Test 17: facts whose skeletons count as variables\<close>

text \<open>Each item passed over is proved and not stored.  (a) a nested view dec (quad.p (hq c)) and
  (b) twin (ht c): hq and ht are ordinary constants, so these skeletons count as variables and the
  fast step passes the items over; the gate's paths are taken in Items_Side (pp.x P, quad.p Q,
  oct.u O).  (c) a theorem of the theory declared concept_intro, on a constant.  Mutation:
  passing an item that is lost (not proved).\<close>

lemma
  fixes c :: 'b
  assumes q: "dec (quad.p (hq c :: 'a quad))" and t: "twin (ht c :: 'a twin)"
  shows True
proof -
  ML_val \<open>
    val {check, finish, ...} = IT.checker \<^theory> "items_steps_17.out";
    val ctxt1 = Concept_Reasoner.extract_concepts @{thms q t} \<^context>;
    val _ = check "17 the intro table has the facts handed over"
      (IT.has ctxt1 "dec (quad.p (hq c :: 'a quad))" andalso IT.has ctxt1 "twin (ht c :: 'a twin)");
    val _ = IT.reached check ctxt1 "17a dec.d0 (quad.p (hq c))" "field (dec.d0 (quad.p (hq c :: 'a quad)))";
    val _ = IT.reached check ctxt1 "17a dec.d1 (quad.p (hq c))" "field (dec.d1 (quad.p (hq c :: 'a quad)))";
    val _ = IT.reached check ctxt1 "17b twin.a (ht c)" "comm_group (twin.a (ht c :: 'a twin))";
    val _ = finish ();
  \<close>
  show True ..
qed

axiomatization T0 :: "nat twin" where t0: "twin T0"

declare t0 [concept_intro]

ML \<open>
  val {check, finish, ...} = IT.checker \<^theory> "items_steps_17c.out";
  val _ = check "17c the intro table of the theory has twin T0" (IT.has \<^context> "twin T0");
  val _ = check "17c twin.a T0 not stored in the theory" (not (IT.has \<^context> "comm_group (twin.a T0)"));
  val _ = check "17c twin.a T0 proved" (IT.proves \<^context> "comm_group (twin.a T0)");
  val _ = finish ();
\<close>

end
