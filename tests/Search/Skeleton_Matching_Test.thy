theory Skeleton_Matching_Test
  imports Closing_Test
begin

text \<open>Matching at structure positions (ai-artifacts/CONCEPT_SKELETON_MATCHING_PLAN.md, section
  2).  A goal that is its own form and has a value argument has, after its other steps, a step
  from the goal through value arguments; that goal has the steps of the entries that match it
  at its structure positions and not literally.  Each value argument that does not match
  literally is equal to the goal's in form (the selector Simpset), or again so in the goal's
  simplified writing, or by its argument equation, goal's argument = rule's argument: the
  closing of the call closes it at the match where both sides have a variable, and else it
  holds where the two sides have the same numeral writing (11.4 of the plan).  An entry that
  enters the table has its simplified shape beside it, without a name, its value arguments
  simplified by the simpset of that moment (11.3).  Through value arguments, no writing of a
  source that already has a literal step on the goal is tried, neither the source nor its
  shape; of the other sources, one whose forms leave an equation open gives way to its shape.
  A result shows a step of a shape by the shape's proposition.  The closings are those of
  Closing_Test (C.none, C.lookup, C.simp).  Every derivation found is also proved (C.search).
  Each check is an assertion.

  The user's simp rule pset_eq stands for the simpset of the user: it writes the value arguments
  of goals otherwise than the entries, which the selector Simpset made, have them; the simplified
  shape of an entry declared after it is written as simp writes it.  A result shows the step from
  the goal through value arguments as "form", as S.derivation shows every step of the system with
  a premise.\<close>

axiomatization pset :: "'a set \<Rightarrow> 'a set set"
  where pset_eq [simp]: "Pow A = pset A"

ML \<open>
structure K =
struct
  (*"true" where the result is found, leaves no condition and has a step of the rule of this
    name; else the result*)
  fun by name r =
    if String.isPrefix "found: " r andalso String.isSuffix "; conditions []" r andalso
      String.isSubstring (" by " ^ name) r
    then "true" else r;
  fun no_plan r = if r = "no plan" then "true" else r;
  (*the result with the number of the goals that the call has told*)
  fun counted closing ctxt s =
    let
      val (r, {goals, ...}) =
        Concept_Search.search_with_counts {max_distance = NONE, closing = closing} ctxt
          (S.goal ctxt s);
    in string_of_int goals ^ " goals, " ^ S.result ctxt r end;
  (*the result and the number of goals where the call traces are those where it does not*)
  fun traced_alike closing ctxt s =
    let
      val r = counted closing ctxt s;
      val (r', _) =
        S.captured (fn () => counted closing (Config.put Concept_Type.trace true ctxt) s);
    in if r = r' then "true" else r ^ " | traced: " ^ r' end;
end
\<close>


section \<open>Structure positions and value positions\<close>

text \<open>The type of the argument decides: a concept type, of sort concept, makes a structure
  position, any other a value position, whose argument is taken whole.  The branches of If are
  at structure positions, its condition at a value position; a function into a concept type is
  a value argument; a free variable at the head is taken apart as a constant is.\<close>

axiomatization sk :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"

ML \<open>
  val ctxt = \<^context>;
  fun args s = commas (map (S.show ctxt) (S.I.value_args \<^theory> (Syntax.read_term ctxt s)));
  val _ = S.expect
   [("a set beside a structure", "{}", args "sk (G :: 'a grp) {}"),
    ("a structure at a structure position", "{}, A", args "sk (sk (G :: 'a grp) {}) A"),
    ("no value argument", "", args "center (G :: 'a grp)"),
    ("a function into a concept type", "\<lambda>i. center (F i)",
      args "prod (\<lambda>i. center (F i :: 'a grp))"),
    ("the condition of If", "b", args "if b then (G :: 'a grp) else H"),
    ("a free variable at the head", "i", args "(Gfam :: nat \<Rightarrow> 'a grp) i")]
\<close>


section \<open>A value argument that the user's simp has rewritten, on each kind of entry\<close>

subsection \<open>A rule of the theory\<close>

axiomatization skt :: "'a grp \<Rightarrow> 'a set set \<Rightarrow> 'a grp"
  where skt_pow: "grp G \<Longrightarrow> cgrp (skt G (Pow A))"

declare skt_pow [concept_intro]

lemma
  fixes G :: "'a grp" and A B :: "'a set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("by the simplified shape of skt_pow, under the simplifier", "true",
        K.by "{grp ?G \<Longrightarrow> cgrp (skt ?G (pset ?A))}" (C.search C.simp ctxt "cgrp (skt G (pset A))")),
      ("the simplified shape of skt_pow, written as the user's simp writes it, matches literally",
        "found: cgrp (skt G (pset A)) by {grp ?G \<Longrightarrow> cgrp (skt ?G (pset ?A))}; conditions []",
        C.search C.simp ctxt "cgrp (skt G (pset A))"),
      ("the result is the same where the call traces", "true",
        K.traced_alike C.simp ctxt "cgrp (skt G (pset A))")];
  \<close>
  show ?thesis ..
qed

subsection \<open>A rule of an instance\<close>

text \<open>An instance has its parameters as variables in its rules: they match any value argument
  literally, rewritten or not.\<close>

concept_instance pwg: grp
  where carrier = "Pow A" (transparent)  mult = "(\<union>)" (transparent)  one = "{}" (transparent)  inv = "\<lambda>x. x" (transparent)
  for A :: "'a set"
  sorry

ML \<open>
  val _ = S.expect
   [("the rule of the instance, literally", "true",
      K.by "" (C.search C.simp \<^context> "grp (pwg (A \<union> {}))"))]
\<close>

subsection \<open>A rule that completion makes\<close>

text \<open>skc_carrier at the instance pwg: completion stores the rule with the value Pow ?A of the
  carrier, and its simplified shape with pset ?A.  The goal has pset A there.  Without a
  closing only that shape matches it; skc_carrier needs the closing for pset A = Pow A.\<close>

axiomatization skc :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
  where skc_carrier: "grp G \<Longrightarrow> cgrp (skc G (mon.carrier (grp.mon G)))"

declare skc_carrier [concept_intro]

ML \<open>
  val ctxt = \<^context>;
  val _ = S.expect
   [("no closing: only the simplified shape of the completion, on pset ?A, reaches it",
      "found: cgrp (skc (pwg A) (pset A)) by {grp (pwg ?A) \<Longrightarrow> cgrp (skc (pwg ?A) (pset ?A))}; " ^
        "conditions []",
      C.search C.none ctxt "cgrp (skc (pwg A) (pset A))"),
    ("literally where the goal is written as the completion",
      "found: cgrp (skc (pwg A) (Pow A)) by {grp (pwg ?A) \<Longrightarrow> cgrp (skc (pwg ?A) (Pow ?A))}; " ^
        "conditions []",
      C.search C.none ctxt "cgrp (skc (pwg A) (Pow A))")]
\<close>

subsection \<open>A copy of the import\<close>

text \<open>As in Import_Test: the rule ski of skg, marked concept_export, has its copy at the view
  skr.v.  The user's simp rule skk_eq writes its value argument otherwise; the variable ?R of
  the copy is in that argument alone, and gets its value from the run that closes the
  equation.\<close>

concept 'a skm = carrier :: "'a set" + one :: 'a
concept 'a skg = "'a skm" + assumes one_in: "one \<in> carrier"
concept 'a skt2 = carrier :: "'a set"
concept 'a skr = "'a skm" + v: "'a skg" where carrier = carrier

consts skw :: "'a set \<Rightarrow> 'a skt2"
consts skk :: "'a skr \<Rightarrow> 'a set"

lemma (in skg) ski [concept_export, concept_intro]: "skt2 (skw (skm.carrier \<S>))"
  sorry

axiomatization where skk_eq [simp]: "skm.carrier (skr.skm R) = skk R"

lemma
  fixes R :: "'a skr"
  assumes r [concept_intro]: "skr R"
  shows True
proof -
  ML_val \<open>
    val _ = S.expect
     [("the copy at skr.v, its variable from the equation", "true",
        K.by "" (C.search C.simp \<^context> "skt2 (skw (skk R))"))];
  \<close>
  show ?thesis ..
qed

subsection \<open>A fact of the context\<close>

text \<open>The fact f handed over has its simplified shape cgrp (skt G (pset A)) beside it, which a
  goal so written meets literally, whatever the closing.\<close>

lemma
  fixes G :: "'a grp" and A B :: "'a set"
  assumes f [concept_intro]: "cgrp (skt G (Pow A))"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("a fact of the context, by its simplified shape",
        "found: cgrp (skt G (pset A)) by {cgrp (skt G (pset A))}; conditions []",
        C.search C.simp ctxt "cgrp (skt G (pset A))"),
      ("value arguments that are not equal: no step", "true",
        K.no_plan (C.search C.simp ctxt "cgrp (skt G (pset B))")),
      ("no closing: the shape of the fact matches literally",
        "found: cgrp (skt G (pset A)) by {cgrp (skt G (pset A))}; conditions []",
        C.search C.none ctxt "cgrp (skt G (pset A))"),
      ("the lookup alone: the shape of the fact matches literally",
        "found: cgrp (skt G (pset A)) by {cgrp (skt G (pset A))}; conditions []",
        C.search C.lookup ctxt "cgrp (skt G (pset A))")];
  \<close>
  show ?thesis ..
qed


section \<open>Variables that only value arguments have\<close>

text \<open>?B of skv_pow is in its value argument alone.  The simplified shape of skv_pow has pset ?B
  there, and the goal meets it literally.\<close>

axiomatization skv :: "'a grp \<Rightarrow> 'a set set \<Rightarrow> 'a grp"
  where skv_pow: "grp G \<Longrightarrow> cgrp (skv G (Pow B))"

declare skv_pow [concept_intro]

lemma
  fixes G :: "'a grp" and A :: "'a set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("?B gets the value A", "true",
        K.by "{grp ?G \<Longrightarrow> cgrp (skv ?G (pset ?B))}" (C.search C.simp ctxt "cgrp (skv G (pset A))")),
      ("the shape matches literally, ?B getting the value A",
        "found: cgrp (skv G (pset A)) by {grp ?G \<Longrightarrow> cgrp (skv ?G (pset ?B))}; conditions []",
        C.search C.simp ctxt "cgrp (skv G (pset A))")];
  \<close>
  show ?thesis ..
qed


section \<open>A variable that a fact in hand gives its value, a condition left\<close>

text \<open>?H of skh_ph is in its value argument and its premise alone.  The fact S = mon.carrier K in
  hand closes the argument equation S = mon.carrier ?H and gives ?H the value K, a term that the
  goal does not have (plan 2.2); the premise Ph K is left for the user (plan 5 item 9).\<close>

axiomatization skh :: "'a grp \<Rightarrow> 'b set \<Rightarrow> 'a grp" and Ph :: "'b mon \<Rightarrow> bool"
  where skh_ph: "Ph H \<Longrightarrow> cgrp (skh G (mon.carrier H))"

declare skh_ph [concept_intro]

lemma
  fixes G :: "'a grp" and S :: "'b set" and K :: "'b mon"
  assumes g [concept_intro]: "grp G" and e: "S = mon.carrier K"
  shows True
proof -
  ML_val \<open>
    val _ = S.expect
     [("?H gets K from the fact in hand, Ph K is left",
        "found: cgrp (skh G S) by form [(cgrp (skh G S) by skh_ph " ^
          "[cond S = mon.carrier K = True, cond Ph K])]; conditions [Ph K]",
        C.search C.simp \<^context> "cgrp (skh G S)")];
  \<close>
  show ?thesis ..
qed


section \<open>A variable that a closed argument equation leaves\<close>

text \<open>slx makes vac ?A ?B ?H ?t into ?A, and a hypothesis False closes an equation as it stands:
  the closed argument equation still has ?B, ?H or the type of ?t.  The facts in hand give these
  their values afterwards, where the conditions are tried (sla_r, slt_r) or, where a concept
  premise has the variable, at the match (slh_r); slb_r does both.  The closed equation is taken
  at those values too.\<close>

axiomatization sla :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and slh :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and slb :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and slt :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
    and vac :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a grp \<Rightarrow> 'b itself \<Rightarrow> 'a set"
    and Pa :: "'a set \<Rightarrow> bool" and Pg :: "'a grp \<Rightarrow> bool" and Pt :: "'b itself \<Rightarrow> bool"
  where sla_r: "Pa B \<Longrightarrow> cgrp (sla G (vac A B H t))"
    and slh_r: "Pg H \<Longrightarrow> grp H \<Longrightarrow> cgrp (slh G (vac A B H t))"
    and slb_r: "Pa B \<Longrightarrow> Pg H \<Longrightarrow> grp H \<Longrightarrow> cgrp (slb G (vac A B H t))"
    and slt_r: "Pt TYPE('b) \<Longrightarrow> cgrp (slt G (vac A B H TYPE('b)))"

declare sla_r [concept_intro] and slh_r [concept_intro] and slb_r [concept_intro]
declare slt_r [concept_intro]

axiomatization where slx [simp]: "vac A B H t = A"

text \<open>An equation closed by its form leaves a variable too: the carrier of slc ?A ?B is ?A.\<close>

concept_instance slc: grp
  where carrier = "A" (transparent)  mult = "\<lambda>x y. x" (transparent)
    one = "undefined" (transparent)  inv = "\<lambda>x. x" (transparent)
  for A :: "'a set" and B :: "'a set"
  sorry

axiomatization slf :: "('a set \<Rightarrow> 'a set \<Rightarrow> 'a grp) \<Rightarrow> 'a set \<Rightarrow> 'a grp"
  where slf_r: "Pa B \<Longrightarrow> cgrp (slf F (mon.carrier (grp.mon (F A B))))"

declare slf_r [concept_intro]

lemma
  fixes G K :: "'a grp" and S C :: "'a set"
  assumes a: "Pa C" and g: "Pg K" and k [concept_intro]: "grp K" and t: "Pt TYPE(nat)"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("a value at the trying", "true", K.by "" (C.search C.simp ctxt "cgrp (sla G S)")),
      ("a value at the match", "true", K.by "" (C.search C.simp ctxt "cgrp (slh G S)")),
      ("one value at each", "true", K.by "" (C.search C.simp ctxt "cgrp (slb G S)")),
      ("a type", "true", K.by "" (C.search C.simp ctxt "cgrp (slt G S)")),
      ("an equation closed by its form", "true",
        K.by "" (C.search C.simp ctxt "cgrp (slf slc S)"))];
  \<close>
  show ?thesis ..
qed

lemma
  fixes G :: "'a grp" and S :: "'a set"
  shows "False \<Longrightarrow> cgrp (sla G S)"
proof -
  ML_val \<open>
    val _ = S.expect
     [("False closes the equation and the condition, each with variables of its own", "true",
        K.by "" (C.search C.simp (C.assuming \<^context> ["False"]) "cgrp (sla G S)"))];
  \<close>
  show "False \<Longrightarrow> cgrp (sla G S)" by concept_fact
qed


section \<open>A value argument equal by a fact in hand\<close>

text \<open>n = 5 is in the lookup table, not a rewrite rule; the entry grp (skz n) and the goal
  grp (skz 5) differ in the value argument alone.  The argument equation 5 = n has a variable on
  the entry's side only: no closing is asked, and 5 and n have different numeral writings, so
  the entry gives no step (11.4 of the plan).\<close>

axiomatization skz :: "nat \<Rightarrow> 'a grp"

lemma
  fixes n :: nat
  assumes z [concept_intro]: "grp (skz n :: 'a grp)" and five: "n = 5"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("5 = n, a variable on the entry's side only: the lookup is not asked", "true",
        K.no_plan (C.search C.lookup ctxt "grp (skz 5 :: 'a grp)")),
      ("nor is the simplifier", "true",
        K.no_plan (C.search C.simp ctxt "grp (skz 5 :: 'a grp)"))];
  \<close>
  show ?thesis ..
qed


section \<open>The value argument in form, without a closing\<close>

text \<open>A rule handed over in a proof is not completed: its value argument
  mon.carrier (grp.mon ?G) is in form at pwg A only once ?G has that value.  The selector
  Simpset makes Pow A of it at the match, whatever the closing, also where the simpset of the
  call is empty (as under simp only:).  With pset A in the goal, the equation is needed.\<close>

axiomatization skf :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"

lemma
  fixes A :: "'c set"
  assumes r [concept_intro]:
    "\<And>G :: 'c set grp. grp G \<Longrightarrow> cgrp (skf G (mon.carrier (grp.mon G)))"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val goal = "cgrp (skf (pwg A) (Pow A))";
    (*the rule r is shown by its proposition*)
    val r = "{grp ?G \<Longrightarrow> cgrp (skf ?G (mon.carrier (grp.mon ?G)))}";
    val in_form =
      "found: cgrp (skf (pwg A) (Pow A)) by form [(cgrp (skf (pwg A) (Pow A)) by " ^ r ^
        " [cond Pow A = mon.carrier (grp.mon (pwg A)) = True])]; conditions []";
    val _ = S.expect
     [("in form, no closing", in_form, C.search C.none ctxt goal),
      ("in form, the simpset of the call empty", in_form,
        C.search C.simp (Simplifier.clear_simpset ctxt) goal),
      ("the goal written by the user's simp: no closing does not reach it", "true",
        K.no_plan (C.search C.none ctxt "cgrp (skf (pwg A) (pset A))")),
      ("the goal written by the user's simp: the simplifier does", "true",
        K.by r (C.search C.simp ctxt "cgrp (skf (pwg A) (pset A))")),
      ("in form, no closing, a schematic variable of the goal kept",
        "found: cgrp (skf (pwg ?A) (Pow ?A)) by form [(cgrp (skf (pwg ?A) (Pow ?A)) by " ^ r ^
          " [cond Pow ?A = mon.carrier (grp.mon (pwg ?A)) = True, (grp (pwg ?A) by pwg)])]; " ^
          "conditions []",
        C.search C.none ctxt "cgrp (skf (pwg (?A :: 'c set)) (Pow ?A))")];
  \<close>
  show ?thesis ..
qed

text \<open>A rule whose value argument simp rewrites has a simplified shape; where its form closes
  its equation, the rule itself is tried, without a closing.  And a value argument with a
  variable of the rule applied to a bound variable, closed in form.\<close>

lemma
  fixes A :: "'c set"
  assumes r2 [concept_intro]:
    "\<And>G :: 'c set grp. grp G \<Longrightarrow> cgrp (skf G (mon.carrier (grp.mon G) \<union> {}))"
  shows True
proof -
  ML_val \<open>
    val _ = S.expect
     [("a source with a shape, closed by its form, no closing",
        "found: cgrp (skf (pwg A) (Pow A \<union> {})) by form [(cgrp (skf (pwg A) (Pow A \<union> {})) by " ^
          "{grp ?G \<Longrightarrow> cgrp (skf ?G (mon.carrier (grp.mon ?G) \<union> {}))} " ^
          "[cond Pow A \<union> {} = mon.carrier (grp.mon (pwg A)) \<union> {} = True])]; conditions []",
        C.search C.none \<^context> "cgrp (skf (pwg A) (Pow A \<union> {}))")];
  \<close>
  show ?thesis ..
qed

lemma
  fixes A :: "'c set" and Q :: "'c set \<Rightarrow> bool"
  assumes r3 [concept_intro]:
    "\<And>(G :: 'c set grp) P. grp G \<Longrightarrow> cgrp (skf G {x \<in> mon.carrier (grp.mon G). P x})"
  shows True
proof -
  ML_val \<open>
    val _ = S.expect
     [("in form, a variable of the rule applied to a bound variable, no closing",
        "found: cgrp (skf (pwg A) {x \<in> Pow A. Q x}) by form [(cgrp (skf (pwg A) " ^
          "{x \<in> Pow A. Q x}) by {grp ?G \<Longrightarrow> cgrp (skf ?G {x \<in> mon.carrier (grp.mon ?G). ?P x})} " ^
          "[cond {x \<in> Pow A. Q x} = {x \<in> mon.carrier (grp.mon (pwg A)). Q x} = True])]; " ^
          "conditions []",
        C.search C.none \<^context> "cgrp (skf (pwg A) {x \<in> Pow A. Q x})")];
  \<close>
  show ?thesis ..
qed


section \<open>Two structures equal by a hypothesis (B 6.3)\<close>

text \<open>a = b is between structures, at a structure position, which is compared literally:
  grp b stays unproved.\<close>

lemma
  fixes a b :: "'a grp"
  assumes g [concept_intro]: "grp a" and e: "a = b"
  shows True
proof -
  ML_val \<open>
    val _ = S.expect [("grp b", "true", K.no_plan (C.search C.simp \<^context> "grp b"))];
  \<close>
  show ?thesis ..
qed


section \<open>An entry that the nets give the literal read\<close>

text \<open>ske_eq has one variable twice.  The nets do not tell repeated variables apart, so the
  literal read of cgrp (ske G a b) gives ske_eq, whose literal match fails, and the structure
  query gives no entry more.  The step through value arguments is made because a literal match
  failed: ?n gets a from the first value argument, and the argument equation b = a closes by
  the fact a = b in hand.\<close>

axiomatization ske :: "'a grp \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a grp"
  where ske_eq: "grp G \<Longrightarrow> cgrp (ske G n n)"

declare ske_eq [concept_intro]

lemma
  fixes G :: "'a grp" and a b :: nat
  assumes g [concept_intro]: "grp G" and ab: "a = b"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("a literal match failed: the lookup closes b = a", "true",
        K.by "ske_eq" (C.search C.lookup ctxt "cgrp (ske G a b)")),
      ("so does the simplifier", "true",
        K.by "ske_eq" (C.search C.simp ctxt "cgrp (ske G a b)")),
      ("the equation is that of the second value argument",
        "found: cgrp (ske G a b) by form [(cgrp (ske G a b) by ske_eq " ^
          "[cond b = a = True])]; conditions []",
        C.search C.lookup ctxt "cgrp (ske G a b)")];
  \<close>
  show ?thesis ..
qed


section \<open>Goals that a literal step solves without conditions\<close>

text \<open>The results before and after entries on Pow B are declared, whose simplified shapes are on
  pset ?B.  A goal closed at once by a literal step has that step alone: its goals and its
  derivation are as before.  A goal solved without conditions through a goal of a literal step
  is now closed at once by the shape of skq_any, a literal step without goals.\<close>

axiomatization sko :: "'a grp \<Rightarrow> 'a set set \<Rightarrow> 'a grp"
    and skq :: "'a grp \<Rightarrow> 'a set set \<Rightarrow> 'a grp" and skp :: "'a grp \<Rightarrow> 'a grp"
  where sko_lit: "cgrp (sko G (pset A))"
    and skq_sub: "grp (skp G) \<Longrightarrow> cgrp (skq G (pset A))"
    and skp_grp: "(0::nat) < 1 \<Longrightarrow> grp (skp G)"

declare sko_lit [concept_intro] and skq_sub [concept_intro] and skp_grp [concept_intro]

ML \<open>
  val before_at_once = K.counted C.simp \<^context> "cgrp (sko G (pset A))";
  val _ = S.expect
   [("closed at once literally",
      "1 goals, found: cgrp (sko G (pset A)) by sko_lit; conditions []", before_at_once),
    ("solved through a goal", "true", K.by "skq_sub" (C.search C.simp \<^context> "cgrp (skq G (pset A))"))]
\<close>

axiomatization where sko_any: "cgrp (sko G (Pow B))" and skq_any: "cgrp (skq G (Pow B))"

declare sko_any [concept_intro] and skq_any [concept_intro]

ML \<open>
  val ctxt = \<^context>;
  val _ = S.expect
   [("closed at once literally: as before", before_at_once,
      K.counted C.simp ctxt "cgrp (sko G (pset A))"),
    ("the shape of skq_any closes at once what was solved through a goal",
      "found: cgrp (skq G (pset A)) by {cgrp (skq ?G (pset ?B))}; conditions []",
      C.search C.simp ctxt "cgrp (skq G (pset A))"),
    ("the result is the same where the call traces", "true",
      K.traced_alike C.simp ctxt "cgrp (skq G (pset A))")]
\<close>


section \<open>The simplified shape of an entry (11.3 of the plan)\<close>

text \<open>An unmasked entry whose conclusion has a value argument that the simpset of that moment
  rewrites enters the table with its simplified shape beside it, of the same source; a deletion
  of the rule takes both.  Declared again after the deletion under a simpset that leaves it as it
  is, it has no shape, and the record of the shape before counts no more; declared again without
  the deletion, the shape before and its record stay (the last section).  A fact handed over in a
  proof has its shape too (A fact of the context, above); a fact that the simplifier assumes is
  registered masked and has none.\<close>

axiomatization skn :: "'a grp \<Rightarrow> 'a set set \<Rightarrow> 'a grp"
  where skn_pow: "grp G \<Longrightarrow> cgrp (skn G (Pow A))"

ML \<open>
structure KN =
struct
  (*the entries of the theory on skn, each by the constant at its value position*)
  fun on_skn thy =
    Concept_Reasoner.theory_propositions thy
    |> filter (Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>skn\<close>))
    |> map (fn prop =>
        if Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>pset\<close>) prop then "pset"
        else if Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>Pow\<close>) prop then "Pow"
        else "other")
    |> sort_strings |> commas;
end
\<close>

declare skn_pow [concept_intro]

ML \<open>
  val _ = S.expect
   [("an entry and its simplified shape", "Pow, pset", KN.on_skn \<^theory>)]
\<close>

declare skn_pow [concept_intro del]

ML \<open>
  val _ = S.expect [("the deletion takes both", "", KN.on_skn \<^theory>)]
\<close>

declare pset_eq [simp del]
declare skn_pow [concept_intro]
declare pset_eq [simp]

ML \<open>
  val _ = S.expect [("declared again under a simpset without pset_eq: no shape", "Pow",
    KN.on_skn \<^theory>)]
\<close>

lemma
  fixes G :: "'a grp" and A :: "'a set" and B :: "'a set set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val _ = S.expect
     [("the record of the shape before does not hold the entry back: the lookup closes B = Pow A",
        "found: cgrp (skn G B) by form [(cgrp (skn G B) by skn_pow [cond B = Pow A = True])]; " ^
          "conditions []",
        C.search C.lookup (C.assuming \<^context> ["B = Pow A"]) "cgrp (skn G B)")];
  \<close>
  show ?thesis ..
qed

ML \<open>
structure KP =
struct
  (*the entries of the theory on the constant c, each with its sources*)
  fun entries c thy =
    let val ctxt = Proof_Context.init_global thy in
      Concept_Reasoner.theory_propositions thy
      |> filter (Term.exists_Const (fn (c', _) => c' = c))
      |> map (fn q =>
          S.show ctxt q ^
          (case Concept_Reasoner.entry_sources thy q of
            SOME {rules, given, completions_of} =>
              "; rules " ^ commas (sort_strings (map (S.show ctxt) rules)) ^
              (if given then "; given" else "") ^
              "; completions of " ^ commas (sort_strings (map (S.show ctxt) completions_of))
          | NONE => "; no sources"))
      |> sort_strings |> space_implode " | "
    end;
  fun agree thy =
    Value.print_bool (Concept_Reasoner.index_agrees thy andalso Concept_Reasoner.sources_agree thy);
end
\<close>

text \<open>A rule that the user adds to the selector Simpset (concept_import_simp, 33.6 of
  CONCEPT_DESIGN_B_REASONING.md) and that rewrites the value of an entry with a simplified shape
  forms both again, the shape as an entry of its own.\<close>

axiomatization skj :: "'a grp \<Rightarrow> 'a set set \<times> nat \<Rightarrow> 'a grp" and skj0 :: nat and skj1 :: nat
  where skj_pow: "grp G \<Longrightarrow> cgrp (skj G (Pow A, skj0))" and skj0_eq: "skj0 = skj1"

declare skj_pow [concept_intro]
declare skj0_eq [concept_import_simp]

ML \<open>
  val _ = S.expect
   [("a rule added to the selector Simpset: the entry and its shape, and the new form of each; " ^
      "that of the shape is a completion of the shape too",
      "grp ?x \<Longrightarrow> cgrp (skj ?x (Pow ?x, skj0)); " ^
        "rules grp ?x \<Longrightarrow> cgrp (skj ?x (Pow ?x, skj0)); " ^
        "completions of  | " ^
        "grp ?x \<Longrightarrow> cgrp (skj ?x (Pow ?x, skj1)); rules ; " ^
        "completions of grp ?x \<Longrightarrow> cgrp (skj ?x (Pow ?x, skj0)) | " ^
        "grp ?x \<Longrightarrow> cgrp (skj ?x (pset ?x, skj0)); " ^
        "rules grp ?x \<Longrightarrow> cgrp (skj ?x (Pow ?x, skj0)); " ^
        "completions of  | " ^
        "grp ?x \<Longrightarrow> cgrp (skj ?x (pset ?x, skj1)); rules ; " ^
        "completions of grp ?x \<Longrightarrow> cgrp (skj ?x (Pow ?x, skj0)), " ^
        "grp ?x \<Longrightarrow> cgrp (skj ?x (pset ?x, skj0))",
      KP.entries \<^const_name>\<open>skj\<close> \<^theory>),
    ("a rule added to the selector Simpset: the indexes and the sources agree", "true",
      KP.agree \<^theory>)]
\<close>

lemma
  fixes G :: "'a grp" and A :: "'a set"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    (*the fact as a premise of the simplifier, registered masked as Discharge_Test does, and
      the same registered unmasked*)
    val p =
      #1 (Thm.assume_hyps (Thm.cterm_of ctxt (Syntax.read_prop ctxt "cgrp (skt G (Pow A))")) ctxt);
    fun registered masked =
      S.I.destruct_assms {safe_intro = false, notation = false, masked_entries = masked}
        S.I.Internal_Call [p] ctxt
      |> Simplifier.put_simpset (Simplifier.simpset_of ctxt)
      |> Simplifier.add_prems [p];
    val _ = S.expect
     [("a masked registration has no shape: no closing does not reach it", "true",
        K.no_plan (C.search C.none (registered true) "cgrp (skt G (pset A))")),
      ("a masked registration is there: the goal as written", "true",
        K.by "" (C.search C.none (registered true) "cgrp (skt G (Pow A))")),
      ("an unmasked one has: it matches literally", "true",
        K.by "" (C.search C.none (registered false) "cgrp (skt G (pset A))"))];
  \<close>
  show ?thesis ..
qed


section \<open>Argument equations that go to no closing (11.4 of the plan)\<close>

text \<open>An argument equation goes to the closing only where both sides have a variable: the
  goal's a free variable or a parameter of its wrapper, the rule's a free or a schematic
  variable.  Any other holds where its two sides have the same numeral writing: a natural number
  written with Suc over 0, 1 or a numeral is the numeral, also inside a value without variables;
  else the rule gives no step.  Where the comparisons fail on the goal's value and on its
  simplified writing too, that writing is the goal's side of the equation (k + 0 as k).  Where
  the rule's value is no higher-order pattern, comparison 1 can fail on a goal's value that it
  equals as written (f 0 at \<lambda>x. x against 0); the third comparison closes that equation.  No
  closing is asked here (C.none), or only the lookup.\<close>

axiomatization sku :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and sku3 :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and skus :: "'a grp \<Rightarrow> nat set \<Rightarrow> 'a grp"
    and skus2 :: "'a grp \<Rightarrow> nat set \<Rightarrow> 'a grp"
    and skc0 :: nat
    and skf2 :: "'a grp \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> 'a grp"
  where sku_2: "grp G \<Longrightarrow> cgrp (sku G 2)"
    and sku3_3: "grp G \<Longrightarrow> cgrp (sku3 G (Suc (Suc (Suc 0))))"
    and skus_suc: "grp G \<Longrightarrow> cgrp (skus G {0..<Suc (Suc 0)})"
    and skus2_2: "grp G \<Longrightarrow> cgrp (skus2 G {0..<2})"
    and skf2_f: "grp G \<Longrightarrow> cgrp (skf2 G f (f 0))"

axiomatization skn2 :: "'a set grp \<Rightarrow> 'a set set \<times> nat \<Rightarrow> 'a set grp"
  where skn2_2: "grp G \<Longrightarrow> cgrp (skn2 G (mon.carrier (grp.mon G), 2))"

declare sku_2 [concept_intro] and sku3_3 [concept_intro] and skus_suc [concept_intro]
  and skus2_2 [concept_intro] and skn2_2 [concept_intro] and skf2_f [concept_intro]

lemma
  fixes G :: "'a grp" and c k m :: nat
  assumes g [concept_intro]: "grp G" and zm [concept_intro]: "grp (skz m :: 'a grp)"
    and z5 [concept_intro]: "grp (skz 5 :: 'a grp)" and c5: "c = 5" and km: "k = m"
    and c05: "skc0 = 5"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("a numeral against Suc over 0",
        "found: cgrp (sku G (Suc (Suc 0))) by form [(cgrp (sku G (Suc (Suc 0))) by sku_2 " ^
          "[cond Suc (Suc 0) = 2 = True])]; conditions []",
        C.search C.none ctxt "cgrp (sku G (Suc (Suc 0)))"),
      ("Suc over 0 against a numeral",
        "found: cgrp (sku3 G 3) by form [(cgrp (sku3 G 3) by sku3_3 " ^
          "[cond 3 = Suc (Suc (Suc 0)) = True])]; conditions []",
        C.search C.none ctxt "cgrp (sku3 G 3)"),
      ("inside a value without variables",
        "found: cgrp (skus G {0..<2}) by form [(cgrp (skus G {0..<2}) by skus_suc " ^
          "[cond {0..<2} = {0..<Suc (Suc 0)} = True])]; conditions []",
        C.search C.none ctxt "cgrp (skus G {0..<2})"),
      ("inside a value without variables, the other way",
        "found: cgrp (skus2 G {0..<Suc (Suc 0)}) by form [(cgrp (skus2 G {0..<Suc (Suc 0)}) " ^
          "by skus2_2 [cond {0..<Suc (Suc 0)} = {0..<2} = True])]; conditions []",
        C.search C.none ctxt "cgrp (skus2 G {0..<Suc (Suc 0)})"),
      ("2 against 3: no step", "true", K.no_plan (C.search C.simp ctxt "cgrp (sku G 3)")),
      ("a rule's value that is no higher-order pattern, the same as written",
        "found: cgrp (skf2 G (\<lambda>x. x) 0) by form [(cgrp (skf2 G (\<lambda>x. x) 0) by skf2_f " ^
          "[cond 0 = 0 = True])]; conditions []",
        C.search C.none ctxt "cgrp (skf2 G (\<lambda>x. x) 0)"),
      ("k = m, a variable on each side: the lookup closes it",
        "found: grp (skz k) by form [(grp (skz k) by zm [cond k = m = True])]; conditions []",
        C.search C.lookup ctxt "grp (skz k :: 'a grp)"),
      ("k + 0 against m: its simplified writing k is the goal's side, the lookup closes k = m",
        "found: grp (skz (k + 0)) by form [(grp (skz (k + 0)) by zm [cond k = m = True])]; " ^
          "conditions []",
        C.search C.lookup ctxt "grp (skz (k + 0) :: 'a grp)"),
      ("c = 5, a variable on the goal's side only: the lookup is not asked", "true",
        K.no_plan (C.search C.lookup ctxt "grp (skz c :: 'a grp)")),
      ("skc0 = 5, a variable on neither side: the lookup is not asked", "true",
        K.no_plan (C.search C.lookup ctxt "grp (skz skc0 :: 'a grp)")),
      ("the same numeral writing, a schematic variable of the goal on both sides",
        "found: cgrp (skn2 (pwg ?A) (pset ?A, Suc (Suc 0))) by form [(cgrp (skn2 (pwg ?A) " ^
          "(pset ?A, Suc (Suc 0))) by {grp (pwg ?A) \<Longrightarrow> cgrp (skn2 (pwg ?A) (pset ?A, 2))} " ^
          "[cond (pset ?A, Suc (Suc 0)) = (pset ?A, 2) = True, (grp (pwg ?A) by pwg)])]; " ^
          "conditions []",
        C.search C.none ctxt "cgrp (skn2 (pwg ?A) (pset ?A, Suc (Suc 0)))")];
  \<close>
  show ?thesis ..
qed


section \<open>One shape of a source in the third comparison (11.4 of the plan)\<close>

text \<open>sks_pow enters the table with its simplified shape on pset ?A.  The fact B = Pow A in hand
  speaks the writing of the entry, B = pset A that of the shape.  An entry is not tried through
  its argument equations where its shape is: only the shape's equation goes to the lookup.  And
  a goal in the writing of a source that matches it literally, whose premise nothing proves:
  its shape, on Suc 0, is not tried through value arguments.\<close>

axiomatization sks :: "'a grp \<Rightarrow> 'a set set \<Rightarrow> 'a grp" and skd :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and skd0 :: "'a grp \<Rightarrow> 'a grp"
  where sks_pow: "grp G \<Longrightarrow> cgrp (sks G (Pow A))"
    and skd_1: "grp (skd0 G) \<Longrightarrow> cgrp (skd G 1)"

declare sks_pow [concept_intro] and skd_1 [concept_intro]

lemma
  fixes G :: "'a grp" and A :: "'a set" and B :: "'a set set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("the fact speaks the entry's writing: the entry is not tried", "true",
        K.no_plan (C.search C.lookup (C.assuming ctxt ["B = Pow A"]) "cgrp (sks G B)")),
      ("the fact speaks the shape's writing: the shape closes it",
        "found: cgrp (sks G B) by form [(cgrp (sks G B) by " ^
          "{grp ?G \<Longrightarrow> cgrp (sks ?G (pset ?A))} [cond B = pset A = True])]; conditions []",
        C.search C.lookup (C.assuming ctxt ["B = pset A"]) "cgrp (sks G B)"),
      ("a goal in the source's writing: no step through its shape", "3 goals, no plan",
        K.counted C.simp ctxt "cgrp (skd G 1)")];
  \<close>
  show ?thesis ..
qed


section \<open>The goal's side in its simplified writing (11.4 of the plan)\<close>

text \<open>A value argument of the goal that comparisons 1 and 2 do not close is compared again,
  literally and in form, in the simplified writing that the simpset of the search gives it, as
  an entry's is simplified for its shape; where that fails too, the simplified writing is the
  goal's side of the argument equation for the third comparison.  An equation closed so is
  v = u.  Not for the top goal of a search that the solver concept_fact starts on a goal from
  simp, its form goal and its goal through value arguments.  Here: the method concept_fact on
  a value that simp would write otherwise (2 + 6 against an entry on 8; Pow S against an entry
  written as simp writes it, and against a rule on pset ?A); a fact of the context against a
  value that simp writes as the fact's; a concept premise of a rule that gets a reducible value
  at the match (n * 1 at 3), also through two rules (then m + 0); a search that a run of the
  selector Simpset starts while it makes the form of a goal from simp, also outside the search,
  where the solver makes the goal's form to instantiate it; and a goal whose value a
  hypothesis would rewrite: the simplification takes a premise that the simplifier has
  assumed, and not one in force at the entrance of the search, a premise of the subgoal of the
  method, or a hypothesis of a subgoal.  For such a subgoal, simp on the goal first is the way:
  it rewrites the value with the premise before the solver concept_fact is asked.  A goal that
  an entry closes at once through value arguments is not matched against a later entry, whose
  value would start a search for its form (sgz).\<close>

axiomatization sg8 :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp" and sgp :: "'a grp \<Rightarrow> 'a set set \<Rightarrow> 'a grp"
    and sgS :: "'a set"
    and sgm :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp" and sgc :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and sgb :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp" and sga :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and sgd :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp" and sgh :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and sgq :: "'a grp \<Rightarrow> 'a set set \<Rightarrow> 'a grp" and sgw :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp"
    and sgx :: "'a grp \<Rightarrow> nat \<Rightarrow> 'a grp" and xcore :: "'a grp \<Rightarrow> 'a set"
    and sgy :: "'a grp \<Rightarrow> 'a set \<Rightarrow> 'a grp"
  where sg8_8: "grp G \<Longrightarrow> cgrp (sg8 G 8)"
    and sgp_pset: "grp G \<Longrightarrow> cgrp (sgp G (pset sgS))"
    and sgm_3: "grp G \<Longrightarrow> grp (sgm G 3)"
    and sgc_m: "grp (sgm G (n * 1)) \<Longrightarrow> cgrp (sgc G n)"
    and sgb_3: "grp G \<Longrightarrow> grp (sgb G 3)"
    and sga_b: "grp (sgb G (m + 0)) \<Longrightarrow> grp (sga G m)"
    and sgd_a: "grp (sga G (n * 1)) \<Longrightarrow> cgrp (sgd G n)"
    and sgh_3: "grp G \<Longrightarrow> cgrp (sgh G 3)"
    and sgq_pset: "grp G \<Longrightarrow> cgrp (sgq G (pset A))"
    and sgw_h: "(c = 3 \<Longrightarrow> cgrp (sgh G c)) \<Longrightarrow> grp (sgw G c)"
    and sgx_8: "grp G \<Longrightarrow> cgrp (sgx G 8)"
    and xcore_eq: "cgrp (sgx G (2 + 6)) \<Longrightarrow> xcore G = mon.carrier (grp.mon G)"
    and sgy_carrier: "grp G \<Longrightarrow> cgrp (sgy G (mon.carrier (grp.mon G)))"

declare sg8_8 [concept_intro] and sgp_pset [concept_intro] and sgm_3 [concept_intro]
  and sgc_m [concept_intro] and sgb_3 [concept_intro] and sga_b [concept_intro]
  and sgd_a [concept_intro] and sgh_3 [concept_intro] and sgq_pset [concept_intro]
  and sgw_h [concept_intro] and sgx_8 [concept_intro] and sgy_carrier [concept_intro]

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simp @{thm xcore_eq}))\<close>

ML \<open>
structure KG =
struct
  fun concept_fact ctxt =
    Concept_Fact.concept_fact_tac
      {instantiate = true, conditions = true, max_distance = NONE, warn_goal_limit = false} ctxt;
  fun outcome tac ctxt s =
    (case Seq.pull (tac 1 (Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt s)))) of
      SOME (st, _) =>
        if Thm.no_prems st then "proved" else "left " ^ string_of_int (Thm.nprems_of st)
    | NONE => "not proved");
  (*the method concept_fact on the goal s as written*)
  fun method ctxt = outcome (concept_fact ctxt) ctxt;
  (*simp on the goal s first, then the method on what is left*)
  fun simp_first ctxt =
    outcome (Simplifier.asm_full_simp_tac ctxt THEN_ALL_NEW concept_fact ctxt) ctxt;
end
\<close>

lemma
  fixes G :: "'a grp" and c :: nat
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val _ = S.expect
     [("the method, 2 + 6 against 8", "proved", KG.method ctxt "cgrp (sg8 G (2 + 6))"),
      ("the search, 2 + 6 against 8",
        "found: cgrp (sg8 G (2 + 6)) by form [(cgrp (sg8 G (2 + 6)) by sg8_8 " ^
          "[cond 2 + 6 = 8 = True])]; conditions []",
        C.search C.simp ctxt "cgrp (sg8 G (2 + 6))"),
      ("the method, Pow sgS against pset sgS", "proved",
        KG.method ctxt "cgrp (sgp G (Pow sgS))"),
      ("the method, Pow sgS against the rule on pset ?A", "proved",
        KG.method ctxt "cgrp (sgq G (Pow sgS))"),
      ("no closing, Pow sgS against the rule on pset ?A",
        "found: cgrp (sgq G (Pow sgS)) by form [(cgrp (sgq G (Pow sgS)) by sgq_pset " ^
          "[cond Pow sgS = pset sgS = True])]; conditions []",
        C.search C.none ctxt "cgrp (sgq G (Pow sgS))"),
      ("a premise that gets n * 1 at the match, n = 3",
        "found: cgrp (sgc G 3) by sgc_m [(grp (sgm G (3 * 1)) by form " ^
          "[(grp (sgm G (3 * 1)) by sgm_3 [cond 3 * 1 = 3 = True])])]; conditions []",
        C.search C.simp ctxt "cgrp (sgc G 3)"),
      ("the same through two rules, then m + 0",
        "found: cgrp (sgd G 3) by sgd_a [(grp (sga G (3 * 1)) by sga_b " ^
          "[(grp (sgb G (3 * 1 + 0)) by form [(grp (sgb G (3 * 1 + 0)) by sgb_3 " ^
          "[cond 3 * 1 + 0 = 3 = True])])])]; conditions []",
        C.search C.simp ctxt "cgrp (sgd G 3)"),
      ("a search that the selector Simpset starts while it makes the form of a goal from simp",
        "found: cgrp (sgy G (xcore G)) by form [(cgrp (sgy G (mon.carrier (grp.mon G))) " ^
          "by sgy_carrier)]; conditions []",
        C.search C.none (Config.put Concept_Search.goal_from_simp true ctxt)
          "cgrp (sgy G (xcore G))"),
      ("the solver, that instantiates through the form of a goal from simp", "proved",
        KG.outcome (Simplifier.asm_full_simp_tac (Config.put Concept_Fact.solver_in_simp true ctxt))
          (Proof_Context.set_mode Proof_Context.mode_schematic ctxt)
          "cgrp (sgy H (mon.carrier (grp.mon G))) \<Longrightarrow> cgrp (sgy ?K (xcore G))"),
      ("c = 3 assumed by the simplifier",
        "found: cgrp (sgh G c) by form [(cgrp (sgh G c) by sgh_3 [cond c = 3 = True])]; " ^
          "conditions []",
        C.under_assumed ctxt "c = 3" (fn ctxt' => C.search C.simp ctxt' "cgrp (sgh G c)")),
      ("c = 3 in force at the entrance: not taken", "true",
        K.no_plan (C.search C.simp (C.assuming ctxt ["c = 3"]) "cgrp (sgh G c)")),
      ("the method on c = 3 \<Longrightarrow> cgrp (sgh G c): not taken", "not proved",
        KG.method ctxt "c = 3 \<Longrightarrow> cgrp (sgh G c)"),
      ("simp on it first, then the method", "proved",
        KG.simp_first ctxt "c = 3 \<Longrightarrow> cgrp (sgh G c)"),
      ("c = 3 a hypothesis of a subgoal: not taken", "true",
        K.no_plan (C.search C.simp ctxt "grp (sgw G c)"))];
  \<close>
  show ?thesis ..
qed

axiomatization sgz :: "'a grp \<Rightarrow> 'a set \<Rightarrow> nat \<Rightarrow> 'a grp"
  where sgz_2: "cgrp (sgz G A 2)" and sgz_x: "cgrp (sgz G (xcore G) 3)"

declare sgz_2 [concept_intro]

ML \<open>
  val before_later = K.counted C.none \<^context> "cgrp (sgz G A (Suc (Suc 0)))";
\<close>

declare sgz_x [concept_intro]

ML \<open>
  val _ = S.expect
   [("closed at once through values: a later entry is not matched", before_later,
      K.counted C.none \<^context> "cgrp (sgz G A (Suc (Suc 0)))")]
\<close>

lemma
  fixes G :: "'a grp" and A :: "'a set"
  assumes fa [concept_intro]: "cgrp (sk G A)"
  shows True
proof -
  ML_val \<open>
    val _ = S.expect
     [("no closing, a fact on A against A \<union> {}",
        "found: cgrp (sk G (A \<union> {})) by form [(cgrp (sk G (A \<union> {})) by fa " ^
          "[cond A \<union> {} = A = True])]; conditions []",
        C.search C.none \<^context> "cgrp (sk G (A \<union> {}))")];
  \<close>
  show ?thesis ..
qed


section \<open>A rule of the user's simpset that concept_import_simp adds (11.3 of the plan)\<close>

text \<open>Pow_iff, as a user has it in the simpset, added to the selector Simpset (33.6 of
  CONCEPT_DESIGN_B_REASONING.md).  The entry of sky_r1 gets its simplified shape at its
  registration.  The rule added forms the entry again to the proposition of that shape: no second
  entry is stored, and the same row is a completion of sky_r1 too.  The rule deleted from the
  selector Simpset leaves the row; the deletion of sky_r1 takes it.  An entry on
  {x. x \<in> ?S} has its shape on ?S, which proves a goal on {x. x \<subseteq> a}.  The indexes
  and the sources agree after each step.  pset_eq leaves the simpset here: it would write Pow ?A
  inside the value before Pow_iff meets it.\<close>

declare pset_eq [simp del]

axiomatization sky :: "'a set set \<Rightarrow> 'a grp"
  where sky_r1: "cgrp (sky {x. x \<in> Pow A})" and sky_r3: "cgrp (sky {x. x \<in> S})"

declare sky_r1 [concept_intro]

ML \<open>
  val _ = S.expect
   [("registered: the entry and its shape",
      "cgrp (sky {x. x \<in> Pow ?x}); rules cgrp (sky {x. x \<in> Pow ?x}); completions of  | " ^
        "cgrp (sky {x. x \<subseteq> ?x}); rules cgrp (sky {x. x \<in> Pow ?x}); completions of ",
      KP.entries \<^const_name>\<open>sky\<close> \<^theory>),
    ("registered: the indexes and the sources agree", "true", KP.agree \<^theory>)]
\<close>

declare Pow_iff [concept_import_simp]

ML \<open>
  val _ = S.expect
   [("the rule added: no second entry, the row of the shape a completion of sky_r1 too",
      "cgrp (sky {x. x \<in> Pow ?x}); rules cgrp (sky {x. x \<in> Pow ?x}); completions of  | " ^
        "cgrp (sky {x. x \<subseteq> ?x}); rules cgrp (sky {x. x \<in> Pow ?x}); " ^
        "completions of cgrp (sky {x. x \<in> Pow ?x})",
      KP.entries \<^const_name>\<open>sky\<close> \<^theory>),
    ("the rule added: the indexes and the sources agree", "true", KP.agree \<^theory>)]
\<close>

declare Pow_iff [concept_import_simp del]

ML \<open>
  val _ = S.expect
   [("the rule deleted from the selector Simpset: the row stays",
      "cgrp (sky {x. x \<in> Pow ?x}); rules cgrp (sky {x. x \<in> Pow ?x}); completions of  | " ^
        "cgrp (sky {x. x \<subseteq> ?x}); rules cgrp (sky {x. x \<in> Pow ?x}); " ^
        "completions of cgrp (sky {x. x \<in> Pow ?x})",
      KP.entries \<^const_name>\<open>sky\<close> \<^theory>),
    ("the rule deleted: the indexes and the sources agree", "true", KP.agree \<^theory>)]
\<close>

declare sky_r1 [concept_intro del]

ML \<open>
  val _ = S.expect
   [("sky_r1 deleted: its rows go", "", KP.entries \<^const_name>\<open>sky\<close> \<^theory>),
    ("sky_r1 deleted: the indexes and the sources agree", "true", KP.agree \<^theory>)]
\<close>

declare sky_r3 [concept_intro]

lemma
  fixes a :: "'a set"
  shows True
proof -
  ML_val \<open>
    val _ = S.expect
     [("a goal on {x. x \<subseteq> a} through the shape of sky_r3 on ?S",
        "found: cgrp (sky {x. x \<subseteq> a}) by {cgrp (sky ?S)}; conditions []",
        C.search C.none \<^context> "cgrp (sky {x. x \<subseteq> a})"),
      ("sky_r3: the indexes and the sources agree", "true", KP.agree \<^theory>)];
  \<close>
  show ?thesis ..
qed


section \<open>A goal's variable bound to itself up to eta in comparison 2 (2.2 of the plan)\<close>

text \<open>Comparison 2 matches the form of the rule's value argument against the goal's, no
  schematic variable of the goal getting another value; under a binder Pattern.match binds ?F
  applied to a bound variable to \<open>\<lambda>x. ?F x\<close>, which is ?F up to eta.  sxe_f is
  registered before the selector Simpset writes fxe as gxe, so its entry has fxe; the goal on
  \<open>\<lambda>x. gxe (?F x)\<close> is that value argument in form: the equation is closed, and the
  theorem of the match with it gives the goal.  The match of the entry asked directly
  (match_entry, with in_form as the search gives it).\<close>

axiomatization sxe :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> 'a grp"
    and fxe :: "nat \<Rightarrow> nat" and gxe :: "nat \<Rightarrow> nat"
  where sxe_f: "cgrp (sxe h (\<lambda>x. fxe (h x)))" and fxe_gxe: "fxe n = gxe n"

declare sxe_f [concept_intro]

setup \<open>Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simp @{thm fxe_gxe}))\<close>

ML \<open>
  val ctxt = \<^context>;
  val goal = S.goal ctxt "cgrp (sxe ?F (\<lambda>x. gxe (?F x)))";
  val canonical = Concept_Reasoner.canonical;
  val sxe_f =
    the (find_first (fn {rule, ...} => Thm.eq_thm_prop (rule, @{thm sxe_f}))
      (Concept_Reasoner.entries_for ctxt goal));
  val match =
    Concept_Reasoner.match_entry ctxt
      {trace = false, in_form = SOME (K (Concept_Reasoner.form_of_value_arg ctxt)),
       goal_side = NONE, may_close = K true}
      goal sxe_f;
  val _ = S.expect
   [("the equation of gxe (?F x) against fxe (?h x) closed in comparison 2, the goal given",
      "closed: the goal",
      (case match of
        Concept_Reasoner.Structure {matched = {rule, ...}, forms = [SOME eq]} =>
          "closed: " ^
          (if canonical (Thm.prop_of (Lazy.force rule OF [eq])) aconv canonical goal
           then "the goal" else S.show ctxt (Thm.prop_of (Lazy.force rule OF [eq])))
      | Concept_Reasoner.Structure {forms = [NONE], ...} => "open"
      | Concept_Reasoner.Structure _ => "other forms"
      | Concept_Reasoner.Literal _ => "literal"
      | Concept_Reasoner.Not_Literal => "not literal"
      | Concept_Reasoner.Unmatched => "unmatched"))]
\<close>


section \<open>Every writing of an entry makes its shape (11.3 of the plan)\<close>

text \<open>Each writing of an entry makes its simplified shape with the simpset of that moment.  An
  earlier shape stays in the table as a row of the source that wrote it, and goes when that
  source is deleted; the record names the shape written last; at a merge the shapes of both
  parents stay, and of two records the first parent's holds.  qset_eq writes pset A as qset A.
  sxm_pow registered under pset_eq in one theory and under both in another: the two merged in
  either order have three entries, the record of the first parent, the same counts of goals,
  and the deletion takes all three.  sxr_pow registered again after pset_eq has left the
  simpset, without a deletion in between: the shape before and its record stay, so that
  B = Pow A in hand does not give cgrp (sxr G B); deleted and registered again, it does.
  sxo_pow registered under pset_eq, then again under both: three entries, the record at qset,
  each writing of a goal met literally by its own entry; the deletion takes all three.  Pinned as
  they are.\<close>

axiomatization qset :: "'a set \<Rightarrow> 'a set set"
  where qset_eq: "pset A = qset A"

ML \<open>
structure KW =
struct
  (*each entry of the theory on the constant c with the shape that its record names*)
  fun records c thy =
    let val ctxt = Proof_Context.init_global thy in
      Concept_Reasoner.theory_propositions thy
      |> filter (Term.exists_Const (fn (c', _) => c' = c))
      |> map (fn p =>
          S.show ctxt p ^ " ~> " ^
          (case Concept_Reasoner.simplified_shape ctxt p of
            SOME q => S.show ctxt q
          | NONE => "none"))
      |> sort_strings |> space_implode " | "
    end;
  (*the theory that the attribute text gives on the theorem of this name*)
  fun declared text name thy =
    let
      val ctxt = Proof_Context.init_global thy;
      val toks =
        Token.explode (Thy_Header.get_keywords thy) Position.none text |> filter Token.is_proper;
      val src =
        Attrib.check_src ctxt
          (Token.make_src (Token.content_of (hd toks), Position.none) (tl toks));
      val th = Global_Theory.get_thm thy name;
    in #2 (Thm.theory_attributes [Attrib.attribute_global thy src] th thy) end;
  fun child name parents f =
    Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));
end
\<close>

axiomatization sxm :: "'a grp \<Rightarrow> 'a set set \<Rightarrow> 'a grp"
  where sxm_pow: "grp G \<Longrightarrow> cgrp (sxm G (Pow A))"

ML \<open>
  val base = \<^theory>;
  val intro = KW.declared "concept_intro" "sxm_pow";
  val p1 = KW.child "Skeleton_Matching_Test_P1" [base] (KW.declared "simp" "pset_eq" #> intro);
  val p2 =
    KW.child "Skeleton_Matching_Test_P2" [base]
      (KW.declared "simp" "pset_eq" #> KW.declared "simp" "qset_eq" #> intro);
  val m12 = KW.child "Skeleton_Matching_Test_M12" [p1, p2] I;
  val m21 = KW.child "Skeleton_Matching_Test_M21" [p2, p1] I;
  val three =
    "grp ?x \<Longrightarrow> cgrp (sxm ?x (Pow ?x)); rules grp ?x \<Longrightarrow> cgrp (sxm ?x (Pow ?x)); " ^
      "completions of  | " ^
    "grp ?x \<Longrightarrow> cgrp (sxm ?x (pset ?x)); rules grp ?x \<Longrightarrow> cgrp (sxm ?x (Pow ?x)); " ^
      "completions of  | " ^
    "grp ?x \<Longrightarrow> cgrp (sxm ?x (qset ?x)); rules grp ?x \<Longrightarrow> cgrp (sxm ?x (Pow ?x)); " ^
      "completions of ";
  fun record_at shape =
    "grp ?x \<Longrightarrow> cgrp (sxm ?x (Pow ?x)) ~> grp ?x \<Longrightarrow> cgrp (sxm ?x (" ^ shape ^ " ?x)) | " ^
    "grp ?x \<Longrightarrow> cgrp (sxm ?x (pset ?x)) ~> none | " ^
    "grp ?x \<Longrightarrow> cgrp (sxm ?x (qset ?x)) ~> none";
  fun counted thy =
    map (K.counted C.simp (Proof_Context.init_global thy))
      ["cgrp (sxm G (pset A))", "cgrp (sxm G (qset A))"];
  val _ = S.expect
   [("the merge of the parents under pset_eq and under both: three entries, each of the rule",
      three, KP.entries \<^const_name>\<open>sxm\<close> m12),
    ("the merge: the record of the first parent", record_at "pset",
      KW.records \<^const_name>\<open>sxm\<close> m12),
    ("the merge: the indexes and the sources agree", "true", KP.agree m12),
    ("the merge in the other order: three entries", three, KP.entries \<^const_name>\<open>sxm\<close> m21),
    ("the merge in the other order: the record of its first parent", record_at "qset",
      KW.records \<^const_name>\<open>sxm\<close> m21),
    ("the merge in the other order: the same goals counted", commas (counted m12),
      commas (counted m21)),
    ("the merge: the deletion takes all three", "",
      KP.entries \<^const_name>\<open>sxm\<close> (KW.declared "concept_intro del" "sxm_pow" m12)),
    ("the merge in the other order: the deletion takes all three", "",
      KP.entries \<^const_name>\<open>sxm\<close> (KW.declared "concept_intro del" "sxm_pow" m21))]
\<close>

axiomatization sxr :: "'a grp \<Rightarrow> 'a set set \<Rightarrow> 'a grp"
  where sxr_pow: "grp G \<Longrightarrow> cgrp (sxr G (Pow A))"

declare pset_eq [simp]
declare sxr_pow [concept_intro]
declare pset_eq [simp del]
declare sxr_pow [concept_intro]

ML \<open>
  val _ = S.expect
   [("registered again without pset_eq, no deletion between: the shape before stays",
      "grp ?x \<Longrightarrow> cgrp (sxr ?x (Pow ?x)); rules grp ?x \<Longrightarrow> cgrp (sxr ?x (Pow ?x)); " ^
        "completions of  | " ^
      "grp ?x \<Longrightarrow> cgrp (sxr ?x (pset ?x)); rules grp ?x \<Longrightarrow> cgrp (sxr ?x (Pow ?x)); " ^
        "completions of ",
      KP.entries \<^const_name>\<open>sxr\<close> \<^theory>),
    ("registered again without pset_eq: the record of the shape before stays",
      "grp ?x \<Longrightarrow> cgrp (sxr ?x (Pow ?x)) ~> grp ?x \<Longrightarrow> cgrp (sxr ?x (pset ?x)) | " ^
      "grp ?x \<Longrightarrow> cgrp (sxr ?x (pset ?x)) ~> none",
      KW.records \<^const_name>\<open>sxr\<close> \<^theory>)]
\<close>

lemma
  fixes G :: "'a grp" and A :: "'a set" and B :: "'a set set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = C.assuming \<^context> ["B = Pow A"];
    val _ = S.expect
     [("registered again without pset_eq: B = Pow A in hand, the lookup", "2 goals, no plan",
        K.counted C.lookup ctxt "cgrp (sxr G B)"),
      ("registered again without pset_eq: B = Pow A in hand, the simplifier", "2 goals, no plan",
        K.counted C.simp ctxt "cgrp (sxr G B)")];
  \<close>
  show ?thesis ..
qed

declare sxr_pow [concept_intro del]
declare sxr_pow [concept_intro]

lemma
  fixes G :: "'a grp" and A :: "'a set" and B :: "'a set set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = C.assuming \<^context> ["B = Pow A"];
    val found =
      "3 goals, found: cgrp (sxr G B) by form [(cgrp (sxr G B) by sxr_pow " ^
        "[cond B = Pow A = True])]; conditions []";
    val _ = S.expect
     [("deleted and registered again: one entry",
        "grp ?x \<Longrightarrow> cgrp (sxr ?x (Pow ?x)); rules grp ?x \<Longrightarrow> cgrp (sxr ?x (Pow ?x)); " ^
          "completions of ",
        KP.entries \<^const_name>\<open>sxr\<close> \<^theory>),
      ("deleted and registered again: B = Pow A in hand, the lookup", found,
        K.counted C.lookup ctxt "cgrp (sxr G B)"),
      ("deleted and registered again: B = Pow A in hand, the simplifier", found,
        K.counted C.simp ctxt "cgrp (sxr G B)")];
  \<close>
  show ?thesis ..
qed

axiomatization sxo :: "'a grp \<Rightarrow> 'a set set \<Rightarrow> 'a grp"
  where sxo_pow: "grp G \<Longrightarrow> cgrp (sxo G (Pow A))"

declare pset_eq [simp]
declare sxo_pow [concept_intro]

ML \<open>
  val _ = S.expect
   [("registered under pset_eq: the entry and its shape",
      "grp ?x \<Longrightarrow> cgrp (sxo ?x (Pow ?x)); rules grp ?x \<Longrightarrow> cgrp (sxo ?x (Pow ?x)); " ^
        "completions of  | " ^
      "grp ?x \<Longrightarrow> cgrp (sxo ?x (pset ?x)); rules grp ?x \<Longrightarrow> cgrp (sxo ?x (Pow ?x)); " ^
        "completions of ",
      KP.entries \<^const_name>\<open>sxo\<close> \<^theory>),
    ("registered under pset_eq: the record",
      "grp ?x \<Longrightarrow> cgrp (sxo ?x (Pow ?x)) ~> grp ?x \<Longrightarrow> cgrp (sxo ?x (pset ?x)) | " ^
      "grp ?x \<Longrightarrow> cgrp (sxo ?x (pset ?x)) ~> none",
      KW.records \<^const_name>\<open>sxo\<close> \<^theory>)]
\<close>

declare qset_eq [simp]
declare sxo_pow [concept_intro]

ML \<open>
  val _ = S.expect
   [("registered again under qset_eq too: three entries, each of the rule",
      "grp ?x \<Longrightarrow> cgrp (sxo ?x (Pow ?x)); rules grp ?x \<Longrightarrow> cgrp (sxo ?x (Pow ?x)); " ^
        "completions of  | " ^
      "grp ?x \<Longrightarrow> cgrp (sxo ?x (pset ?x)); rules grp ?x \<Longrightarrow> cgrp (sxo ?x (Pow ?x)); " ^
        "completions of  | " ^
      "grp ?x \<Longrightarrow> cgrp (sxo ?x (qset ?x)); rules grp ?x \<Longrightarrow> cgrp (sxo ?x (Pow ?x)); " ^
        "completions of ",
      KP.entries \<^const_name>\<open>sxo\<close> \<^theory>),
    ("registered again: the record names the shape written last, the one before has none",
      "grp ?x \<Longrightarrow> cgrp (sxo ?x (Pow ?x)) ~> grp ?x \<Longrightarrow> cgrp (sxo ?x (qset ?x)) | " ^
      "grp ?x \<Longrightarrow> cgrp (sxo ?x (pset ?x)) ~> none | " ^
      "grp ?x \<Longrightarrow> cgrp (sxo ?x (qset ?x)) ~> none",
      KW.records \<^const_name>\<open>sxo\<close> \<^theory>),
    ("registered again: the indexes and the sources agree", "true", KP.agree \<^theory>)]
\<close>

lemma
  fixes G :: "'a grp" and A :: "'a set" and B :: "'a set set"
  shows True
proof -
  ML_val \<open>
    val _ = S.expect
     [("grp G unknown: the shape before is one more candidate", "5 goals, no plan",
        K.counted C.simp \<^context> "cgrp (sxo G (Pow A))")];
  \<close>
  show ?thesis ..
qed

lemma
  fixes G :: "'a grp" and A :: "'a set" and B :: "'a set set"
  assumes g [concept_intro]: "grp G"
  shows True
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    fun found s by = "1 goals, found: " ^ s ^ " by " ^ by ^ "; conditions []";
    val _ = S.expect
     [("each writing met literally: Pow A", found "cgrp (sxo G (Pow A))" "sxo_pow",
        K.counted C.simp ctxt "cgrp (sxo G (Pow A))"),
      ("each writing met literally: pset A, by the shape before",
        found "cgrp (sxo G (pset A))" "{grp ?G \<Longrightarrow> cgrp (sxo ?G (pset ?A))}",
        K.counted C.simp ctxt "cgrp (sxo G (pset A))"),
      ("each writing met literally: qset A",
        found "cgrp (sxo G (qset A))" "{grp ?G \<Longrightarrow> cgrp (sxo ?G (qset ?A))}",
        K.counted C.simp ctxt "cgrp (sxo G (qset A))")];
  \<close>
  show ?thesis ..
qed

declare sxo_pow [concept_intro del]

ML \<open>
  val _ = S.expect
   [("the deletion takes all three", "", KP.entries \<^const_name>\<open>sxo\<close> \<^theory>),
    ("the deletion: the indexes and the sources agree", "true", KP.agree \<^theory>)]
\<close>


end
