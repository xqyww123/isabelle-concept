(*A declaration that import withholds from a copy that is too general is registered as a template
  rule (9 of CONCEPT_E_DIRECTION_PLAN.md): what a site registers, what a fact on the substructure
  gives, the trigger premise, the names, deletions.  Each check is an assertion; what is
  checked goes to withheld_template_test.out next to this theory*)
theory Withheld_Template_Test
  imports Concept.Concept
begin

ML \<open>
structure WT =
struct

val out = Path.append (Resources.master_directory \<^theory>) (Path.basic "withheld_template_test.out");
val _ = File.write out "";
fun note s = File.append out (s ^ "\n");
fun check name b = (note ((if b then "PASS " else "FAIL ") ^ name); \<^assert> b);

fun str ctxt t =
  Syntax.unparse_term (Config.put show_types false ctxt)
    (singleton (Proof_Context.standard_term_uncheck ctxt) t)
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of |> split_lines
  |> map Symbol.trim_blanks |> space_implode " ";

fun source_text src =
  space_implode " " (Long_Name.base_name (#1 (Token.name_of_src src)) ::
    map Token.content_of (Token.args_of_src src));

(*the template rules of the context whose statement has the text, each with its name, the number
  of its trigger premise and its list*)
fun rules ctxt text =
  Template_Store.rules_of (Context.Proof ctxt)
  |> filter (String.isSubstring text o str ctxt o Thm.prop_of o #thm)
  |> map (fn {thm, binding, trigger, list, ...} =>
      (note ("  rule " ^ Binding.long_name_of binding ^ " (" ^ string_of_int trigger ^ ") [" ^
          commas (map source_text list) ^ "]: " ^ str ctxt (Thm.prop_of thm));
        (Binding.long_name_of binding, trigger, map source_text list)));

(*in any order*)
fun registers name ctxt text expected =
  let val sorted = sort (fast_string_ord o apply2 #1)
  in check name (sorted (rules ctxt text) = sorted expected) end;

(*the instances that the walks of the package make, in their order*)
val made = Unsynchronized.ref ([]: (string * thm) list);
fun take () = rev (! made) before made := [];

fun by_simp ctxt =
  can (fn t => Goal.prove ctxt [] [] t (fn {context, ...} => asm_simp_tac context 1));

end
\<close>

setup \<open>
  Context.theory_map
    (Template_Rules.observe_instances (fn insts => WT.made := rev insts @ ! WT.made))
\<close>


section \<open>What a site registers\<close>

concept 'a ws = carrier :: "'a set" + mult :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
concept 'a wm = "'a ws" + one :: 'a
concept 'a wg = "'a wm" + inv :: "'a \<Rightarrow> 'a"

consts wP :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

lemma (in ws) closed [simp, intro]: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> mult x y \<in> carrier" sorry
lemma (in wm) one_closed [simp]: "one \<in> carrier" sorry
lemma (in wg) inv_law [simp]:
  "x \<in> carrier \<Longrightarrow> inv x \<in> carrier"
  "x \<in> carrier \<Longrightarrow> mult (inv x) x = one" sorry

concept_instance (in wg) sub: wg
  where carrier = H (transparent) mult = mult (transparent) one = one (transparent)
    inv = inv (transparent)
  if subset: "H \<subseteq> carrier"
  for H :: "'a set"
  sorry

ML \<open>
val _ = WT.registers "closed at wg.sub: what is withheld, in one list" \<^context> "ws.mult"
  [("ws.closed", 1, ["simp", "intro"])];
val _ = WT.registers "one_closed" \<^context> "wm.one" [("wm.one_closed", 1, ["simp"])];
val _ = WT.registers "of the fact inv_law the first; its second law speaks of no parameter" \<^context>
  "wg.inv" [("wg.inv_law_1", 1, ["simp"])];
\<close>

text \<open>a fact on the substructure to which the templates are applied, by \<open>apply_templates\<close> or by
  the flag, gives the instances, with their declarations and under names below its own\<close>

lemma
  assumes N: "wg (wg.sub M N)" and x: "x \<in> N" and y: "y \<in> N"
  shows "ws.mult (wm.ws (wg.wm M)) x (wg.inv M y) \<in> N"
proof -
  let ?goal = "ws.mult (wm.ws (wg.wm M)) x (wg.inv M y) \<in> N"
  ML_val \<open>WT.check "nothing applied: the goal is left" (not (WT.by_simp \<^context>
    \<^prop>\<open>x \<in> N \<Longrightarrow> y \<in> N \<Longrightarrow> ws.mult (wm.ws (wg.wm M)) x (wg.inv M y) \<in> N\<close>))\<close>
  {
    note N [apply_templates]
    have ?goal using x y by simp
  }
  {
    note [[auto_apply_templates]]
    note K = N
    have ?goal using x y by simp
    have "ws.mult (wm.ws (wg.wm M)) x y \<in> N" using x y by (rule K.closed)
    ML_val \<open>
      WT.check "names below the fact, the segment of the concept may be left out"
        (Thm.eq_thm_prop (@{thm K.closed}, @{thm K.ws.closed}) andalso
          forall (can (Proof_Context.get_thm \<^context>)) ["K.one_closed", "K.inv_law_1"]);
    \<close>
    use_concept K: "wg (wg.sub M N)" by (rule N)
    ML_val \<open>
      WT.check "use_concept by the same name: one theorem under it"
        (length (Proof_Context.get_thms \<^context> "K.closed") = 1);
    \<close>
    have "ws.mult (wm.ws (wg.wm M)) x y \<in> N" using x y by (rule K.closed)
  }
  show ?goal using N [apply_templates] x y by simp
qed


section \<open>Deletions\<close>

text \<open>the list of the site changes, a rule that the user has declared on the same copy stays\<close>

declare wg.sub.closed [template [dest]]
ML \<open>
(*the lists of the site's rules, beside the user's rule*)
fun closed_lists name ctxt lists =
  let
    val order = sort (list_ord fast_string_ord);
    val (users, sites) =
      WT.rules ctxt "?y \<in> ?H\<rbrakk> \<Longrightarrow> ws.mult (wm.ws (wg.wm ?S)) ?x ?y"
      |> List.partition (fn (a, _, _) => a = "Withheld_Template_Test.wg.sub.ws.closed");
  in
    WT.check name
      (map #3 users = [["dest"]] andalso order (map #3 sites) = order lists andalso
        forall (fn (a, i, _) => a = "ws.closed" andalso i = 1) sites)
  end;
fun closed name ctxt list = closed_lists name ctxt (the_list list);
\<close>

declare (in ws) closed [simp del]
ML \<open>closed "closed [simp del]: intro stays" \<^context> (SOME ["intro"])\<close>

lemma
  assumes N: "wg (wg.sub M N)" and "x \<in> N" "y \<in> N"
  shows "ws.mult (wm.ws (wg.wm M)) x y \<in> N"
proof -
  note N [apply_templates]
  ML_val \<open>WT.check "after closed [simp del] simp leaves the goal" (not (WT.by_simp \<^context>
    \<^prop>\<open>x \<in> N \<Longrightarrow> y \<in> N \<Longrightarrow> ws.mult (wm.ws (wg.wm M)) x y \<in> N\<close>))\<close>
  show ?thesis using assms(2,3) by blast
qed

declare (in ws) closed [simp]
ML \<open>closed "closed [simp] again" \<^context> (SOME ["intro", "simp"])\<close>
declare (in ws) closed [simp]
ML \<open>closed "closed [simp] twice: once in the list" \<^context> (SOME ["intro", "simp"])\<close>
declare (in ws) closed [rule del]
ML \<open>closed "closed [rule del]: intro is gone" \<^context> (SOME ["simp"])\<close>
declare (in ws) closed [iff]
ML \<open>closed "closed [iff]" \<^context> (SOME ["simp", "iff"])\<close>
declare (in ws) closed [simp del]
ML \<open>closed "closed [simp del]: the classical half of iff is left" \<^context> (SOME ["iff", "simp del"])\<close>
declare (in ws) closed [simp del]
ML \<open>closed "closed [simp del] again" \<^context> (SOME ["iff", "simp del"])\<close>
declare (in ws) closed [iff del]
ML \<open>closed "closed [iff del]: no rule" \<^context> NONE\<close>
declare (in ws) closed [iff]
declare (in ws) closed [simp del]
declare (in ws) closed [rule del]
ML \<open>closed "closed [iff], [simp del], [rule del]: no rule" \<^context> NONE\<close>
declare (in ws) closed [iff]
declare (in ws) closed [rule del]
declare (in ws) closed [dest]
ML \<open>closed "closed [iff], [rule del], [dest]" \<^context> (SOME ["iff", "rule del", "dest"])\<close>
declare (in ws) closed [iff del]
ML \<open>closed "closed [iff del] again: no rule" \<^context> NONE\<close>
declare (in ws) closed [simp, intro]
ML \<open>closed "closed [simp, intro]" \<^context> (SOME ["simp", "intro"])\<close>


section \<open>The trigger premise\<close>

text \<open>the parameter that a view lays bare: the premise about the instance, not the one about the
  host\<close>

concept_instance (in wm) cut: wm
  where carrier = "K \<inter> carrier" (transparent) mult = mult (transparent) one = one (transparent)
  for K :: "'a set"
  sorry

concept 'a wv = at :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" + au :: 'a + av: "'a wm"
  where carrier = UNIV mult = at one = au

ML \<open>
val _ = WT.registers "wv.av: the second premise" \<^context> "wv.at"
  [("wm.cut.ws.closed", 2, ["simp", "intro"])];
\<close>

lemma
  assumes M: "wv M" and A: "wm (wm.cut (wv.av M) A)"
  shows True
proof -
  ML_val \<open>WT.take ()\<close>
  note M [apply_templates]
  ML_val \<open>WT.check "wv M alone gives nothing" (null (WT.take ()))\<close>
  note A [apply_templates]
  ML_val \<open>
    val made = map (WT.str \<^context> o Thm.prop_of o #2) (WT.take ());
    val _ = app (fn s => WT.note ("  made " ^ s)) made;
    val _ = WT.check "the fact on the instance gives closure on A" (made =
        ["\<lbrakk>wv M; ?x \<in> A; ?y \<in> A\<rbrakk> \<Longrightarrow> wv.at M ?x ?y \<in> A",
         "wv M \<Longrightarrow> wv.au M \<in> A"]);
  \<close>
  show ?thesis ..
qed

text \<open>the first premise leaves a variable that no match binds\<close>

lemma (in wg) in_sub [simp]: "wg (wg.sub \<S> K) \<Longrightarrow> mult one one \<in> carrier" sorry

ML \<open>
val _ = WT.registers "in_sub at wg.sub: the second premise" \<^context>
  "\<rbrakk> \<Longrightarrow> ws.mult (wm.ws (wg.wm ?S)) (wm.one (wg.wm ?S)) (wm.one (wg.wm ?S)) \<in> ?H"
  [("wg.in_sub", 2, ["simp"])];
\<close>

lemma
  assumes N: "wg (wg.sub M N)" and A: "wg (wg.sub (wg.sub M N) A)"
  shows "ws.mult (wm.ws (wg.wm M)) (wm.one (wg.wm M)) (wm.one (wg.wm M)) \<in> N"
proof -
  ML_val \<open>WT.take ()\<close>
  note N [apply_templates]
  ML_val \<open>WT.check "in_sub: nothing at the first fact"
    (not (exists (fn (name, _) => Long_Name.base_name name = "in_sub") (WT.take ())))\<close>
  note A [apply_templates]
  ML_val \<open>WT.check "in_sub: its instance at the second"
    (exists (fn (name, _) => Long_Name.base_name name = "in_sub") (WT.take ()))\<close>
  show ?thesis using N [apply_templates] by simp
qed

text \<open>a variable that a premise of the rule's own would take from a fact at hand does not count as
  given: the membership rule of a substructure is triggered by the fact on the inner substructure.
  The check of inner at wg.sub also pins the order of step 4a of the judgement (5 of
  CONCEPT_DESIGN_E_IMPORT.md): the left side of its copy matches the copy's own premise ?x \<in> ?K,
  and the copy stays a template rule as that step comes after the two tests\<close>

lemma (in wg) inner [simp]: "x \<in> K \<Longrightarrow> wg (wg.sub \<S> K) \<Longrightarrow> x \<in> carrier" sorry
lemma (in wg) inner_inv [intro]: "x \<in> K \<Longrightarrow> wg (wg.sub \<S> K) \<Longrightarrow> inv x \<in> carrier" sorry
lemma (in wg) inner_dest [dest]:
  "inv (inv x) \<in> carrier \<Longrightarrow> y \<in> K \<Longrightarrow> wg (wg.sub \<S> K) \<Longrightarrow> wP x y" sorry

ML \<open>
val _ = WT.registers "inner at wg.sub: the third premise" \<^context>
  "wg (wg.sub (wg.sub ?S ?H) ?K)\<rbrakk> \<Longrightarrow> ?x \<in> ?H" [("wg.inner", 3, ["simp"])];
val _ = WT.registers "inner_inv, intro: the third premise" \<^context>
  "wg (wg.sub (wg.sub ?S ?H) ?K)\<rbrakk> \<Longrightarrow> wg.inv ?S ?x \<in> ?H" [("wg.inner_inv", 3, ["intro"])];
val _ = WT.registers "inner_dest, dest: the fourth premise" \<^context>
  "wg (wg.sub (wg.sub ?S ?H) ?K)\<rbrakk> \<Longrightarrow> wP ?x ?y" [("wg.inner_dest", 4, ["dest"])];
\<close>

lemma
  assumes N: "wg (wg.sub M N)" and A: "wg (wg.sub (wg.sub M N) A)" and x: "x \<in> A"
  shows "x \<in> N"
proof -
  ML_val \<open>WT.take ()\<close>
  note N [apply_templates]
  ML_val \<open>WT.check "inner: no instance at the fact on the outer substructure"
    (not (exists (fn (name, _) => Long_Name.base_name name = "inner") (WT.take ())))\<close>
  ML_val \<open>WT.check "inner: the goal is left"
    (not (WT.by_simp \<^context> \<^prop>\<open>x \<in> A \<Longrightarrow> x \<in> N\<close>))\<close>
  note A [apply_templates]
  ML_val \<open>
    val made =
      WT.take () |> filter (fn (name, _) => Long_Name.base_name name = "inner")
      |> map (WT.str \<^context> o Thm.prop_of o #2);
    val _ = app (fn s => WT.note ("  made " ^ s)) made;
    val _ = WT.check "inner: at the fact on the inner one, no variable left"
      (made = ["\<lbrakk>concept (wg.sub M N); ?x \<in> A\<rbrakk> \<Longrightarrow> ?x \<in> N"]);
  \<close>
  show ?thesis using N x by simp
qed

text \<open>an inner substructure that only a search would find gives no rule; its fact is to be stated\<close>

lemma
  assumes N: "wg (wg.sub M N)" and I: "\<And>A. A \<in> F \<Longrightarrow> wg (wg.sub (wg.sub M N) A)"
    and A: "A \<in> F" and x: "x \<in> A"
  shows "x \<in> N"
proof -
  note N [apply_templates]
  ML_val \<open>WT.check "inner: nothing for a member of a family"
    (not (WT.by_simp \<^context> \<^prop>\<open>A \<in> F \<Longrightarrow> x \<in> A \<Longrightarrow> x \<in> N\<close>))\<close>
  have B: "wg (wg.sub (wg.sub M N) A)" by (rule I [OF A])
  show ?thesis using B [apply_templates] N x by simp
qed

text \<open>a pattern without a variable that asks for something withholds whatever is left out: the
  trigger premise is the first with every variable; without one there is no rule\<close>

consts wQ :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"
consts wK :: "'a wm"
declare [[concept_import_too_general "wQ _ _"]]

lemma (in wm) q_unit [simp]: "wQ carrier one" sorry
lemma (in wm) q_own [simp]: "wm (wm.cut \<S> K) \<Longrightarrow> wQ K one" sorry
lemma (in wm) q_apart [simp]: "wm (wm.cut wK K) \<Longrightarrow> wQ (K \<inter> carrier) one" sorry

ML \<open>
val _ = WT.registers "wQ, at wv.av: q_unit by the first premise, q_own by the second" \<^context> "wv ?\<S>"
  (WT.rules \<^context> "wv.at ?\<S>" @ WT.rules \<^context> "wv.au ?\<S> \<in>" @
    [("wm.q_unit", 1, ["simp"]), ("wm.q_own", 2, ["simp"])]);
val _ = WT.check "q_apart, no premise has every variable: a name and no rule"
  (WT.str \<^context> (Thm.prop_of @{thm wv.av.q_apart}) =
    "\<lbrakk>wv ?\<S>; wm (wm.cut wK ?K)\<rbrakk> \<Longrightarrow> wQ ?K (wv.au ?\<S>)" andalso
   null (filter (fn (a, _, _) => a = "wm.q_apart") (WT.rules \<^context> "wQ")));
\<close>


section \<open>Two sites in a row\<close>

text \<open>a law of a unit, first withheld at a view, then at a view of a further host: the first site
  registers it, the second does not\<close>

concept 'a dm = carrier :: "'a set" + one :: 'a
concept 'a dg = "'a dm" + inv :: "'a \<Rightarrow> 'a"
consts dfz :: "'a set \<Rightarrow> 'a"
lemma (in dg) dz [simp]: "dfz carrier = one" sorry
concept 'a dh = "'a dm" + v: "'a dg" where carrier = carrier one = one inv = "\<lambda>x. x"
concept 'a dw = "'a dm" + w: "'a dh" where carrier = carrier one = one

ML \<open>
val _ = WT.registers "dh.v registers, dw.w does not" \<^context> "dfz" [("dg.dz", 1, ["simp"])];
\<close>

lemma
  assumes M: "dh (dw.w M)"
  shows "dfz (dm.carrier M) = dm.one M"
  using M [apply_templates] by simp


section \<open>A concept fact of a theory\<close>

text \<open>a rule that is declared after the fact gives its instance at once; what is made stays when
  the rule goes\<close>

consts tM :: "'a wg"
consts tN :: "'a set"
lemma tN: "wg (wg.sub tM tN)" sorry
template_instantiation tN

ML \<open>
val _ = WT.check "the instances at tN" (WT.by_simp \<^context>
  \<^prop>\<open>x \<in> tN \<Longrightarrow> y \<in> tN \<Longrightarrow> ws.mult (wm.ws (wg.wm tM)) x (wg.inv tM y) \<in> tN\<close>);
\<close>

consts wR :: "'a set \<Rightarrow> 'a \<Rightarrow> bool"
lemma (in ws) later [simp]: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> wR carrier (mult x y)" sorry

ML \<open>
fun at_tN ctxt = WT.by_simp ctxt
  \<^prop>\<open>x \<in> tN \<Longrightarrow> y \<in> tN \<Longrightarrow> wR tN (ws.mult (wm.ws (wg.wm tM)) x y)\<close>;
val _ = WT.check "the instance of a later rule at tN" (at_tN \<^context>);
\<close>

declare (in ws) later [simp del]

ML \<open>
val _ = WT.registers "after its deletion: no rule at wg.sub" \<^context> "wR ?H" [];
val _ = WT.check "and the instance stays" (at_tN \<^context>);
\<close>

text \<open>the two halves of iff: at a fact that comes later simp has no rule, the classical tools have
  one\<close>

declare (in ws) later [iff]
declare (in ws) later [simp del]

lemma
  assumes N: "wg (wg.sub M N)" and x: "x \<in> N" and y: "y \<in> N"
  shows "wR N (ws.mult (wm.ws (wg.wm M)) x y)"
proof -
  note N [apply_templates]
  ML_val \<open>WT.check "iff, simp del: simp leaves the goal" (not (WT.by_simp \<^context>
    \<^prop>\<open>x \<in> N \<Longrightarrow> y \<in> N \<Longrightarrow> wR N (ws.mult (wm.ws (wg.wm M)) x y)\<close>))\<close>
  show ?thesis using x y by blast
qed

declare (in ws) later [iff del]

text \<open>a copy that shows no structure and that no pattern matches is a template rule too where no
  rule from before does what it does: \<open>carrier ?S = {}\<close> does not meet the goal \<open>tN = {}\<close>.  The second
  law of \<open>inv_law\<close> above is met by the rule itself\<close>

lemma (in ws) not_empty [simp]: "carrier \<noteq> {}" sorry

ML \<open>
val _ = WT.registers "not_empty" \<^context> "?H \<noteq> {}" [("ws.not_empty", 1, ["simp"])];
val _ = WT.check "not_empty: the goal at tN" (WT.by_simp \<^context> \<^prop>\<open>tN \<noteq> {}\<close>);
\<close>


section \<open>Names\<close>

text \<open>a rule without a name takes the first that a later note gives; a further name of the rule
  changes nothing; a rule that the user has deleted is registered again at a declaration\<close>

lemma (in ws) [simp]: "x \<in> carrier \<Longrightarrow> wR carrier (mult x x)" sorry
ML \<open>val _ = WT.registers "without a name" \<^context> "wR ?H" [("", 1, ["simp"])]\<close>

lemma (in ws) dbl [simp]: "x \<in> carrier \<Longrightarrow> wR carrier (mult x x)" sorry
ML \<open>val _ = WT.registers "a later name" \<^context> "wR ?H" [("ws.dbl", 1, ["simp"])]\<close>

lemmas (in ws) ws_intros [intro] = dbl
ML \<open>
val _ = WT.registers "a further name" \<^context> "wR ?H" [("ws.dbl", 1, ["simp", "intro"])];
\<close>

declare wg.sub.dbl [template del]
ML \<open>val _ = WT.registers "deleted by the user" \<^context> "wR ?H" []\<close>

declare (in ws) dbl [simp]
ML \<open>
val _ = WT.registers "declared again" \<^context> "wR ?H" [("ws.dbl", 1, ["simp", "intro"])];
\<close>


section \<open>The names of the variables of a copy\<close>

text \<open>where a parameter of the site and a variable of the rule have one name, the rule's variable
  keeps it, as at a stock interpretation: the parameter of \<open>sub\<close> is \<open>H\<close>, that of \<open>nrm\<close> is \<open>N\<close>\<close>

concept_instance (in wg) nrm: wg
  where carrier = N (transparent) mult = mult (transparent) one = one (transparent)
    inv = inv (transparent)
  if sub: "wg (sub N)"
  for N :: "'a set"
  sorry

declare wg.nrm.sub [template_chain!]

lemma (in ws) mem [simp]: "x \<in> H \<Longrightarrow> H \<subseteq> carrier \<Longrightarrow> x \<in> carrier" sorry

ML \<open>
val _ = WT.registers "mem at sub, whose parameter gives way" \<^context>
  "\<lbrakk>concept (wg.sub ?S ?Ha); ?x \<in> ?H; ?H \<subseteq> ?Ha\<rbrakk> \<Longrightarrow> ?x \<in> ?Ha" [("ws.mem", 1, ["simp"])];
val _ = WT.registers "mem at nrm" \<^context>
  "\<lbrakk>concept (wg.nrm ?S ?N); ?x \<in> ?H; ?H \<subseteq> ?N\<rbrakk> \<Longrightarrow> ?x \<in> ?N" [("ws.mem", 1, ["simp"])];
\<close>

lemma
  assumes S: "wg (wg.sub M K)"
  shows True
proof -
  note S [apply_templates]
  use_concept U: "wg (wg.sub M K)" by (rule S)
  ML_val \<open>WT.check "an instance and the copy that use_concept makes: one proposition"
    (Thm.eq_thm_prop (@{thm S.mem}, @{thm U.mem}))\<close>
  show True ..
qed

lemma
  assumes N: "wg (wg.nrm M K)"
  shows "x \<in> A \<Longrightarrow> A \<subseteq> K \<Longrightarrow> x \<in> K"
proof -
  ML_val \<open>WT.take ()\<close>
  note N [apply_templates]
  ML_val \<open>
    WT.check "the instances from nrm and from its condition: one proposition, one name"
      (case WT.take () |> filter (String.isSubstring ".mem" o #1) of
        [(a, th), (b, th')] => a = b andalso Thm.eq_thm_prop (th, th')
      | _ => false)
  \<close>
  show "x \<in> A \<Longrightarrow> A \<subseteq> K \<Longrightarrow> x \<in> K" by (rule N.mem[where H = A])
qed


section \<open>In an open block\<close>

text \<open>what a site registers for a rule of the block is there at once, in the block\<close>

context wm
begin

lemma late [simp]: "x \<in> carrier \<Longrightarrow> mult x x \<in> carrier" sorry

ML \<open>
val _ = WT.check "late, in the block, at each of the two sites"
  (map #1 (WT.rules \<^context> "ws.mult (wm.ws (wg.wm ?S)) ?x ?x \<in> ?H") = ["wm.late"] andalso
    map #1 (WT.rules \<^context> "ws.mult (wm.ws (wg.wm ?S)) ?x ?x \<in> ?N") = ["wm.late"]);
\<close>

lemma
  assumes N: "wg (wg.sub M N)" and x: "x \<in> N"
  shows "ws.mult (wm.ws (wg.wm M)) x x \<in> N"
  using N [apply_templates] x by simp

end


section \<open>A copy that a rule of an earlier site covers\<close>

text \<open>the parameter of \<open>wmap\<close> is a whole structure.  Of the rules that come through the view \<open>add\<close>,
  which shares the carrier, the rule of the concept does not take the left side
  \<open>one (add ?R) \<in> carrier ?R\<close>; the rule that \<open>add\<close> declares does: no template rule\<close>

concept 'a wr = "'a wm" + add: "'a wm" where carrier = carrier
concept 'a wh = src: "'a wr" + eta :: "'a \<Rightarrow> 'a"

concept_instance wmap: wh
  where src = R eta = f (transparent)
  if ring: "wr R"
  for R :: "'a wr" and f :: "'a \<Rightarrow> 'a"
  sorry

ML \<open>
val _ = WT.check "wmap: the laws of add are only withheld" (null (WT.rules \<^context> "wmap ?R ?f"));
\<close>


text \<open>for Withheld_Merge_B and Withheld_Merge_C\<close>

lemma (in ws) both [iff]: "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> wR carrier (mult (mult x y) y)" sorry

end
