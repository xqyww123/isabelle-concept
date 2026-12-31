(*test of the import of the declarations trans and sym: the copies, what Calculation and the
  engine of extended_cong get of them, a copy that Calculation covers, deletions, views, instances
  in a concept, the concept's own structure variable, use_concept and merges
  (CONCEPT_IMPORT_TRANS_SYM_PLAN.md, Part A, section 7; concept E, 2026-12-23)*)
theory Calculation_Test
  imports Concept.Concept
begin

ML \<open>
structure CTest =
struct

val out_path =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "calculation_test.out");
val lines = Unsynchronized.ref ([]: string list);
val failures = Unsynchronized.ref ([]: string list);

fun out s =
  (Unsynchronized.change lines (cons s);
   File.write out_path (cat_lines (rev (! lines)) ^ "\n"));

fun check label ok = (out ((if ok then "ok    " else "WRONG ") ^ label);
  if ok then () else Unsynchronized.change failures (cons label));

(*printed with the uncheck phase of Isabelle alone, which contracts abbreviations*)
fun shown_term ctxt t =
  Syntax.unparse_term (Config.put show_types false ctxt)
    (singleton (Proof_Context.standard_term_uncheck ctxt) t)
  |> Pretty.string_of |> YXML.parse_body |> XML.content_of;

fun shown ctxt th = shown_term ctxt (Thm.prop_of th);

(*the rules of Calculation of a kind, the latest first*)
fun rules ctxt "trans" = Calculation.get_trans_rules ctxt
  | rules ctxt _ = Calculation.get_sym_rules ctxt;

fun is_rule ctxt kind th = exists (fn rule => Thm.eq_thm_prop (rule, th)) (rules ctxt kind);

(*the position of the rule among those of its kind, the latest first; ~1 for none*)
fun position ctxt kind th = find_index (fn rule => Thm.eq_thm_prop (rule, th)) (rules ctxt kind);

(*the fact of this name, one theorem*)
fun named ctxt name =
  (case try (Proof_Context.get_thms ctxt) name of
    SOME [th] => SOME th
  | _ => NONE);

(*the fact of this name, and whether it is a rule of the kind*)
fun rule_state ctxt kind name =
  (case named ctxt name of
    SOME th =>
      let val declared = is_rule ctxt kind th in
        out ("  " ^ name ^ ": " ^ shown ctxt th ^ "   " ^
          (if declared then "a " else "no ") ^ kind ^ " rule");
        SOME declared
      end
  | NONE => (out ("  " ^ name ^ ": no such fact"); NONE));

(*the fact of this name is a rule of the kind; is named but no rule of the kind*)
fun declared ctxt kind name = rule_state ctxt kind name = SOME true;
fun undeclared ctxt kind name = rule_state ctxt kind name = SOME false;

(*the site of an instance by its name without the theory*)
fun site ctxt name =
  find_first (fn full => Long_Name.implode (tl (Long_Name.explode full)) = name orelse full = name)
    (Concept_Import.site_names (Proof_Context.theory_of ctxt));

(*what a site holds, each copy with the attributes it got*)
fun held ctxt name =
  (case site ctxt name of
    SOME full =>
      Concept_Import.copies_at (Proof_Context.theory_of ctxt) full
      |> map (fn {copy, sources, ...} => (copy, map (#1 o Token.name_of_src) sources))
  | NONE => []);

(*the site holds the copy with this text in it with the attribute, and it alone*)
fun held_copy ctxt name attribute part =
  let
    val found =
      held ctxt name |> filter (fn (copy, attributes) =>
        member (op =) attributes attribute andalso String.isSubstring part (shown ctxt copy));
    val _ =
      out ("  " ^ name ^ " holds with " ^ attribute ^ " and " ^ part ^ ": " ^
        commas (map (shown ctxt o #1) found));
  in (case found of [(copy, _)] => SOME copy | _ => NONE) end;

(*the site holds this copy, with whatever attributes*)
fun holds ctxt name th =
  let val found = exists (fn (copy, _) => Thm.eq_thm_prop (copy, th)) (held ctxt name)
  in out ("  " ^ name ^ " holds " ^ shown ctxt th ^ ": " ^ Bool.toString found); found end;

fun dump ctxt name =
  (out ("  site " ^ name ^ ":");
   held ctxt name |> List.app (fn (copy, attributes) =>
     out ("    " ^ shown ctxt copy ^ "   [" ^ commas attributes ^ "]")));

(*the notes of a concept with the attribute and this text in them, as they are shown*)
fun notes ctxt concept attribute part =
  let
    val thy = Proof_Context.theory_of ctxt;
    val found =
      Concept_Import.notes_of thy (Sign.intern_const thy concept)
      |> filter (fn {rule, sources, ...} =>
          exists (fn src => #1 (Token.name_of_src src) = attribute) sources andalso
          String.isSubstring part (shown ctxt rule))
      |> map (fn {rule, through_body, ...} =>
          shown ctxt rule ^ (if through_body then "   through an instance in a concept" else ""));
    val _ =
      out ("  notes of " ^ concept ^ " with " ^ attribute ^ " and " ^ part ^ ": " ^ commas found);
  in found end;

fun note_count ctxt concept =
  let val thy = Proof_Context.theory_of ctxt
  in length (Concept_Import.notes_of thy (Sign.intern_const thy concept)) end;

(*the engine's transitivity and symmetry rules of a relation R, which need not be registered,
  as extended_cong_test.ML looks them up: by the instance \<lambda>x y. R x y*)
fun engine_rule lookup ctxt R =
  let val T = Term.domain_type (Term.fastype_of R)
  in lookup ctxt 0 (Thm.cterm_of ctxt (Abs ("x", T, Abs ("y", T, HOLogic.mk_Trueprop (R $ Bound 1 $ Bound 0))))) end;

val transitivity = engine_rule Simplifier.transitivity;
val symmetry = engine_rule Simplifier.symmetry;

(*the elim rules that Pure's rule finds for the fact and the goal*)
fun elim_rules ctxt fact goal =
  flat (Context_Rules.find_rules ctxt false [Thm.assume (Thm.cterm_of ctxt fact)] goal);

(*a theory of these commands on the parents*)
fun theory_of_text name parents text =
  let
    val thy = Theory.begin_theory (name, Position.none) parents;
    fun run [] st = st
      | run (tr :: trs) st =
          (case Toplevel.command_errors tr st of
            ([], SOME st') => run trs st'
          | (errs, _) => error (cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs)));
  in
    Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text
    |> (fn trs => run trs (Toplevel.make_state (SOME (Context.Theory thy))))
    |> Toplevel.theory_of |> Theory.end_theory
  end;

fun finish () =
  (out ("failures: " ^ string_of_int (length (! failures)));
   if null (! failures) then () else error ("calculation_test: " ^ commas (rev (! failures))));

end
\<close>

concept 'a rel = carrier :: "'a set" + r :: "'a \<Rightarrow> 'a \<Rightarrow> bool" + s :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes r_refl: "r x x"

lemma (in rel) r_trans [trans]: "r x y \<Longrightarrow> r y z \<Longrightarrow> r x z" sorry
lemma (in rel) r_sym [sym]: "r x y \<Longrightarrow> r y x" sorry

consts myr :: "nat \<Rightarrow> nat \<Rightarrow> bool"  mys :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  myr4 :: "nat \<Rightarrow> nat \<Rightarrow> bool"  mys4 :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  myr5 :: "nat \<Rightarrow> nat \<Rightarrow> bool"  mys5 :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  myr6 :: "nat \<Rightarrow> nat \<Rightarrow> bool"  mys6 :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  myc :: bool


section \<open>C1: an instance that rewrites the relations, without a condition\<close>

concept_instance i1: rel
  where carrier = "UNIV :: nat set" (transparent)  r = myr (transparent)  s = mys (transparent)
  sorry

ML \<open>
val _ = CTest.check "C1 i1: the trans copy is held with Pure.trans"
  (is_some (CTest.held_copy \<^context> "i1" "Pure.trans" "myr ?x ?y"));
val _ = CTest.check "C1 i1: the sym copy is held with Pure.sym"
  (is_some (CTest.held_copy \<^context> "i1" "Pure.sym" "myr ?x ?y"));
val _ = CTest.check "C1 i1.r_trans: named, a trans rule" (CTest.declared \<^context> "trans" "i1.r_trans");
val _ = CTest.check "C1 i1.r_sym: named, a sym rule" (CTest.declared \<^context> "sym" "i1.r_sym");
val _ = CTest.check "C1 i1: the held copy is the named one"
  (case (CTest.held_copy \<^context> "i1" "Pure.trans" "myr ?x ?y", CTest.named \<^context> "i1.r_trans") of
    (SOME th, SOME th') => Thm.eq_thm_prop (th, th')
  | _ => false);
\<close>

lemma c1_symmetric: assumes "myr a b" shows "myr b a"
proof -
  ML_val \<open>
    val th = #1 (Thm.apply_attribute Calculation.symmetric @{thm assms} (Context.Proof \<^context>));
    val _ = CTest.check "C1 i1: symmetric turns a fact of myr"
      (Thm.prop_of th aconv \<^prop>\<open>myr b a\<close>);
  \<close>
  show ?thesis by (rule assms[symmetric])
qed

lemma c1_chain: assumes "myr a b" "myr b c" "myr c d" shows "myr a d"
proof -
  note assms(1) also note assms(2) also note assms(3)
  ML_val \<open>
    val _ = CTest.check "C1 i1: two steps of also give myr a c"
      (case @{thms calculation} of
        [th] => Thm.prop_of th aconv \<^prop>\<open>myr a c\<close>
      | _ => false);
  \<close>
  finally show ?thesis .
qed


section \<open>C18: the engine's lookups at C1\<close>

ML \<open>
val _ = CTest.check "C18 i1: the engine has a transitivity rule of myr"
  (case CTest.transitivity \<^context> \<^term>\<open>myr\<close> of
    SOME th => (CTest.out ("  transitivity of myr: " ^ CTest.shown \<^context> th); true)
  | NONE => false);
val _ = CTest.check "C18 i1: the engine has a symmetry rule of myr"
  (case CTest.symmetry \<^context> \<^term>\<open>myr\<close> of
    SOME th => (CTest.out ("  symmetry of myr: " ^ CTest.shown \<^context> th); true)
  | NONE => false);
\<close>


section \<open>C2: both relations are =\<close>

ML \<open>val trans_before_i2 = length (Calculation.get_trans_rules \<^context>)\<close>
ML \<open>val sym_before_i2 = length (Calculation.get_sym_rules \<^context>)\<close>

concept_instance i2: rel
  where carrier = "UNIV :: int set" (transparent)  r = "(=)" (transparent)  s = "(=)" (transparent)
  sorry

ML \<open>
val _ = CTest.check "C2 i2.r_trans: named, no trans rule" (CTest.undeclared \<^context> "trans" "i2.r_trans");
val _ = CTest.check "C2 i2.r_sym: named, no sym rule" (CTest.undeclared \<^context> "sym" "i2.r_sym");
val _ = CTest.check "C2 i2: the copies are held"
  (is_some (CTest.held_copy \<^context> "i2" "Pure.trans" "?x = ?y") andalso
    is_some (CTest.held_copy \<^context> "i2" "Pure.sym" "?x = ?y"));
val _ = CTest.check "C2 i2: Calculation got no rule"
  (length (Calculation.get_trans_rules \<^context>) = trans_before_i2 andalso
    length (Calculation.get_sym_rules \<^context>) = sym_before_i2);
\<close>

lemmas c2_symmetric = refl[of "0::int", symmetric]

ML \<open>
val _ = CTest.check "C2: symmetric on an equation of int gives a theorem"
  (Thm.prop_of @{thm c2_symmetric} aconv \<^prop>\<open>(0::int) = 0\<close>);
\<close>


section \<open>C3: the relation \<le> of int\<close>

concept_instance i3: rel
  where carrier = "UNIV :: int set" (transparent)  r = "(\<le>)" (transparent)  s = "(\<le>)" (transparent)
  sorry

ML \<open>
val _ = CTest.check "C3 i3.r_trans: named, no trans rule: order_trans covers it"
  (CTest.undeclared \<^context> "trans" "i3.r_trans");
val _ = CTest.check "C3 i3.r_sym: named, a sym rule: no rule covers it"
  (CTest.declared \<^context> "sym" "i3.r_sym");
\<close>


section \<open>C4: an instance under a condition, with relations of its own\<close>

concept_instance i4: rel
  where carrier = "{0::nat}" (transparent)  r = myr4 (transparent)  s = mys4 (transparent)
  if c4: "myc"
  sorry

ML \<open>
val _ = CTest.check "C4 i4.r_trans: under concept i4, a trans rule"
  (CTest.declared \<^context> "trans" "i4.r_trans" andalso
    String.isSubstring "concept i4" (CTest.shown \<^context> (the (CTest.named \<^context> "i4.r_trans"))));
val _ = CTest.check "C4 i4.r_sym: under concept i4, a sym rule"
  (CTest.declared \<^context> "sym" "i4.r_sym" andalso
    String.isSubstring "concept i4" (CTest.shown \<^context> (the (CTest.named \<^context> "i4.r_sym"))));
\<close>


section \<open>D4: also on the copy under the condition (CONCEPT_IMPORT_TRANS_SYM_PLAN.md, Part B)\<close>

lemma d4_chain: assumes "myr4 a b" "myr4 b c" "myr4 c d" and q: "concept i4" shows "myr4 a d"
proof -
  note assms(1) also note assms(2) also note assms(3)
  ML_val \<open>
    val _ = CTest.check "D4 i4: one step of also gives concept i4 ==> myr4 a c"
      (case @{thms calculation} of
        [th] => Thm.prop_of th aconv \<^prop>\<open>concept i4 \<Longrightarrow> myr4 a c\<close>
      | _ => false);
  \<close>
  finally show ?thesis using q .
qed


section \<open>C18: the engine's lookups at C4\<close>

ML \<open>
val _ = CTest.check "C18 i4: the transitivity rule of myr4 has the condition concept i4"
  (case CTest.transitivity \<^context> \<^term>\<open>myr4\<close> of
    SOME th =>
      (CTest.out ("  transitivity of myr4: " ^ CTest.shown \<^context> th);
       member (op aconv) (Thm.prems_of th) \<^prop>\<open>concept i4\<close>)
  | NONE => false);
val _ = CTest.check "C18 i4: the symmetry rule of myr4 has the condition concept i4"
  (case CTest.symmetry \<^context> \<^term>\<open>myr4\<close> of
    SOME th =>
      (CTest.out ("  symmetry of myr4: " ^ CTest.shown \<^context> th);
       member (op aconv) (Thm.prems_of th) \<^prop>\<open>concept i4\<close>)
  | NONE => false);
\<close>


section \<open>C5, C6: the same relation without a condition and under one, in both orders\<close>

concept_instance i5a: rel
  where carrier = "UNIV :: nat set" (transparent)  r = myr5 (transparent)  s = mys5 (transparent)
  sorry
concept_instance i5b: rel
  where carrier = "{1::nat}" (transparent)  r = myr5 (transparent)  s = mys5 (transparent)
  if c5: "myc"
  sorry

ML \<open>
val _ = CTest.check "C5 i5a.r_trans, i5a.r_sym: rules"
  (CTest.declared \<^context> "trans" "i5a.r_trans" andalso CTest.declared \<^context> "sym" "i5a.r_sym");
val _ = CTest.check "C5 i5b.r_trans, i5b.r_sym: named, no rules: those of i5a cover them"
  (CTest.undeclared \<^context> "trans" "i5b.r_trans" andalso
    CTest.undeclared \<^context> "sym" "i5b.r_sym");
val _ = CTest.check "C5 i5b: the copies are held all the same"
  (is_some (CTest.held_copy \<^context> "i5b" "Pure.trans" "myr5 ?x ?y") andalso
    is_some (CTest.held_copy \<^context> "i5b" "Pure.sym" "myr5 ?x ?y"));
\<close>

concept_instance i6a: rel
  where carrier = "{2::nat}" (transparent)  r = myr6 (transparent)  s = mys6 (transparent)
  if c6: "myc"
  sorry
concept_instance i6b: rel
  where carrier = "UNIV :: nat set" (transparent)  r = myr6 (transparent)  s = mys6 (transparent)
  sorry

ML \<open>
val _ = CTest.check "C6 i6a, i6b: both trans copies are rules, that of i6b the later"
  (CTest.declared \<^context> "trans" "i6a.r_trans" andalso
    CTest.declared \<^context> "trans" "i6b.r_trans" andalso
    CTest.position \<^context> "trans" (the (CTest.named \<^context> "i6b.r_trans")) <
      CTest.position \<^context> "trans" (the (CTest.named \<^context> "i6a.r_trans")));
val _ = CTest.check "C6 i6a, i6b: both sym copies are rules, that of i6b the later"
  (CTest.declared \<^context> "sym" "i6a.r_sym" andalso
    CTest.declared \<^context> "sym" "i6b.r_sym" andalso
    CTest.position \<^context> "sym" (the (CTest.named \<^context> "i6b.r_sym")) <
      CTest.position \<^context> "sym" (the (CTest.named \<^context> "i6a.r_sym")));
\<close>


section \<open>C7: a rule that comes later reaches every site in one call\<close>

lemma (in rel) s_trans [trans]: "s x y \<Longrightarrow> s y z \<Longrightarrow> s x z" sorry

ML \<open>
val _ = CTest.check "C7 i1, i4: the copies are rules"
  (CTest.declared \<^context> "trans" "i1.s_trans" andalso
    CTest.declared \<^context> "trans" "i4.s_trans");
val _ = CTest.check "C7 i2, i3: named, no rules"
  (CTest.undeclared \<^context> "trans" "i2.s_trans" andalso
    CTest.undeclared \<^context> "trans" "i3.s_trans");
val _ = CTest.check "C7 i5a: a rule; i5b: none, as in C5"
  (CTest.declared \<^context> "trans" "i5a.s_trans" andalso
    CTest.undeclared \<^context> "trans" "i5b.s_trans");
val _ = CTest.check "C7 i6b: a rule, in front of that of i6a where i6a has one"
  (CTest.declared \<^context> "trans" "i6b.s_trans" andalso
    (case CTest.rule_state \<^context> "trans" "i6a.s_trans" of
      SOME true =>
        CTest.position \<^context> "trans" (the (CTest.named \<^context> "i6b.s_trans")) <
          CTest.position \<^context> "trans" (the (CTest.named \<^context> "i6a.s_trans"))
    | SOME false => true
    | NONE => false));
\<close>

lemma c7_chain: assumes "mys5 a b" "mys5 b c" shows "mys5 a c"
proof -
  note assms(1) also note assms(2)
  finally show ?thesis .
qed


section \<open>C8: a view, and an instance of its concept\<close>

consts myq8 :: "nat \<Rightarrow> nat \<Rightarrow> bool"  myp8 :: "nat \<Rightarrow> nat \<Rightarrow> bool"

concept 'a rel8 = carrier :: "'a set" + q :: "'a \<Rightarrow> 'a \<Rightarrow> bool" + p :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + v: "'a rel" where carrier = carrier  r = q  s = p

concept_instance j8: rel8
  where carrier = "UNIV :: nat set" (transparent)  q = myq8 (transparent)  p = myp8 (transparent)
  sorry

ML \<open>
val _ = CTest.check "C8 rel8: the view makes notes of r_trans and r_sym"
  (not (null (CTest.notes \<^context> "rel8" "Pure.trans" "rel8.q ?\<S> ?x ?y; rel8.q ?\<S> ?y ?z")) andalso
    not (null (CTest.notes \<^context> "rel8" "Pure.sym" "rel8.q ?\<S> ?x ?y")));
val _ = CTest.check "C8 j8: the copies through the view are rules"
  (CTest.declared \<^context> "trans" "j8.v.r_trans" andalso
    CTest.declared \<^context> "sym" "j8.v.r_sym" andalso
    CTest.declared \<^context> "trans" "j8.v.s_trans");
\<close>


section \<open>C9: deletions\<close>

ML \<open>
fun c9_copies ctxt name =
  map (fn i => the (CTest.named ctxt (i ^ "." ^ name))) ["i1", "i4", "i5a", "i6a", "i6b", "j8.v"];
val c9_trans = c9_copies \<^context> "r_trans";
val c9_sym = c9_copies \<^context> "r_sym";
val c9_i5b = the (CTest.named \<^context> "i5b.r_trans");
fun c9_state ctxt =
  (CTest.out ("  trans copies of r_trans that are rules: " ^
     commas (map (CTest.shown ctxt) (filter (CTest.is_rule ctxt "trans") c9_trans)));
   (CTest.is_rule ctxt "trans" @{thm rel.r_trans},
    map (CTest.is_rule ctxt "trans") c9_trans));
val (general, copies) = c9_state \<^context>;
val _ = CTest.check "C9 before: the general form and the copies are rules"
  (general andalso forall I copies);
\<close>

declare (in rel) r_trans [trans del]

ML \<open>
val (general, copies) = c9_state \<^context>;
val _ = CTest.check "C9 trans del in the block: the general form and every copy are gone"
  (not general andalso forall not copies);
\<close>

declare (in rel) r_trans [trans]

ML \<open>
val (general, copies) = c9_state \<^context>;
val _ = CTest.check "C9 trans again: they are back" (general andalso forall I copies);
val _ = CTest.check "C9 trans again: i5b still adds nothing"
  (not (CTest.is_rule \<^context> "trans" c9_i5b));
\<close>

text \<open>in one call each site deletes and adds in turn: when i6a adds, i6b still has its copy,
  which covers that of i6a (cost A6)\<close>

declare (in rel) r_trans [trans del, trans]

ML \<open>
val (general, copies) = c9_state \<^context>;
val _ = CTest.check "C9 [trans del, trans]: they stay but that of i6a, which i6b covers"
  (general andalso copies = [true, true, true, false, true, true]);
val c9_elim_before =
  CTest.elim_rules \<^context> \<^prop>\<open>myr a b\<close> \<^prop>\<open>myr b a\<close>
  |> exists (fn th => Thm.eq_thm_prop (th, the (CTest.named \<^context> "i1.r_sym")));
val _ = CTest.check "C9 before sym del: the sym copy of i1 is an elim? rule of Pure" c9_elim_before;
val _ = CTest.check "C9 before sym del: the sym copies are rules"
  (forall (CTest.is_rule \<^context> "sym") c9_sym);
\<close>

declare rel.r_sym [sym del]

ML \<open>
val _ = CTest.check "C9 sym del in the theory: every sym copy is gone"
  (not (exists (CTest.is_rule \<^context> "sym") c9_sym) andalso
    not (CTest.is_rule \<^context> "sym" @{thm rel.r_sym}));
val _ = CTest.check "C9 sym del in the theory: the sym copy of i1 is no elim? rule"
  (not (exists (fn th => Thm.eq_thm_prop (th, the (CTest.named \<^context> "i1.r_sym")))
    (CTest.elim_rules \<^context> \<^prop>\<open>myr a b\<close> \<^prop>\<open>myr b a\<close>)));
val _ = CTest.check "C9: trans, order_trans and sym of HOL are rules still"
  (CTest.is_rule \<^context> "trans" @{thm trans} andalso
    CTest.is_rule \<^context> "trans" @{thm order_trans} andalso
    CTest.is_rule \<^context> "sym" @{thm sym});
\<close>

text \<open>a rule of the copy's own proposition does not cover it: declared again, the copy comes
  to the front again, as the attribute in stock does (Item_Net.update)\<close>

lemma c9_later [trans]: "myr x y \<Longrightarrow> myr y z \<Longrightarrow> myc \<Longrightarrow> myr x z" sorry

ML \<open>
fun c9_before ctxt th th' =
  let
    val i = CTest.position ctxt "trans" th;
    val j = CTest.position ctxt "trans" th';
    val _ = CTest.out ("  positions among the trans rules: " ^ CTest.shown ctxt th ^ " " ^
      string_of_int i ^ ", " ^ CTest.shown ctxt th' ^ " " ^ string_of_int j);
  in i >= 0 andalso j >= 0 andalso i < j end;
val _ = CTest.check "C9 a later rule of myr comes in front of i1.r_trans"
  (c9_before \<^context> @{thm c9_later} (the (CTest.named \<^context> "i1.r_trans")));
\<close>

declare (in rel) r_trans [trans]

ML \<open>
val _ = CTest.check "C9 trans again: i1.r_trans is in front of that rule again"
  (c9_before \<^context> (the (CTest.named \<^context> "i1.r_trans")) @{thm c9_later});
\<close>


section \<open>C10: rules written in the theory\<close>

consts myr10 :: "nat \<Rightarrow> nat \<Rightarrow> bool"

ML \<open>val rel_notes_before_c10 = CTest.note_count \<^context> "rel"\<close>

lemma c10 [trans]: "rel S \<Longrightarrow> rel.s S x y \<Longrightarrow> rel.r S y z \<Longrightarrow> rel.s S x z" sorry

ML \<open>
val _ = CTest.check "C10 one concept premise, the structure in the part: a note with copies"
  (CTest.note_count \<^context> "rel" = rel_notes_before_c10 + 1 andalso
    CTest.declared \<^context> "trans" "i1.c10");
\<close>

lemma c10b [trans]: "myr10 x y \<Longrightarrow> myr10 y z \<Longrightarrow> myr10 x z" sorry
lemma c10c [trans]: "rel S \<Longrightarrow> myr x y \<Longrightarrow> myr y z \<Longrightarrow> rel.r S x z" sorry

ML \<open>
val _ = CTest.check "C10 no concept premise; the structure outside the part: no note"
  (CTest.note_count \<^context> "rel" = rel_notes_before_c10 + 1);
\<close>


section \<open>C11: a marked symmetry rule\<close>

lemma (in rel) s_sym [concept_export, sym]: "s x y \<Longrightarrow> s y x" sorry

ML \<open>
val _ = CTest.check "C11 i1, i4, i5a: named and rules"
  (CTest.declared \<^context> "sym" "i1.s_sym" andalso CTest.declared \<^context> "sym" "i4.s_sym" andalso
    CTest.declared \<^context> "sym" "i5a.s_sym");
val _ = CTest.check "C11 i2: named, no rule: HOL's sym covers it"
  (CTest.undeclared \<^context> "sym" "i2.s_sym");
val _ = CTest.check "C11 i5b: named, no rule: that of i5a covers it"
  (CTest.undeclared \<^context> "sym" "i5b.s_sym");
\<close>

lemmas c11_symmetric = refl[of "0::int", symmetric]

ML \<open>
val _ = CTest.check "C11: symmetric on an equation of int gives a theorem still"
  (Thm.prop_of @{thm c11_symmetric} aconv \<^prop>\<open>(0::int) = 0\<close>);
\<close>


section \<open>C12: a rule of which a site rewrites only the second premise\<close>

consts myr12 :: "nat \<Rightarrow> nat \<Rightarrow> bool"  mys12 :: "nat \<Rightarrow> nat \<Rightarrow> bool"

concept_instance i12: rel
  where carrier = "UNIV :: nat set" (transparent)  r = myr12  s = mys12 (transparent)
  sorry

lemma (in rel) c12 [trans]: "r x y \<Longrightarrow> s y z \<Longrightarrow> r x z" sorry

ML \<open>
val _ = CTest.check "C12 i12: the copy keeps r and is a rule"
  (CTest.declared \<^context> "trans" "i12.c12" andalso
    String.isSubstring "rel.r i12" (CTest.shown \<^context> (the (CTest.named \<^context> "i12.c12"))));
\<close>


section \<open>C13: instances in the concept with a parameter\<close>

definition rel13 :: "'a rel \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  where "rel13 S N x y \<longleftrightarrow> rel.r S x y"

consts myr13 :: "'a \<Rightarrow> 'a \<Rightarrow> bool"  myr13g :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  mys13g :: "nat \<Rightarrow> nat \<Rightarrow> bool"

concept_instance (in rel) q13: rel
  where carrier = N (transparent)  r = "rel13 \<S> N" (transparent)  s = "rel.s \<S>" (transparent)
  for N :: "'a set"
  sorry

concept_instance (in rel) q13b: rel
  where carrier = N (transparent)  r = myr13 (transparent)  s = "rel.s \<S>" (transparent)
  for N :: "'a set"
  sorry

concept_instance g13: rel
  where carrier = "UNIV :: nat set" (transparent)  r = myr13g (transparent)  s = mys13g (transparent)
  sorry

ML \<open>
val _ = CTest.dump \<^context> "rel.q13";
val _ = CTest.dump \<^context> "rel.q13b";
val _ = CTest.dump \<^context> "g13";
val q13_copy = CTest.held_copy \<^context> "rel.q13" "Pure.trans" "rel13 ?S ?N ?x ?y; rel13 ?S ?N ?y ?z";
val _ = CTest.check "C13 rel.q13: the copy of r_trans, under concept (rel.q13 ?S ?N), a rule"
  (case q13_copy of
    SOME th =>
      CTest.is_rule \<^context> "trans" th andalso
        String.isSubstring "concept (rel.q13 ?S ?N)" (CTest.shown \<^context> th)
  | NONE => false);
val _ = CTest.check "C13 rel: a note of it through an instance in a concept"
  (exists (String.isSubstring "through an instance in a concept")
    (CTest.notes \<^context> "rel" "Pure.trans"
      "concept (rel.q13 ?S ?N); rel13 ?S ?N ?x ?y; rel13 ?S ?N ?y ?z"));
val _ = CTest.check "C13 rel.q13b: no copy of r_trans is held: unshown"
  (is_none (CTest.held_copy \<^context> "rel.q13b" "Pure.trans" "myr13 ?x ?y; myr13 ?y ?z") andalso
    not (exists (String.isSubstring "myr13 ?x ?y; myr13 ?y ?z")
      (map (CTest.shown \<^context>) (Calculation.get_trans_rules \<^context>))));
val _ = CTest.check "C13 rel: a note of q13b's copy through an instance in a concept"
  (exists (String.isSubstring "through an instance in a concept")
    (CTest.notes \<^context> "rel" "Pure.trans" "concept (rel.q13b ?S ?N); myr13 ?x ?y; myr13 ?y ?z"));
val _ = CTest.check "C13 g13: the note of c12 made at q13 reaches it, rewritten, a rule"
  (case CTest.held_copy \<^context> "g13" "Pure.trans" "concept (rel.q13 g13 ?N); rel13 g13 ?N ?x ?y" of
    SOME th => CTest.is_rule \<^context> "trans" th
  | NONE => false);
val _ = CTest.check "C13 g13: the note of r_trans made at q13 says there what it says: not held"
  (is_none (CTest.held_copy \<^context> "g13" "Pure.trans" "rel13 g13 ?N ?x ?y; rel13 g13 ?N ?y ?z"));
val _ = CTest.check "C13 g13: the note of r_trans made at q13b: unshown, not held"
  (is_none (CTest.held_copy \<^context> "g13" "Pure.trans" "myr13 ?x ?y; myr13 ?y ?z"));
\<close>


section \<open>C14: the concept's own structure variable, through a projection equation\<close>

concept 'a mon14 = carrier :: "'a set" + one :: 'a
concept 'a grp14 = "'a mon14" + inv :: "'a \<Rightarrow> 'a"
concept ('a, 'b) hom14 = MA: "'a mon14" + MB: "'b mon14" + f :: "'a \<Rightarrow> 'b"
concept ('a, 'b) ghom14 = "('a, 'b) hom14" + GA: "'a grp14" where mon14 = MA

consts rel14 :: "'a mon14 \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"

lemma (in ghom14) t14 [trans]:
  "rel14 (grp14.mon14 (ghom14.GA \<S>)) x y \<Longrightarrow> rel14 (grp14.mon14 (ghom14.GA \<S>)) y z \<Longrightarrow>
    rel14 (grp14.mon14 (ghom14.GA \<S>)) x z"
  sorry

ML \<open>
val c14_own =
  Concept_Import.copies_at_own \<^theory> (Sign.intern_type \<^theory> "ghom14")
  |> filter (fn {sources, ...} =>
      exists (fn src => #1 (Token.name_of_src src) = "Pure.trans") sources)
  |> map #copy;
val _ = CTest.out ("  at ghom14 itself with Pure.trans: " ^
  commas (map (CTest.shown \<^context>) c14_own));
val _ = CTest.check "C14 ghom14 itself: the copy in the lower form, a rule"
  (case c14_own of
    [th] =>
      String.isSubstring "hom14.MA" (CTest.shown \<^context> th) andalso
        CTest.is_rule \<^context> "trans" th
  | _ => false);
\<close>


section \<open>C15: use_concept on a term that an instance in the concept rewrites\<close>

consts f15 :: "nat \<Rightarrow> nat rel"  rel15 :: "'a rel \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"

concept_instance (in rel) q15: rel
  where carrier = "rel.carrier \<S>" (transparent)  r = "rel15 \<S>" (transparent)
    s = "rel.s \<S>" (transparent)
  sorry

ML \<open>
fun c15_rules ctxt =
  Calculation.get_trans_rules ctxt
  |> map (CTest.shown ctxt) |> filter (String.isSubstring "rel15 (f15 n) ?x ?y");
\<close>

lemma c15: assumes "rel (rel.q15 (f15 n))" shows True
proof -
  {
    use_concept "rel (rel.q15 (f15 n))" by (fact assms)
    ML_val \<open>
      val found = c15_rules \<^context>;
      val _ = CTest.out ("  trans rules of rel15 (f15 n) in the block: " ^ commas found);
      val _ = CTest.check "C15 in the block: the copy of r_trans is a rule"
        (exists (String.isSubstring "rel15 (f15 n) ?x ?y; rel15 (f15 n) ?y ?z") found);
    \<close>
  }
  ML_val \<open>
    val _ = CTest.check "C15 after the block: no copy is a rule" (null (c15_rules \<^context>));
  \<close>
  show ?thesis ..
qed


section \<open>C16: a rule whose matched premises are pruned at a site\<close>

lemma (in rel) c16 [trans]:
  "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> s x y \<Longrightarrow> s y z \<Longrightarrow> r x z"
  sorry
lemma (in rel) c16m [concept_export, trans]:
  "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> r x y \<Longrightarrow> s y z \<Longrightarrow> s x z"
  sorry

text \<open>a copy of trans or sym whose conditions in front are all pruned begins with the premises that
  also and symmetric fill: it is not on hold\<close>

ML \<open>
val _ = CTest.check "C16 i1: held, named and a rule"
  (CTest.declared \<^context> "trans" "i1.c16" andalso
    CTest.holds \<^context> "i1" (the (CTest.named \<^context> "i1.c16")));
val _ = CTest.check "C16 i1: marked, the same"
  (CTest.declared \<^context> "trans" "i1.c16m" andalso
    CTest.holds \<^context> "i1" (the (CTest.named \<^context> "i1.c16m")));
\<close>

lemma c16_also: assumes "myr a b" "mys b c" shows "mys a c"
proof -
  note assms(1) also note assms(2) also
  ML_val \<open>
    val _ = CTest.check "C16 i1: also gives mys a c by the copy of c16m"
      (case @{thms calculation} of
        [th] => Thm.prop_of th aconv \<^prop>\<open>mys a c\<close>
      | _ => false);
  \<close>
  show ?thesis by (fact calculation)
qed

text \<open>a relation whose rules are all written with a condition in front: at an instance where the
  conditions are True, also and symmetric work with the copies\<close>

concept 'a rel16 = carrier :: "'a set" + r16 :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

lemma (in rel16) t16 [trans]:
  "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> r16 x y \<Longrightarrow> r16 y z \<Longrightarrow> r16 x z"
  sorry
lemma (in rel16) s16 [sym]: "x \<in> carrier \<Longrightarrow> r16 x y \<Longrightarrow> r16 y x"
  sorry

consts myr16 :: "nat \<Rightarrow> nat \<Rightarrow> bool"

concept_instance i16: rel16
  where carrier = "UNIV :: nat set" (transparent)  r16 = myr16 (transparent)
  sorry

ML \<open>
val _ = CTest.check "C16 i16: both copies are rules"
  (CTest.declared \<^context> "trans" "i16.t16" andalso CTest.declared \<^context> "sym" "i16.s16");
\<close>

lemma c16_symmetric: assumes "myr16 a b" shows "myr16 b a"
proof -
  ML_val \<open>
    val th = #1 (Thm.apply_attribute Calculation.symmetric @{thm assms} (Context.Proof \<^context>));
    val _ = CTest.check "C16 i16: symmetric turns a fact of myr16"
      (Thm.prop_of th aconv \<^prop>\<open>myr16 b a\<close>);
  \<close>
  show ?thesis by (rule assms[symmetric])
qed

lemma c16_chain: assumes "myr16 a b" "myr16 b c" shows "myr16 a c"
proof -
  note assms(1) also note assms(2) also
  ML_val \<open>
    val _ = CTest.check "C16 i16: also gives myr16 a c"
      (case @{thms calculation} of
        [th] => Thm.prop_of th aconv \<^prop>\<open>myr16 a c\<close>
      | _ => false);
  \<close>
  show ?thesis by (fact calculation)
qed


section \<open>C17: a copy with a premise equal to its conclusion\<close>

consts myr17 :: "nat \<Rightarrow> nat \<Rightarrow> bool"

concept_instance i17: rel
  where carrier = "UNIV :: nat set" (transparent)  r = myr17 (transparent)  s = myr17 (transparent)
  sorry

lemma (in rel) c17 [trans]: "r x z \<Longrightarrow> s z x \<Longrightarrow> s x z" sorry

ML \<open>
val _ = CTest.check "C17 i17: named, no rule" (CTest.undeclared \<^context> "trans" "i17.c17");
val _ = CTest.check "C17 i1: a rule" (CTest.declared \<^context> "trans" "i1.c17");
\<close>


section \<open>C19: a rule and an instance from two theories, merged\<close>

consts myr19 :: "nat \<Rightarrow> nat \<Rightarrow> bool"  mys19 :: "nat \<Rightarrow> nat \<Rightarrow> bool"

ML \<open>
val c19_rule =
  CTest.theory_of_text "Calculation_Test_Rule" [\<^theory>]
    "lemma (in rel) c19 [trans]: \"r x y \<Longrightarrow> r y z \<Longrightarrow> s x z\" sorry";
val c19_instance =
  CTest.theory_of_text "Calculation_Test_Instance" [\<^theory>]
    ("concept_instance i19: rel where carrier = \"UNIV :: nat set\" (transparent)  " ^
     "r = myr19 (transparent)  s = mys19 (transparent) sorry");
val c19_merged =
  Theory.begin_theory ("Calculation_Test_Merged", Position.none) [c19_rule, c19_instance];
val c19_ctxt = Proof_Context.init_global c19_merged;
val _ = CTest.check "C19 merged: the copy at i19 is a rule"
  (CTest.declared c19_ctxt "trans" "i19.c19");
val _ = CTest.check "C19 the two sides: neither has the copy as a rule"
  (not (exists (fn th => CTest.is_rule (Proof_Context.init_global c19_rule) "trans" th)
     (the_list (CTest.named c19_ctxt "i19.c19"))) andalso
   not (exists (fn th => CTest.is_rule (Proof_Context.init_global c19_instance) "trans" th)
     (the_list (CTest.named c19_ctxt "i19.c19"))));
\<close>


section \<open>D11: a plain rule beside a later copy under the condition (Part B, cost B9)\<close>

text \<open>declared again, the copy at i4 comes in front of the plain rule, as the copy from the second
  parent does at a merge; also takes the plain rule all the same\<close>

lemma myr4_trans [trans]: "myr4 x y \<Longrightarrow> myr4 y z \<Longrightarrow> myr4 x z" sorry

declare i4.r_trans [trans]

ML \<open>
val _ = CTest.check "D11 i4: the copy is in front of myr4_trans"
  (c9_before \<^context> (the (CTest.named \<^context> "i4.r_trans")) @{thm myr4_trans});
\<close>

lemma d11_chain: assumes "myr4 a b" "myr4 b c" "myr4 c d" shows "myr4 a d"
proof -
  note assms(1) also note assms(2) also note assms(3)
  ML_val \<open>
    val _ = CTest.check "D11 i4: one step of also gives myr4 a c"
      (case @{thms calculation} of
        [th] => Thm.prop_of th aconv \<^prop>\<open>myr4 a c\<close>
      | _ => false);
  \<close>
  finally show ?thesis .
qed

ML \<open>CTest.finish ()\<close>

end
