(*the attributes of the assumptions of a header (concept A1, 2026-12-12): they are evaluated on
  the assumption as it is written, their arguments are read as the header is read, and a theorem
  reaches the theory together with the arguments of the attributes that are left on it.  The
  checks T1 to T17 of ai-artifacts/concept_A_header_attr_design_2026-12-12/design.md, section 6;
  T17 as ai-artifacts/CONCEPT_ATTRIBUTE_ARGS_EXPORT_PLAN.md, section 11, changes it; T18 and T19
  of ai-artifacts/concept_simplicity_audit_2026-12-22/registration_r1/decision_fable.md,
  section 4; T20 of ai-artifacts/concept_A_registration_2026-12-23/decision_fable_2.md, A 4.5*)
theory Header_Attribute_Test
  imports Command_Test
begin

text \<open>a relation of the theory in which no structure occurs, with its transitivity rule\<close>

definition hueq :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where "hueq x y \<longleftrightarrow> x = y"

lemma hueq_trans [trans]: "hueq x y \<Longrightarrow> hueq y z \<Longrightarrow> hueq x z"
  by (simp add: hueq_def)

text \<open>two more declarations that record their argument, beside recorded of Command_Test: a
  term read in pattern mode, where a schematic variable may be written (Args.term refuses one
  as unbound), and the proposition of a fact\<close>

attribute_setup recorded_pattern =
  \<open>Args.term_pattern >> (fn t => Thm.declaration_attribute (K (Recorded.map (cons t))))\<close>

attribute_setup recorded_fact =
  \<open>Attrib.thm >> (fn th =>
    Thm.declaration_attribute (K (Recorded.map (cons (Thm.prop_of th)))))\<close>


section \<open>The relation of a field, written in three ways\<close>

text \<open>the short name of the field; the structure written out; the structure as a schematic
  variable.  Each stands after the transitivity rule.  A name that the header does not know is
  refused (T1)\<close>

concept 'a ha_short = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes r_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z"
    and r_refl [cong "rx"]: "rx x x"

concept 'a ha_fixed = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes r_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z"
    and r_refl [cong "ha_fixed.rx \<S>"]: "rx x x"

concept 'a ha_schematic = carrier :: "'a set" + rx :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  + assumes r_trans [trans]: "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z"
    and r_refl [cong "ha_schematic.rx ?\<S>"]: "rx x x"


section \<open>What the checks share\<close>

ML \<open>
structure HA =
struct

(*the theory that every case starts from, so that no case sees another*)
val thy0 = \<^theory>;

fun header s =
  #1 (Scan.finite Token.stopper Concept_Package.header
    (filter Token.is_proper
      (Token.explode (Thy_Header.get_keywords thy0) Position.none s)));

(*the concept of a header as it is written: its name, and the theory that has it*)
fun declare_in thy s =
  let val ({name, ...}: Concept_Package.concept, thy') = Concept_Package.declare (header s) thy
  in (name, thy') end;
val declare = declare_in thy0;

(*as I.error_of and I.check of Instance_Test.thy*)
fun error_of s =
  (declare s; "no error") handle ERROR msg => Protocol_Message.clean_output msg;
fun check actual expected =
  if actual = expected then () else error ("Unexpected text:\n" ^ actual);

(*the fields of the cases; a header with these assumptions*)
val items =
  "'a hax = carrier :: \"'a set\" + rx :: \"'a \<Rightarrow> 'a \<Rightarrow> bool\"" ^
  " + ry :: \"'a \<Rightarrow> 'a \<Rightarrow> bool\" + f :: \"'a \<Rightarrow> 'a\" + e :: 'a";
fun assuming clauses = items ^ " + assumes " ^ space_implode " and " clauses;
fun clause a atts prop =
  a ^ (if atts = "" then "" else " [" ^ atts ^ "]") ^ ": \"" ^ prop ^ "\"";
val trans = clause "r_trans" "trans" "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z";
(*one assumption with these attributes; the reflexivity of rx with them, after its
  transitivity*)
fun one a atts prop = assuming [clause a atts prop];
fun refl atts = assuming [trans, clause "r_refl" atts "rx x x"];

(*a term, and the proposition of a theorem, in Isabelle's own printing, without the uncheck
  phases of packages, and whether all its variables, of terms and of types, have the index 0*)
fun show_term thy t =
  let val ctxt = Proof_Context.init_global thy in
    Protocol_Message.clean_output (Pretty.unformatted_string_of
      (Syntax.unparse_term ctxt (singleton (Proof_Context.standard_term_uncheck ctxt) t)))
  end;
fun show thy = show_term thy o Thm.prop_of;
fun from_zero th =
  forall (fn ((_, i), _) => i = 0) (Term.add_vars (Thm.prop_of th) []) andalso
  forall (fn ((_, i), _) => i = 0) (Term.add_tvars (Thm.prop_of th) []);

(*the fact of an assumption, and the rule of its component*)
fun fact thy name a = Global_Theory.get_thm thy (Long_Name.append name a);
fun rule thy name a =
  (case
    find_first
      (fn {name = SOME (b, _), ...}: Concept_Package.component => b = Long_Name.append name a
        | _ => false)
      (#components (Concept_Package.the_concept thy name))
   of
    SOME ({rule, ...}: Concept_Package.component) => rule
  | NONE => error ("No component " ^ quote a));

(*the terms and the facts that are arguments of the attributes on facts*)
fun argument_values (facts: Attrib.fact list) =
  facts |> maps (maps #2 o #2) |> maps Token.args_of_src |> map_filter Token.get_value;
fun argument_terms facts =
  map_filter (fn Token.Term t => SOME t | _ => NONE) (argument_values facts);

(*what header_assumes keeps: the terms and the facts that are arguments of the attributes
  left, and the theorems that carry the attribute of a name*)
fun kept_terms thy name = argument_terms (Concept_Package.header_assumes thy name);
fun kept_facts thy name =
  maps (fn Token.Fact (_, ths) => ths | _ => [])
    (argument_values (Concept_Package.header_assumes thy name));
fun declared_with thy name att =
  Concept_Package.header_assumes thy name |> maps #2 |> maps (fn (ths, srcs) =>
    if exists (fn src => Long_Name.base_name (#1 (Token.name_of_src src)) = att) srcs
    then ths else []);

(*the terms that the declaration of a case has recorded in its theory, the latest first*)
val earlier = length (Recorded.get (Context.Theory thy0));
fun recorded thy =
  let val now = Recorded.get (Context.Theory thy) in take (length now - earlier) now end;

(*a term without free variables, of terms and of types, in which the structure is a schematic
  variable*)
fun closed t = null (Term.add_frees t []) andalso null (Term.add_tfrees t []);
fun over_variable t = exists (fn ((x, _), _) => x = "\<S>") (Term.add_vars t []);

(*a constant applied to the structure as a schematic variable of index 0*)
fun at_variable c (Const (c', _) $ Var (("\<S>", 0), _)) = c' = c
  | at_variable _ _ = false;

(*the field rx of the concept c on the very variable of the theorem th: its index and type
  too*)
fun on_variable_of th c t =
  (case t of
    Const (c', _) $ Var v =>
      c' = Long_Name.append c "rx" andalso member (op =) (Term.add_vars (Thm.prop_of th) []) v
  | _ => false);

(*whether a statement is one of a registered relation, in a context and in a theory*)
fun registered_in ctxt s =
  is_some (Cong_Entailment.read_statement ctxt (Syntax.read_prop ctxt s));
val registered = registered_in o Proof_Context.init_global;

(*a statement of the relation rx of the concept c, by its name as written, on a structure
  variable*)
fun statement c = c ^ ".rx (S :: 'a " ^ c ^ ") (a :: 'a) b";
val rx_statement = statement "hax";

(*attributes as they are written, in brackets*)
fun attributes ctxt s =
  Scan.finite Token.stopper Parse.attribs
    (filter Token.is_proper
      (Token.explode (Thy_Header.get_keywords thy0) Position.none s))
  |> #1 |> map (Attrib.attribute_cmd ctxt);
fun apply s th ctxt = #2 (Thm.proof_attributes (attributes ctxt s) th ctxt);

(*the theory after the commands of a text*)
fun after thy text =
  fold Toplevel.command_exception
    (Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false}) Position.start text)
    (Toplevel.make_state (SOME (Context.Theory thy)))
  |> Toplevel.theory_of;

end
\<close>


section \<open>T1, T2: the three ways are accepted; the argument that is kept\<close>

ML \<open>
local

val thy = \<^theory>;
fun field c = Long_Name.append c "rx";

in

(*T1*)
val _ = \<^assert> (HA.registered thy (HA.statement "ha_short"));
(*T1: a name that the header does not know is refused as the attribute is read, as it is
  anywhere: the head of a relation is a constant or a fixed variable*)
val _ =
  HA.check (HA.error_of (HA.refl "cong \"zz\""))
    "Bad relation zz: its head must be a constant or fixed variable";
val _ = \<^assert> (HA.registered thy (HA.statement "ha_fixed"));
val _ = \<^assert> (HA.registered thy (HA.statement "ha_schematic"));

(*T2: an argument without a schematic variable of its own*)
val _ =
  \<^assert> (case HA.kept_terms thy \<^const_name>\<open>ha_short\<close> of
    [t] => HA.on_variable_of @{thm ha_short.r_refl} \<^const_name>\<open>ha_short\<close> t
  | _ => false);
val _ =
  \<^assert> (case HA.kept_terms thy \<^const_name>\<open>ha_fixed\<close> of
    [t] => HA.on_variable_of @{thm ha_fixed.r_refl} \<^const_name>\<open>ha_fixed\<close> t
  | _ => false);
(*T2: the structure written as a schematic variable is kept as it is written*)
val _ =
  \<^assert> (case HA.kept_terms thy \<^const_name>\<open>ha_schematic\<close> of
    [Const (c, _) $ Var (("\<S>", _), _)] => c = field \<^const_name>\<open>ha_schematic\<close>
  | _ => false);

end
\<close>


section \<open>T3, T4: another field is not the relation; the order of the assumptions\<close>

ML \<open>
local

val not_statement =
  "The conclusion is not a statement of the relation \"ry\<^bsub>\<S>\<^esub>\":\nrx\<^bsub>\<S>\<^esub> x x";
val schematic = "cong \"hax.rx ?\<S>\"";

in

(*T3: the short name of another field, and that field with the structure written out*)
val _ = HA.check (HA.error_of (HA.refl "cong \"ry\"")) not_statement;
val _ = HA.check (HA.error_of (HA.refl "cong \"hax.ry \<S>\"")) not_statement;

(*T4: the order of the assumptions does not matter: the reflexivity before the transitivity is
  accepted as after it, since the simplifier looks the transitivity up where it uses it*)
val _ =
  \<^assert> (HA.registered
    (#2 (HA.declare (HA.assuming [HA.clause "r_refl" schematic "rx x x", HA.trans])))
    HA.rx_statement);
val _ = \<^assert> (HA.registered (#2 (HA.declare (HA.refl schematic))) HA.rx_statement);

end
\<close>


section \<open>T5, T14: a declaration that records its term; no argument keeps a free variable\<close>

ML \<open>
local

(*the terms recorded and the terms kept: none has a free variable, each has the structure as
  a schematic variable*)
fun sound (name, thy) =
  \<^assert> (forall (fn t => HA.closed t andalso HA.over_variable t)
    (HA.recorded thy @ HA.kept_terms thy name));

(*T5: the short name of a field*)
val short as (hax, thy_short) = HA.declare (HA.one "r_refl" "recorded \"rx\"" "rx x x");
val _ =
  \<^assert> (case HA.recorded thy_short of
    [t] => HA.at_variable (Long_Name.append hax "rx") t
  | _ => false);

(*T5: the predicate of the concept itself, declared after the context of the header is made*)
val predicate as (_, thy_predicate) =
  HA.declare (HA.one "r_refl" "recorded \"hax \<S>\"" "rx x x");
val _ =
  \<^assert> (case HA.recorded thy_predicate of [t] => HA.at_variable hax t | _ => false);

(*T5: the short name of an inherited field is that field on the view of the structure*)
val (_, thy_parent) = HA.declare HA.items;
val inherited as (hay, thy_inherited) =
  HA.declare_in thy_parent
    ("'a hay = \"'a hax\" + extra :: 'a + assumes " ^
      HA.clause "i_refl" "recorded \"ry\"" "ry x x");
val _ =
  \<^assert> (case HA.recorded thy_inherited of
    [Const (c, _) $ (Const (view, _) $ Var (("\<S>", 0), _))] =>
      c = Long_Name.append hax "ry" andalso view = Long_Name.append hay "hax"
  | _ => false);

(*T14: an argument with a schematic variable of its own, read in pattern mode*)
val own_variable as (_, thy_own) =
  HA.declare (HA.one "r_refl" "recorded_pattern \"rx e ?y\"" "rx x x");
val _ = \<^assert> (length (HA.recorded thy_own) = 1);

in

(*T14*)
val _ = List.app sound [short, predicate, inherited, own_variable];
val _ = sound (HA.declare (HA.refl "cong \"rx\""));
val _ = sound (HA.declare (HA.refl "cong \"hax.rx \<S>\""));

end
\<close>


section \<open>T6, T7: of and where\<close>

ML \<open>
local

fun stored atts =
  let val (name, thy) = HA.declare (HA.one "r_refl" atts "rx x x")
  in HA.show thy (HA.fact thy name "r_refl") end;
val at_field =
  "hax ?\<S> \<Longrightarrow> hax.rx ?\<S> (hax.f ?\<S> (hax.e ?\<S>)) (hax.f ?\<S> (hax.e ?\<S>))";
fun refused atts = HA.error_of (HA.one "r_refl" atts "rx x x");
(*a fact of a theory may keep no free variable: the one that is named*)
fun free_variable x msg =
  String.isPrefix "Malformed global fact" msg andalso
  String.isSuffix ("Illegal fixed variable: " ^ quote x) msg;

in

(*T6: closed terms: a field by its short name, and with the structure written out*)
val _ = HA.check (stored "of e") "hax ?\<S> \<Longrightarrow> hax.rx ?\<S> (hax.e ?\<S>) (hax.e ?\<S>)";
val _ = HA.check (stored "where x = \"f e\"") at_field;
val _ = HA.check (stored "where x = \"hax.f \<S> (hax.e \<S>)\"") at_field;

(*T7: with a free variable a, it is a that is refused: neither the field nor the structure*)
val _ = \<^assert> (free_variable "a" (refused "where x = \"f a\""));
val _ = \<^assert> (free_variable "a" (refused "where x = \"hax.f \<S> a\""));
(*T7: the positions of "of" are those of the assumption as it is written, the structure is
  none of them*)
val _ = HA.check (refused "of _ e") "More instantiations than variables in theorem";
val _ = \<^assert> (String.isPrefix "Type unification failed" (refused "of \"\<S>\""));

end
\<close>


section \<open>T8, T9: attributes that change the theorem; the rule and the stored theorem\<close>

ML \<open>
local

val plain = "hax ?\<S> \<Longrightarrow> hax.rx ?\<S> ?x ?x";
fun stored a atts prop =
  let
    val (name, thy) = HA.declare (HA.one a atts prop);
    val th = HA.fact thy name a;
    val _ = \<^assert> (HA.from_zero th);
  in (HA.show thy th, th) end;
(*the first premise says that the concept holds of the structure*)
fun concept_first th =
  (case Thm.prems_of th of
    (\<^Const_>\<open>Trueprop for \<open>Const _ $ Var (("\<S>", 0), _)\<close>\<close>) :: _ => true
  | _ => false);

in

(*T8: OF fills the premise of the assumption; unfolded leaves the concept premise; rotated
  leaves it first*)
val _ = HA.check (#1 (stored "r_imp" "OF TrueI" "True \<Longrightarrow> rx x x")) plain;
val _ = HA.check (#1 (stored "r_refl" "unfolded hax_def" "rx x x")) plain;
val (rotated, rotated_thm) =
  stored "r_two" "rotated" "x \<in> carrier \<Longrightarrow> y \<in> carrier \<Longrightarrow> rx x y";
val _ =
  HA.check rotated
    ("\<lbrakk>hax ?\<S>; ?y \<in> hax.carrier ?\<S>; ?x \<in> hax.carrier ?\<S>\<rbrakk> \<Longrightarrow> " ^
      "hax.rx ?\<S> ?x ?y");
val _ = \<^assert> (concept_first rotated_thm);

(*T9: the rule of the component, literally; the stored theorem of an assumption without an
  attribute that changes it has the proposition of the rule, with a declaration and without*)
val _ =
  [HA.one "r_refl" "" "rx x x", HA.one "r_refl" "simp" "rx x x", HA.refl "cong \"rx\""]
  |> List.app (fn header =>
    let
      val (name, thy) = HA.declare header;
      val rule = HA.rule thy name "r_refl";
      val th = HA.fact thy name "r_refl";
    in
      HA.check (HA.show thy rule) plain;
      \<^assert> (HA.from_zero rule);
      \<^assert> (Thm.prop_of th aconv Thm.prop_of rule)
    end);
(*T9: after an attribute that changes the theorem, the variables have the index 0 too*)
val _ = HA.check (#1 (stored "r_conj" "THEN conjunct1" "rx x x \<and> ry x x")) plain;

end
\<close>


section \<open>T10: what only declares is declared on the stored theorem\<close>

ML \<open>
local

val idempotent = "f (f x) = f x";
(*the simplifier rewrites by the assumption, under the premise that the concept holds: the rule
  that the package adds of itself only proves the equation*)
fun rewrites thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val prop =
      Syntax.read_prop ctxt
        "hax (X :: 'a hax) \<Longrightarrow> P (hax.f X (hax.f X (a :: 'a))) \<Longrightarrow> P (hax.f X a)";
  in
    can (fn () =>
      Goal.prove ctxt [] [] prop (fn {context = c, ...} => HEADGOAL (asm_full_simp_tac c))) ()
  end;
val (name, thy_trans) = HA.declare (HA.refl "cong \"rx\"");

in

val _ = \<^assert> (rewrites (#2 (HA.declare (HA.one "sf" "simp" idempotent))));
val _ = \<^assert> (not (rewrites (#2 (HA.declare (HA.one "sf" "" idempotent)))));
(*the transitivity rule of the theory is the stored theorem, the concept its first premise*)
val _ =
  \<^assert> (exists (fn th => Thm.eq_thm_prop (th, HA.fact thy_trans name "r_trans"))
    (Calculation.get_trans_rules (Proof_Context.init_global thy_trans)));

end
\<close>


section \<open>T11: a declaration that the stored theorem alone draws a refusal of\<close>

text \<open>The structure does not occur in the relation: as the assumption is written, the
  reflexivity theorem has no condition; as it is stored, its condition is on the structure.
  The declaration of the concept is an error, not a concept without the relation.\<close>

ML \<open>
val _ =
  HA.check
    (HA.error_of
      "'a haq = carrier :: \"'a set\" + assumes g_refl [cong \"hueq\"]: \"hueq (x :: 'a) x\"")
    ("A condition of this rule mentions the variable \<S>, which does not occur in the " ^
      "relation hueq; for efficiency, the simplifier does not allow this:\n" ^
      "haq \<S> \<Longrightarrow> hueq x x");
\<close>


section \<open>T12: the name hints of the theorems that the theory does not name\<close>

ML \<open>
local

(*one proposition: the theorem as it is written has the index 0*)
val (name1, thy1) = HA.declare (HA.one "a" "simp, symmetric" "f (f x) = f x");
(*two propositions: the indexes 1 and 2; what symmetric makes of them has no hint*)
val (name2, thy2) =
  HA.declare
    (HA.assuming ["b [simp, symmetric, intro]: \"f (f x) = f x\" \"f (f (f y)) = f y\""]);

in

(*T12 (a)*)
val _ =
  \<^assert> (map Thm.get_name_hint (HA.declared_with thy1 name1 "simp") =
    [(Long_Name.append name1 "a", 0)]);
(*T12 (b)*)
val _ =
  \<^assert> (map Thm.get_name_hint (HA.declared_with thy2 name2 "simp") =
    [(Long_Name.append name2 "b", 1), (Long_Name.append name2 "b", 2)]);
(*T12 (c)*)
val _ =
  \<^assert> (case HA.declared_with thy2 name2 "intro" of
    [th1, th2] => not (Thm.has_name_hint th1) andalso not (Thm.has_name_hint th2)
  | _ => false);

end
\<close>


section \<open>T13: a declaration that refuses a theorem without a premise\<close>

text \<open>As the assumption is written it has no premise; as it is stored, the concept is one.\<close>

ML \<open>
val _ =
  HA.check (HA.error_of (HA.one "r_refl" "dest" "rx x x"))
    "Ill-formed destruction rule\nrx\<^bsub>\<S>\<^esub> ?x ?x";
val _ =
  \<^assert> (String.isSubstring "elimination rule with no premises"
    (HA.error_of (HA.one "r_refl" "sym" "rx x x")));
\<close>


section \<open>T15, T16: the rules of a relation that the same header registers\<close>

text \<open>What the session TAT writes on a congruence axiom and on an entailment between two
  relations; and its own way accepts the same: on the concept declared without the attributes,
  in a context of that theory, each attribute applied to the rule of its component in the order
  of the header.\<close>

ML \<open>
local

val rx = "cong \"hax.rx ?\<S>\"" and ry = "cong \"hax.ry ?\<S>\"";
val r_refl = ("r_refl", rx, "rx x x");
val s_trans = ("s_trans", "trans", "ry x y \<Longrightarrow> ry y z \<Longrightarrow> ry x z");
val s_refl = ("s_refl", ry, "ry x x");
val r_trans = ("r_trans", "trans", "rx x y \<Longrightarrow> rx y z \<Longrightarrow> rx x z");

fun with_attributes clauses =
  HA.assuming (map (fn (a, atts, prop) => HA.clause a atts prop) clauses);
fun without_attributes clauses =
  HA.assuming (map (fn (a, _, prop) => HA.clause a "" prop) clauses);

(*the context that the attributes of the clauses before the last leave, applied to the rules
  of the concept declared without attributes; the rule of the last clause; its attribute*)
fun before_last clauses =
  let
    val (name, thy) = HA.declare (without_attributes clauses);
    val (earlier, (a, atts, _)) = split_last clauses;
    val ctxt =
      fold (fn (a', atts', _) => HA.apply ("[" ^ atts' ^ "]") (HA.rule thy name a')) earlier
        (Proof_Context.init_global thy);
  in (ctxt, HA.rule thy name a, "[" ^ atts ^ "]") end;

val congruence =
  [r_trans, r_refl, ("f_cong", rx, "rx x y \<Longrightarrow> rx (f x) (f y)")];
val entailment =
  [r_trans, r_refl, s_trans, s_refl, ("en", "cong entailment", "rx x y \<Longrightarrow> ry x y")];

fun extended (Simplifier.Extended_Rule _) = true
  | extended _ = false;
fun entails (Simplifier.Entailment_Rule _) = true
  | entails _ = false;

in

(*T15: a congruence axiom of a relation registered before it*)
val _ = HA.declare (with_attributes congruence);
val _ =
  let val (ctxt, rule, atts) = before_last congruence in
    \<^assert> (extended (Simplifier.rule_kind ctxt rule));
    ignore (HA.apply atts rule ctxt)
  end;

(*T16: an entailment between two relations registered before it*)
val _ = HA.declare (with_attributes entailment);
val _ =
  let val (ctxt, rule, atts) = before_last entailment in
    \<^assert> (entails (Simplifier.rule_kind ctxt rule));
    ignore (HA.apply atts rule ctxt)
  end;

end
\<close>


section \<open>T17: a fact that is an argument leaves the header as a fact that exists already\<close>

text \<open>Each fact here has no hyps: it leaves as it is, its fixed variables made schematic.  A
  fact whose only hyp is the assumption leaves with it made a premise once (Block_Attribute_Test,
  BA7), the proposition the stock export gives too; what the rule adds, the case names kept and
  the consumes shifted by one, is checked on a fact declared again in a block (Command_Test,
  noted_tagged).\<close>

ML \<open>
local

val (name, thy) = HA.declare (HA.one "r_refl" "recorded_fact TrueI" "rx x x");
val (name_refl, thy_refl) = HA.declare (HA.one "r_refl" "recorded_fact refl" "rx x x");

in

val _ =
  \<^assert> (case HA.recorded thy of [prop] => prop aconv \<^prop>\<open>True\<close> | _ => false);
val _ =
  \<^assert> (case HA.kept_facts thy name of
    [th] => Thm.prop_of th aconv \<^prop>\<open>True\<close>
  | _ => false);
(*refl itself: no premise, its variables from the index 0*)
val _ =
  \<^assert> (case HA.kept_facts thy_refl name_refl of
    [th] => Thm.eq_thm_prop (th, @{thm refl})
  | _ => false);

end
\<close>


section \<open>T18, T19: dest, elim, sym, consumes, cases and induct on an assumption\<close>

text \<open>The predicate is in Pure's table before the attributes of the header run: Pure computes
  from the rule of such an assumption what it computes from the same rule as a lemma of the
  block (T18).  The proofs that use the rule go through, and fail once it is deleted (T19).\<close>

ML \<open>
local

val clauses =
  [("d", "dest", "rx x y \<Longrightarrow> rx y x"),
   ("el", "elim", "rx x y \<Longrightarrow> (ry y x \<Longrightarrow> Q) \<Longrightarrow> Q"),
   ("s", "sym", "ry x y \<Longrightarrow> ry y x"),
   ("c", "consumes 1, case_names eq, cases pred", "rx x y \<Longrightarrow> (x = y \<Longrightarrow> Q) \<Longrightarrow> Q"),
   ("ind", "induct pred", "rx x y \<Longrightarrow> (\<And>a. Q a a) \<Longrightarrow> Q x y"),
   ("ct", "cases type", "(\<And>a. y = f a \<Longrightarrow> Q) \<Longrightarrow> Q")];
val (name, thy) =
  HA.declare (HA.assuming (map (fn (a, atts, prop) => HA.clause a atts prop) clauses));

(*the header without the attributes, the assumption a named ax_a; the lemma a of the block with
  them*)
val thy_block =
  let
    val (_, thy') =
      HA.declare (HA.assuming (map (fn (a, _, prop) => HA.clause ("ax_" ^ a) "" prop) clauses));
    fun lemma (a, atts, prop) =
      "lemma " ^ HA.clause a atts prop ^ " by (rule ax_" ^ a ^ "[OF hax_axiom])";
  in HA.after thy' (cat_lines (["context hax begin"] @ map lemma clauses @ ["end"])) end;

(*what Pure keeps of the assumptions, each theorem with its consumes: their facts; Classical's
  rules; the rules of Pure that a fact of ry selects; the cases and induct rules that a fact of rx
  selects; the cases rules of the type of its elements*)
fun kept thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val facts = map (fn (a, _, _) => HA.fact thy name a) clauses;
    val rx = Syntax.read_prop ctxt HA.rx_statement;
    val ry = Thm.assume (Thm.cterm_of ctxt (Syntax.read_prop ctxt "hax.ry (S :: 'a hax) a b"));
    val of_hax = Term.exists_Const (fn (c, _) => String.isPrefix name c) o Thm.prop_of;
  in
    (facts @
      map (#plain o #info o #2) (Classical.dest_decls ctxt (member Thm.eq_thm_prop facts o #1)) @
      filter of_hax (flat (Context_Rules.find_rules ctxt false [ry] \<^prop>\<open>False\<close>)) @
      Induct.find_casesP ctxt rx @ Induct.find_inductP ctxt rx @
      Induct.find_casesT ctxt \<^typ>\<open>'a\<close>)
    |> map (fn th => HA.show thy th ^ ", consumes " ^ string_of_int (Rule_Cases.get_consumes th))
  end;

(*proofs by the rules of the header, each with the declaration that deletes its rule*)
val uses =
  [("lemma (in hax) \"rx a b \<Longrightarrow> rx b a\" by blast", "hax.d [rule del]"),
   ("lemma assumes K: \"hax K\" and r: \"hax.rx K a b\" shows \"a = b\"\n" ^
      "  using K r by cases", "hax.c [cases del]"),
   ("lemma assumes K: \"hax K\" and r: \"hax.ry K a b\" shows \"hax.ry K b a\"\n" ^
      "  using r by rule (rule K)", "hax.s [rule del]")];
(*the case of the rule, by its name*)
val named_case =
  "lemma assumes K: \"hax K\" and r: \"hax.rx K a b\" shows \"a = b\"\n" ^
  "  using K r\nproof (cases rule: hax.c)\n  case eq\n  then show ?thesis .\nqed";

in

(*T18*)
val _ = HA.check (cat_lines (kept thy)) (cat_lines (kept thy_block));
(*T19: each proof goes through, and fails once the rule that it uses is deleted*)
val _ =
  uses |> List.app (fn (proof, deletion) =>
    (HA.check (run_in thy proof) "no error";
     \<^assert> (String.isPrefix "Failed to" (run_in thy ("declare " ^ deletion ^ "\n" ^ proof)))));
val _ = HA.check (run_in thy named_case) "no error";

end
\<close>


section \<open>T20: concept_intro and concept_extraction on an assumption\<close>

text \<open>They take the first premise of the rule of an assumption, C ?S, for a concept premise:
  what the reasoner makes of the rule, and the warnings, are those of the same declaration
  written after the concept.  A parent edge under a condition is an introduction rule about an
  arbitrary structure.\<close>

ML \<open>
local

val (_, thy_hax) = HA.declare HA.items;
val (_, thy_hc) = HA.declare_in thy_hax "'a hc = \"'a hax\" + assumes ne: \"carrier \<noteq> {}\"";
fun header atts =
  "'a hb = \"'a hax\" + assumes " ^ HA.clause "cm" atts "e \<in> carrier \<Longrightarrow> hc \<S>";

(*what the reasoner has beyond thy_hc once f has run: the rows of the intro table, the
  introduction rules about an arbitrary structure and the forward-use rules; and the warnings of
  f*)
fun registered f =
  let
    val (thy, warnings) = Thread_Messages.warnings f;
    fun arbitrary thy =
      map (Concept_Reasoner.rule_prop o #rule)
        (Concept_Reasoner.arbitrary_structure_rules (Proof_Context.init_global thy));
    fun beyond (label, props) =
      map (fn t => label ^ HA.show_term thy t) (subtract (op aconv) (props thy_hc) (props thy));
  in
    maps beyond
      [("row: ", Concept_Reasoner.theory_propositions), ("arbitrary: ", arbitrary),
       ("forward-use: ", Concept_Reasoner.forward_use_rules)] @ warnings
  end;

in

val _ =
  ["concept_intro", "concept_extraction"] |> List.app (fn att =>
    let
      val in_header = registered (fn () => #2 (HA.declare_in thy_hc (header att)));
      val after =
        registered (fn () =>
          HA.after (#2 (HA.declare_in thy_hc (header ""))) ("declare hb.cm [" ^ att ^ "]"));
    in
      HA.check (cat_lines in_header) (cat_lines after);
      \<^assert> (exists (String.isPrefix "arbitrary: ") in_header)
    end);

end
\<close>

end
