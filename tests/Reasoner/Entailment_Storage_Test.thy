(*The entailments that the user registers, as the search reads them (30 of
  CONCEPT_DESIGN_B_REASONING.md; concept_B2_entailment_storage_2026-12-14/ruling.md): the closure
  in Concept_Package's data, entailment_in_search across a registered entailment and a
  definitional segment, by_steps on a registered step, a cycle, a refinement declared after the
  registration, refuse_fill across a registered entailment, the merge, and the deletion.  The
  entailments are registered directly by Concept_Package.register_entailment, without the
  attributes (those are in Entailment_Registration_Test).  Each check is an assertion; what is
  checked goes to entailment_storage_test.out next to this theory*)
theory Entailment_Storage_Test
  imports Concept.Concept
begin

concept 'a monoid = carrier :: "'a set" + one :: 'a
concept 'a domain = "'a monoid" + assumes nontrivial: "carrier \<noteq> {}"
concept 'a fin_domain = "'a domain" + assumes fin: "finite carrier"
concept 'a division = "'a monoid" + assumes one_in: "one \<in> carrier"
concept 'a field = "'a division" + assumes field_nontrivial: "carrier \<noteq> {}"
concept 'a cyc = "'a monoid" + assumes cyc_one: "one \<in> carrier"
concept 'a cmon = "'a monoid" + assumes cmon_fin: "finite carrier"

axiomatization pq :: "'a monoid \<Rightarrow> bool"
  where fd: "fin_domain S \<Longrightarrow> field S"
    and fc: "field S \<Longrightarrow> cyc S"
    and cc: "cyc S \<Longrightarrow> cmon S"
    and mc: "cmon S \<Longrightarrow> cyc S"
    and pf: "field S \<Longrightarrow> pq S"
    and pd: "division S \<Longrightarrow> pq S"
    and pc: "cyc S \<Longrightarrow> pq S"

ML \<open>
structure ES =
struct

structure P = Concept_Package;

val out =
  Path.append (Resources.master_directory \<^theory>) (Path.basic "entailment_storage_test.out");
val _ = File.write out "";
fun note s = File.append out (s ^ "\n");
fun check name b = (note ((if b then "PASS " else "FAIL ") ^ name); \<^assert> b);

(*the theory before any entailment is registered, and its theorems: those that a later ML block
  names belong to a later theory, which no child of this one has*)
val base = \<^theory>;
fun thm name = Global_Theory.get_thm base name;

val domain = \<^const_name>\<open>domain\<close>;
val fin_domain = \<^const_name>\<open>fin_domain\<close>;
val division = \<^const_name>\<open>division\<close>;
val field = \<^const_name>\<open>field\<close>;
val cyc = \<^const_name>\<open>cyc\<close>;
val cmon = \<^const_name>\<open>cmon\<close>;

fun register th = P.register_entailment (Concept_Reasoner.rule_prop th) th;
fun delete th = P.delete_entailment (Concept_Reasoner.rule_prop th);

(*a theory with parents, made here and ended*)
fun child name parents f =
  Theory.end_theory (f (Theory.begin_theory (name, Position.none) parents));

(*the concepts of the premise and the conclusion of a theorem C ?S ==> D ?S, one structure
  variable in both*)
fun shape thy th =
  (case (Thm.prems_of th, P.dest_fact thy (Thm.concl_of th)) of
    ([prem], SOME (D, _, s)) =>
      (case P.dest_fact thy prem of
        SOME (C, _, s') => if is_Var s andalso s aconv s' then SOME (C, D) else NONE
      | NONE => NONE)
  | _ => NONE);

(*what entailment_in_search gives from C to D: the distance, and the shape of the theorem*)
fun search thy C D =
  P.entailment_in_search thy C D
  |> Option.map (fn {distance, entailment} => (distance, shape thy (Lazy.force entailment)));

(*whether entailment_in_search and rows_in_search read the definitions alone, as entailment and
  ancestor_names, for every concept of the theory below the base*)
fun as_today thy =
  let
    val concepts = [domain, fin_domain, division, field, cyc, cmon];
    val all =
      Concept_Type.base_name thy ::
        distinct (op =) (concepts @ maps (P.ancestor_names thy) concepts);
  in
    concepts |> forall (fn C =>
      P.rows_in_search thy C = P.ancestor_names thy C andalso
      all |> forall (fn D =>
        (case (P.entailment_in_search thy C D, P.entailment thy C D) of
          (NONE, NONE) => true
        | (SOME {distance, entailment}, SOME {distance = d, entailment = th}) =>
            distance = d andalso Thm.eq_thm_prop (Lazy.force entailment, th)
        | _ => false)))
  end;

(*the structure s and a fact C s, as an assumption without premises*)
val s = \<^term>\<open>s :: 'a monoid\<close>;
fun fact ctxt C = Thm.assume (Thm.cterm_of ctxt (HOLogic.mk_Trueprop (P.holds C s)));

(*whether refuse_fill lets the fact fill premise 1 of the rule*)
fun not_refused ctxt rule fact =
  (P.refuse_fill ctxt {first = false} Position.none 1 rule fact; true)
  handle ERROR msg => (note ("  refused: " ^ Protocol_Message.clean_output msg); false);

(*a context of thy with R fixed and the facts in hand, as the assumptions of a statement put
  them*)
fun handed thy facts =
  let
    val ctxt0 = Proof_Context.init_global thy;
    val T = Syntax.read_typ ctxt0 "'a monoid";
    val ctxt = #2 (Proof_Context.add_fixes [(Binding.name "R", SOME T, NoSyn)] ctxt0);
    val (ths, ctxt') =
      fold_map (fn prop => fn c =>
        let val ([th], c') = Assumption.add_assumes [Thm.cterm_of c (Syntax.read_prop c prop)] c
        in (th, c') end) facts ctxt;
  in Concept_Reasoner.extract_concepts ths ctxt' end;

(*whether the method concept_fact proves the goal, leaving nothing*)
fun proves ctxt goal =
  (case
    Seq.pull (Concept_Fact.concept_fact_tac
      {instantiate = true, conditions = true, max_distance = NONE, warn_goal_limit = false} ctxt 1
      (Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt goal))))
   of
    SOME (st, _) => Thm.nprems_of st = 0
  | NONE => false);

end
\<close>


section \<open>No entailment registered: the search reads the definitions\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val _ = ES.check "entailment_in_search and rows_in_search are those of the definitions"
    (ES.as_today thy);
  val _ = ES.check "refuse_fill refuses fin_domain s for field ?S"
    (not (ES.not_refused ctxt @{thm pf} (ES.fact ctxt ES.fin_domain)));
  val _ = ES.check "concept_fact does not prove field R from fin_domain R"
    (not (ES.proves (ES.handed thy ["fin_domain R"]) "field R"));
\<close>


section \<open>Merges: the closure is made again from both lists\<close>

ML \<open>
  val ta = ES.child "Entailment_Storage_A" [ES.base] (ES.register (ES.thm "fd"));
  val tb = ES.child "Entailment_Storage_B" [ES.base] (ES.register (ES.thm "fc"));
  val t0 = ES.child "Entailment_Storage_0" [ES.base] I;
  val expected = SOME (2, SOME (ES.fin_domain, ES.cyc));
  val _ = ES.check "fd and fc from two parents: fin_domain to cyc, 2"
    (ES.search (ES.child "Entailment_Storage_AB" [ta, tb] I) ES.fin_domain ES.cyc = expected);
  val _ = ES.check "the other order of the parents: the same"
    (ES.search (ES.child "Entailment_Storage_BA" [tb, ta] I) ES.fin_domain ES.cyc = expected);
  val _ = ES.check "a parent without entailments: the closure of the other"
    (ES.search (ES.child "Entailment_Storage_A0" [t0, ta] I) ES.fin_domain ES.field =
      SOME (1, SOME (ES.fin_domain, ES.field)));
  (*a parent that still has fd and is no ancestor of the one that deleted it: a merge with an
    ancestor is the descendant itself*)
  val td = ES.child "Entailment_Storage_D" [ta] (ES.delete (ES.thm "fd"));
  val ta2 = ES.child "Entailment_Storage_A2" [ES.base] (ES.register (ES.thm "fd"));
  val _ = ES.check "fd deleted in a parent: back with a parent that has it"
    (ES.search (ES.child "Entailment_Storage_DA" [td, ta2] I) ES.fin_domain ES.field =
      SOME (1, SOME (ES.fin_domain, ES.field)));
  val _ = ES.check "fd deleted in a parent: not with a parent that does not have it"
    (is_none (ES.search (ES.child "Entailment_Storage_DB" [td, tb] I) ES.fin_domain ES.field));
\<close>


section \<open>A registered entailment and a definitional segment\<close>

setup \<open>ES.register @{thm fd}\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val _ = ES.check "fin_domain to field: 1, by fd"
    (ES.search thy ES.fin_domain ES.field = SOME (1, SOME (ES.fin_domain, ES.field)));
  val _ = ES.check "fin_domain to division: 2, by fd and the definition of field"
    (ES.search thy ES.fin_domain ES.division = SOME (2, SOME (ES.fin_domain, ES.division)));
  val _ = ES.check "fin_domain to domain: the definition, 1"
    (ES.search thy ES.fin_domain ES.domain = SOME (1, SOME (ES.fin_domain, ES.domain)));
  val _ = ES.check "field to fin_domain: none"
    (is_none (ES.search thy ES.field ES.fin_domain));
  val rows = Concept_Package.rows_in_search thy ES.fin_domain;
  val _ = ES.check "rows_in_search of fin_domain: field and division, not fin_domain"
    (member (op =) rows ES.field andalso member (op =) rows ES.division andalso
      not (member (op =) rows ES.fin_domain));
  val fact = ES.fact ctxt ES.fin_domain;
  val _ = ES.check "by_steps on the registered step: field s"
    (Thm.concl_of (Concept_Package.by_steps thy [(ES.fin_domain, ES.field, [])] fact) aconv
      HOLogic.mk_Trueprop (Concept_Package.holds ES.field ES.s));
  val given = Concept_Package.given_in_search thy (ES.fin_domain, ES.s) ES.s;
  val _ = ES.check "given_in_search of fin_domain s: field and division"
    (member (op =) given ES.field andalso member (op =) given ES.division);
  val _ = ES.check "fill_concept_premise fills division ?S with fin_domain s: pq s"
    (case Concept_Package.fill_concept_premise ctxt 1 @{thm pd} fact of
      SOME th => Thm.concl_of th aconv \<^prop>\<open>pq (s :: 'a monoid)\<close>
    | NONE => false);
  val _ = ES.check "refuse_fill lets fin_domain s fill field ?S and division ?S"
    (ES.not_refused ctxt @{thm pf} fact andalso ES.not_refused ctxt @{thm pd} fact);
  val _ = ES.check "concept_fact proves field R and division R from fin_domain R"
    (ES.proves (ES.handed thy ["fin_domain R"]) "field R" andalso
      ES.proves (ES.handed thy ["fin_domain R"]) "division R");
\<close>


section \<open>A refinement of the source declared after the registration\<close>

concept 'a sfin = "'a fin_domain" + assumes sfin_one: "one \<in> carrier"

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val sfin = \<^const_name>\<open>sfin\<close>;
  val _ = ES.check "sfin to field: 2, the definition to fin_domain and fd"
    (ES.search thy sfin ES.field = SOME (2, SOME (sfin, ES.field)));
  val _ = ES.check "sfin to division: 3"
    (ES.search thy sfin ES.division = SOME (3, SOME (sfin, ES.division)));
  val _ = ES.check "rows_in_search of sfin: field"
    (member (op =) (Concept_Package.rows_in_search thy sfin) ES.field);
  val _ = ES.check "by_steps from sfin s to field s"
    (Thm.concl_of (Concept_Package.by_steps thy [(sfin, ES.field, [])] (ES.fact ctxt sfin)) aconv
      HOLogic.mk_Trueprop (Concept_Package.holds ES.field ES.s));
\<close>


section \<open>A cycle of two registered entailments\<close>

setup \<open>ES.register @{thm cc} #> ES.register @{thm mc}\<close>

ML \<open>
  val thy = \<^theory>;
  val ctxt = \<^context>;
  val _ = ES.check "cyc to cmon and cmon to cyc: 1 each"
    (ES.search thy ES.cyc ES.cmon = SOME (1, SOME (ES.cyc, ES.cmon)) andalso
      ES.search thy ES.cmon ES.cyc = SOME (1, SOME (ES.cmon, ES.cyc)));
  val _ = ES.check "no entailment from cyc to cyc, and cyc not in its rows"
    (is_none (ES.search thy ES.cyc ES.cyc) andalso
      not (member (op =) (Concept_Package.rows_in_search thy ES.cyc) ES.cyc));
  val _ = ES.check "refuse_fill lets cmon s fill cyc ?S"
    (ES.not_refused ctxt @{thm pc} (ES.fact ctxt ES.cmon));
  val _ = ES.check "refuse_fill across the cycle ends: cyc s does not fill field ?S"
    (not (ES.not_refused ctxt @{thm pf} (ES.fact ctxt ES.cyc)));
\<close>


section \<open>Deletion\<close>

setup \<open>ES.delete @{thm fd}\<close>

ML \<open>
  val thy = \<^theory>;
  val sfin = \<^const_name>\<open>sfin\<close>;
  val _ = ES.check "fd deleted: fin_domain and sfin to field, none"
    (is_none (ES.search thy ES.fin_domain ES.field) andalso
      is_none (ES.search thy sfin ES.field));
  val _ = ES.check "fd deleted: the rows of fin_domain are its ancestors"
    (Concept_Package.rows_in_search thy ES.fin_domain =
      Concept_Package.ancestor_names thy ES.fin_domain);
  val _ = ES.check "the cycle stays"
    (ES.search thy ES.cyc ES.cmon = SOME (1, SOME (ES.cyc, ES.cmon)));
\<close>

end
