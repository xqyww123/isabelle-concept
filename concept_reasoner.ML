(*  Title:      concept_reasoner.ML

The intro table of concept_fact: its entries and their keys, the form of a concept fact, the
rules that apply to a goal, and the derivations that the search gives; beside its contextual
part, the concept facts of a context, from which a goal is instantiated, and the sources of what
the context was given, by which a deletion on a level of a block takes back what the rule put
there.  What fills the table
belongs here too: the attribute concept_intro with strengthening; the declaration of
extraction rules by the attribute concept_extraction, and of those that the package reads off
the definitions of predicates; assumption destruction with activation,
for facts with and without premises; the activation list of a concept at its declaration; what
a declaration in a theory stores, for a rule, an instance and an import, and the completion of
what is stored, at the equations of declarations, for the rules that act forwards and for those
added to the selector Simpset; the lookup table of the facts of a context, by which conditions
are closed; extract_concepts, which takes given facts into both tables, as a function and as an
attribute (on a theorem of a theory the attribute fills the intro table of the theory alone),
and the function on the facts that a context indexes, which takes them where the option
auto_concept_extraction is on, called by the template rules package; the rules by which a
concept fact fits the trigger premises of its template rules, kept in a cache; the handler of
simp for the premises that the simplifier assumes; and what the check of the rules that cover a
lemma (concept_fact.ML) asks of the table.
*)

(*** The intro table ***)

(*The entries of one key of the intro table, each by its proposition, with the index within the
  key: the entries grouped by the structure term of their conclusion, and Pure's Net of those
  structure terms.  A group has its entries in the order of the key, put in order at the first
  read after a change of the group.  Every change of the entries keeps the index exact*)
signature CONCEPT_KEY_ENTRIES =
sig
  type 'a T
  (*no entries; the order of the key: ord, ties by the propositions*)
  val init: ('a * 'a -> order) -> 'a T
  val table: 'a T -> 'a Termtab.table
  val update: term * 'a -> 'a T -> 'a T
  val map_entry: term -> ('a -> 'a) (*exception Termtab.SAME*) -> 'a T -> 'a T
  val delete_safe: term -> 'a T -> 'a T
  val join: (term -> 'a * 'a -> 'a) (*exception Termtab.SAME*) -> 'a T * 'a T -> 'a T
  (*the entries whose propositions select accepts: every one whose structure term matches t, the
    variables of t fixed, and perhaps others (the net does not look at types, into abstractions
    or at repeated variables): for readers that match each so.  The table itself where that is
    all of it*)
  val candidates: (term -> bool) -> term -> 'a T -> 'a Termtab.table
  (*the same for a query q whose variables stand for any term: every entry whose structure term
    may unify with q, and perhaps others*)
  val candidates_unifying: (term -> bool) -> term -> 'a T -> 'a Termtab.table
  (*the entries in the order of the key, one by one: those of the whole key (read: none), or the
    candidates of t as candidates gives them where select accepts all (read: some t).  The first
    read of a group after a change of it puts all its entries in order; past that, what a reader
    that stops early does not take is not looked at*)
  val ordered: term option -> 'a T -> (term * 'a) Seq.seq
  (*the same of the candidates of a query, as candidates_unifying gives them*)
  val ordered_unifying: term -> 'a T -> (term * 'a) Seq.seq
  (*whether the net gives the query q a structure term that it does not give t*)
  val beyond: term -> term -> 'a T -> bool
  val index_agrees: ('a * 'a -> bool) -> 'a T -> bool  (*for tests*)
end;

signature CONCEPT_REASONER =
sig
  datatype safety = Unsafe | Safe_By_User | Safe_By_System
  type entry =
   {concept: string, rule: thm, user: bool, safety: safety, pos: Position.T, name: Thm_Name.T}
  val dest_fact: theory -> term -> (string * string * term) option
  val is_concept_premise: theory -> term -> bool
  (*whether a concept premise of the theorem has a variable of a term or a type that neither its
    conclusion nor a condition has, which the search gives no value (8.1 of
    CONCEPT_DESIGN_B_REASONING.md): the system makes no rule of such a theorem (3.6, 33.1)*)
  val leaves_variable_without_value: theory -> thm -> bool
  val canonical: term -> term
  type form
  val form_of_goal: Proof.context -> term -> form option
  val form_of_value_arg: Proof.context -> term -> thm option
  val form_prop: form -> term
  val form_equation: form -> thm lazy option
  (*the term is the goal's own proposition, a concept fact in beta-eta normal form: as it was
    written, or its form*)
  val entries_for: Proof.context -> term -> entry list
  (*those of entries_for that match the goal, its variables fixed, and perhaps others, in the
    same order, one by one (Key_Entries.ordered): for readers that match each so*)
  val candidate_entry_seq: Proof.context -> term -> entry Seq.seq
  (*those of candidate_entry_seq whose depth record is not closed (32.3 of
    CONCEPT_DESIGN_B_REASONING.md): no step of completion behind them that gave values took the
    equations of an instance*)
  val unclosed_candidate_entry_seq: Proof.context -> term -> entry Seq.seq
  (*those under the key of the goal whose structure terms match the goal's at its structure
    positions, and perhaps others, in the order of their theorems, one by one
    (CONCEPT_SKELETON_MATCHING_PLAN.md 2.4): the candidates of a query of the index whose
    variables stand for the value arguments of the goal, its own schematic variables fixed*)
  val structure_entry_seq: Proof.context -> term -> entry Seq.seq
  (*whether the nets of the key of the goal give its structure query an entry that the literal
    read does not give*)
  val structure_beyond: Proof.context -> term -> bool
  (*the value arguments of a structure term, at every depth, in their order*)
  val value_args: theory -> term -> term list
  (*the structure term with each value argument a schematic variable of its own, of an index
    above those of the term*)
  val structure_query: theory -> term -> term
  (*the introduction rules about an arbitrary structure, in the order of their theorems*)
  val arbitrary_structure_rules: Proof.context -> entry list
  (*the entries of the theory alone at the keys that the instances of the pattern of a goal have*)
  val theory_entries_for: theory -> term -> entry list
  val activation_rules: Proof.context -> string ->
    {rule: thm, source: term, key: string * int} list
  (*the term is a structure term; those that match it, its variables fixed, and perhaps others:
    for readers that match each so*)
  val entries_without_premises: Proof.context -> term -> entry list
  val entries_without_premises_in_full: Proof.context -> term -> entry list  (*for tests*)
  type matched =
   {premises: term list, rule: thm lazy, concept_distance: int lazy,
    discharged: (entry * Concept_Package.step list) list}
  val context_facts: {stated: bool, premises: bool} -> Proof.context -> string ->
    (term * (unit -> thm)) list
  datatype match =
      Literal of matched
    | Structure of {matched: matched, forms: thm option list}
    | Not_Literal
    | Unmatched
  val match_entry: Proof.context ->
    {trace: bool, in_form: (entry -> term -> thm option) option,
      goal_side: (entry -> term -> thm option) option, may_close: term -> bool} ->
    term -> entry -> match
  val match_rule: Proof.context -> {trace: bool} -> term -> entry -> matched option
  (*the instance of a pattern (third) at which a term made of it (second) meets a term of a rule*)
  val instance_meeting: Proof.context -> term * term -> term -> term option
  val fresh_index: int -> int
  val instantiate_matched: Proof.context -> typ TVars.table * term Vars.table -> matched ->
    matched
  val discharge_prems: (term -> thm option) -> thm -> thm
  type equation = thm lazy
  datatype premise =
      Concept of
       {params: (string * (string * typ)) list, hyps: {hyp: term, simp: equation option} list,
        goal: int}
    | Remaining of {cond: term, simp: equation option, closed: thm option}
  datatype solution =
    Solution of
     {entry: entry option, rule: thm lazy, discharged: (entry * Concept_Package.step list) list,
      premises: premise list}
  type derivation = {top: int, goals: {goal: term, solutions: solution list} Inttab.table}
  val fold_derivation_terms: {lazy: bool} -> (term -> 'a -> 'a) -> derivation -> 'a -> 'a
  val derivation_terms: derivation -> term list
  val shown_hypothesis: {hyp: term, simp: equation option} -> term
  val shown_condition: {cond: term, simp: equation option, closed: thm option} -> term
  val formula_of: term -> term
  val formula_conv: Proof.context -> conv
  val under: {params: (string * (string * typ)) list, hyps: term list} -> term -> term
  val map_derivation: (term -> term) -> (thm -> thm) -> derivation -> derivation
  datatype failure = No_Plan | Stopped | Not_Concept_Goal
  datatype 'a result = Found of {value: 'a, cut_short: bool} | Failed of failure
  type destruct_work = {safe_intro: bool, notation: bool, masked_entries: bool}
  datatype site = In_Context | Internal_Call | Host_Premise | Theory_Level | Activation_List
  val destruct_assms: destruct_work -> site -> thm list -> Proof.context -> Proof.context
  val activation_list: theory -> string -> {rule: thm, mark: string list option} list
  val item_rules_of: theory -> string -> thm list
  val destruction_state: Proof.context ->
    {capped: (term * int) list, stopped: (term * term list) list}
  val mark_handled: thm -> thm
  val extraction_limit: int Config.T
  val extraction_limit_in_nested: int Config.T
  val extraction_trace: bool Config.T
  val extraction_strict: bool Config.T
  datatype extraction_verdict =
    Accepted | Refused of string | Not_Accepted of {intro: bool, text: string}
  val check_extraction: Proof.context -> thm -> extraction_verdict
  datatype rule_attribute = Concept_Intro | Concept_Extraction
  val rule_attribute: Proof.context -> thm -> rule_attribute option
  (*whether an application is to a level of a local theory, where a registration does nothing
    but on a layer of a block (level_registration, level_deletion)*)
  val on_level: Context.generic -> bool
  (*whether the application is the one of a registration that says it takes no effect there*)
  val speaks: Context.generic -> bool
  (*a registration that takes effect in the theory alone, at the attribute of position pos*)
  val on_theory: {kind: string, deleted: bool} -> Position.T -> (theory -> theory) ->
    Context.generic -> Context.generic
  (*the same with the thing named in full in the texts, as "concept_extraction rule" or
    "concept_import_too_general pattern"*)
  val on_theory_as: string -> {deleted: bool} -> Position.T -> (theory -> theory) ->
    Context.generic -> Context.generic
  (*a deletion: the term tells it from another, the function shows the thing*)
  val note_deletion_as: string -> Position.T -> term * (theory -> string) -> {found: bool} ->
    theory -> theory
  (*an attribute whose parser takes the position of its name*)
  val setup_attribute: binding -> (Position.T -> attribute context_parser) -> string -> unit
  val fact_context: Proof.context -> thm -> thm * Proof.context
  val add_instance_entries: Position.T -> {rule: thm, theorem: thm} -> theory -> theory
  (*through_body: made at an instance in a concept, or made of a concept's note that was*)
  val add_system_entries: Position.T -> {rule: thm, safety: safety, through_body: bool} list ->
    theory -> theory
  datatype declaration = Concept_Definition of string | Instance of string
  val left_side: thm -> term
  val variable_below_views: theory -> term -> term option
  (*add_instance without what it puts into the table for the instance itself: only tests call it*)
  val add_instance_equations:
    {declaration: declaration, conditioned: bool, rewrites: thm list, pos: Position.T} ->
      Context.generic -> Context.generic
  (*an instance declared: its rewrites into the selector Simpset, its rule and its theorem into the
    table, and the table completed against its equations*)
  val add_instance: {rule: thm, theorem: thm} ->
    {declaration: declaration, conditioned: bool, rewrites: thm list, pos: Position.T} ->
      Context.generic -> Context.generic
  (*a rule of the user put into the selector Simpset of a theory, declared at the position, and
    taken out of it*)
  val add_selector_rule: Position.T -> thm -> theory -> theory
  val delete_selector_rule: thm -> theory -> theory
  val rule_prop: thm -> term
  val has_work: theory -> term -> bool  (*for tests*)
  val premises_given: theory -> thm -> bool  (*for tests*)
  val entry_note: theory -> term ->
    ({walked: string list, record: {closed: bool, brought: int list * int list} option} option *
      bool) option  (*for tests*)
  val entry_sources: theory -> term ->
    {rules: term list, given: bool, completions_of: term list} option  (*for tests*)
  val sources_agree: theory -> bool  (*for tests*)
  val index_agrees: theory -> bool  (*for tests*)
  val forward_use_rules: theory -> term list  (*for tests*)
  val extraction_declarations: theory -> term list  (*for tests*)
  structure Key_Entries: CONCEPT_KEY_ENTRIES  (*for tests*)
  val context_index_agrees: Proof.context -> bool  (*for tests*)
  val contextual_contents: Proof.context ->
    {entries: term list, facts: (bool * (term * term)) list}  (*for tests*)
  val stored_work: theory ->
    {pieces:
      {kind: int, key: term, names: term list, size: int, held: (int * (string * int)) list} list,
     begun: (int * term) list}  (*for tests*)
  val taken_pieces: Proof.context -> (int * term) list  (*for tests*)
  val theory_propositions: theory -> term list  (*for tests*)
  (*the canonical proposition of the simplified shape of the entry of this canonical proposition*)
  val simplified_shape: Proof.context -> term -> term option
  (*a value argument a == a' as an entry's is simplified for its shape; none where that reaches
    the bound or changes nothing*)
  val simplify_value: Proof.context -> term -> thm option
  (*v = u of v == u, its schematic variables as they are*)
  val obj_eq: thm -> thm
  val masked_theorem_counts: Proof.context -> int list  (*for tests*)
  val premise_registrations: Proof.context -> (term * string) list  (*for tests*)
  val simp_premises: Proof.context -> term list * (int * bool) list
  datatype handling = Taken_Apart | Registered_Only | Merged
  type handled =
    {prop: term, hyps: term list, how: handling, prems: term list, batches: (int * bool) list,
     fresh: serial option}
  val handled_premises: Proof.context -> handled list
  val without_cache_where: bool -> (Proof.context -> 'a -> 'b) -> Proof.context -> 'a -> 'b
  val auto_extraction: bool Config.T
  val extract_concepts: thm list -> Proof.context -> Proof.context
  val extract_concepts_for_minilang: Proof.context -> attribute option
  (*the field indexed_facts of Concept.template_rules*)
  val take_indexed: thm list -> Proof.context -> Proof.context
  val lookup_fact: Proof.context -> term -> thm option
  val lookup_candidates: Proof.context -> term -> thm list
  val lookup_table: Proof.context -> thm list
  val fact_parts: Proof.context -> thm -> thm list
  (*theorems A |- A, premises of a lemma, taken apart; of an entry, the rules applied on the way
    to it, the latest first*)
  val take_premises_apart: thm list -> Proof.context ->
    (entry -> {thm: thm, name: Thm_Name.T} list) * Proof.context
  (*such theorems only given: nothing is taken apart*)
  val give_premises: thm list -> Proof.context -> Proof.context
  (*not a fact at hand, nor an entry whose conclusion the definitions alone give*)
  val is_rule: Proof.context -> entry -> bool
  (*Concept_Search.forward_rules*)
  val rules_on_fact: Proof.context -> term -> {thm: thm, name: Thm_Name.T} list
  (*the field fitting of Concept.template_rules*)
  val fitting: Proof.context -> thm -> thm list
end;

(*the form of a concept fact, sealed inside Concept_Reasoner*)
signature CONCEPT_FORM =
sig
  type form
  val concept: form -> string
  val structure_term: form -> term
  val inner: form -> term
  val prop: form -> term
  val equation: form -> thm lazy option
  (*the form of the concept fact that the proposition states, Trueprop (C t); no theorem*)
  val of_prop: theory -> term -> form
  val of_goal: Proof.context -> term -> form option
  val of_value_arg: Proof.context -> term -> thm option
  type fact
  (*hold: a premise of the theorem held as true in the context where the selector Simpset
    rewrites what follows it; look_up: those held put into the lookup table there*)
  val of_thm:
    {hold: thm -> Proof.context -> Proof.context,
      look_up: thm list -> Proof.context -> Proof.context} -> Proof.context -> thm -> fact option
  (*a theorem whose premises and conclusion are in their forms already, as a piece of work that
    a theory keeps has it*)
  val formed: Proof.context -> thm -> fact
  val thm_of: fact -> thm
  val conclusion: fact -> form
  val base_fact: Proof.context -> fact -> fact
  val companion: Proof.context -> thm -> fact -> fact option
end;

structure Concept_Reasoner: CONCEPT_REASONER =
struct

structure Loop = Forward_Loop_Detection;

datatype loop_label = By_Rule of Thm_Name.T * term | By_Definition of string;
type loop_chain = loop_label Loop.chain;
type found_loop = loop_label Loop.loop;

(** entries **)

datatype safety = Unsafe | Safe_By_User | Safe_By_System;

(*an entry as it is handed out, with the theorem that holds where it is asked for.  pos: where the
  declaration that made the entry stands; none where no declaration stands behind it, as for a
  fact put into a proof context.  name: the name hint of the theorem that the declaration
  registered, read there and nowhere later; for a rule that the declaration of a concept
  registers, the name of its fact that states it (declared_name); empty where it had none, and
  where the package made the entry: by strengthening, by simplifying its conclusion (a
  simplified shape), by completion, by taking a fact apart, or as a copy of an import.
  An entry without a name that is joined with another takes the name of that one
  (join_entries_by).  It is for what reports rules: what refers to a concept fact gives its
  proposition*)
type entry =
 {concept: string, rule: thm, user: bool, safety: safety, pos: Position.T, name: Thm_Name.T};



(** without a table of the concept cache **)

(*f on x without a table of the concept cache where wrap holds, else as it is; only the result
  of f is kept (4.11 of the plan of the cache)*)
fun without_cache_where wrap f ctxt x =
  if wrap then
    #1 (Concept.without_concept_cache (fn ctxt' => fn x' => (f ctxt' x', ctxt')) ctxt x)
  else f ctxt x;

(*ctxt without a table of the concept cache, which is not put back: an attribute that changes
  the concept data of a proof context takes it out before the change, so that no table spans it
  (6.2 of the plan of the cache)*)
val take_table_out = Concept.put_slot Concept.No_Table;



(** concept facts **)

val dest_fact = Concept_Package.dest_fact;

(*A premise !!xs. H1 ==> ... ==> Hn ==> C t is a concept premise unless some Hi concludes a
  concept fact in turn (4.1 of the search plan)*)
fun is_concept_premise thy prem =
  let val concludes_fact = is_some o dest_fact thy o Logic.strip_assums_concl in
    concludes_fact prem andalso not (exists concludes_fact (Logic.strip_assums_hyp prem))
  end;

(*Whether a concept premise of th has a variable, of a term or a type, that neither the
  conclusion nor a condition has.  The search gives such a variable no value (8.1 of
  CONCEPT_DESIGN_B_REASONING.md): it is fixed in the goal of that premise, which a fact in hand
  about one value does not close.  The system makes no rule of such a theorem (3.6, 33.1)*)
fun leaves_variable_without_value thy th =
  let
    val (concept_prems, conditions) = List.partition (is_concept_premise thy) (Thm.prems_of th);
    val others = Thm.concl_of th :: conditions;
    val (vars, tvars) = (fold Term.add_vars others [], fold Term.add_tvars others []);
    fun leaves prem =
      exists (not o member (op =) vars) (Term.add_vars prem []) orelse
      exists (not o member (op =) tvars) (Term.add_tvars prem []);
  in exists leaves concept_prems end;



(** the form of a concept fact **)

(*The form of C t (design 2.3): t in beta-eta normal form, rewritten by the selector Simpset and
  normalised again; for the predicate concept the views of major parents at the head of t are
  dropped before that and after it, for such a view keeps the hidden field.  Whatever tests,
  keys, compares or stores an entry takes a value made here; a goal is looked up and matched by
  its own proposition (entries_for, match_rule)*)

structure Form :> CONCEPT_FORM =
struct

(*inner: the structure term below the views of major parents at its head, whatever the
  predicate; equation: C t == the form for a goal, where the two differ; none in the conclusion
  of a fact*)
datatype form = Form of
 {concept: string, structure_term: term, inner: term, prop: term, equation: thm lazy option};

fun concept (Form {concept, ...}) = concept;
fun structure_term (Form {structure_term, ...}) = structure_term;
fun inner (Form {inner, ...}) = inner;
fun prop (Form {prop, ...}) = prop;
fun equation (Form {equation, ...}) = equation;

(*no schematic variables; ct: C t certified, where the caller has it*)
fun fixed_form ctxt (C, c, t) ct =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun normal t1 =
      if Envir.beta_eta_contract t1 aconv t1 then NONE else SOME Drule.beta_eta_conversion;
    fun simp t1 =
      if Concept_Type.may_rewrite ctxt t1 then
        SOME (Conv.arg_conv (Concept_Type.selector_conv ctxt))
      else NONE;
    (*for the predicate concept, whose views of major parents keep the hidden field*)
    fun below t1 =
      if C = Concept_Type.base_name thy andalso
        not (null (#1 (Concept_Type.strip_major_views thy t1)))
      then SOME (Concept_Type.concept_below_views_conv ctxt)
      else NONE;
    (*f tests t1 and, where that holds, gives a conversion of ct1, C t1 certified: carried, or
      certified here at the first step whose test holds*)
    fun step f (t1, ct1, eqs) =
      (case f t1 of
        SOME conv =>
          let
            val ct1' =
              (case ct1 of
                SOME ct1' => ct1'
              | NONE => Thm.cterm_of ctxt (Concept_Package.holds c t1));
            val eq = conv ct1';
          in
            if Thm.is_reflexive eq then (t1, SOME ct1', eqs)
            else (Thm.term_of (Thm.dest_arg (Thm.rhs_of eq)), SOME (Thm.rhs_of eq), eq :: eqs)
          end
      | NONE => (t1, ct1, eqs));
    val (t', _, steps) =
      (t, ct, []) |> step normal |> step below |> step simp |> step normal |> step below;
  in
    Form
     {concept = C, structure_term = t', inner = Concept_Type.below_major_views thy t',
      prop = HOLogic.mk_Trueprop (Concept_Package.holds c t'),
      equation =
        if null steps then NONE
        else
          SOME (Lazy.value
            (Drule.arg_cong_rule \<^cterm>\<open>Trueprop\<close>
              (foldl1 (uncurry Thm.transitive) (rev steps))))}
  end;

fun of_goal ctxt goal =
  dest_fact (Proof_Context.theory_of ctxt) goal |> Option.map (fn (C, c, t) =>
    if Term.maxidx_of_term goal = ~1 then fixed_form ctxt (C, c, t) NONE
    else
      let
        val {context, fix, thaw, thaw_thm, ...} = Concept_Type.fix_schematics ctxt [goal];
        val Form {structure_term, inner, prop, equation, ...} =
          fixed_form context (C, c, fix t) NONE;
      in
        Form
         {concept = C, structure_term = thaw structure_term, inner = thaw inner,
          prop = thaw prop, equation = Option.map (Lazy.map thaw_thm) equation}
      end);

(*The form of a value argument t (CONCEPT_SKELETON_MATCHING_PLAN.md 2.1), in beta-eta normal
  form: t rewritten by the selector Simpset and normalised again, as a structure term is, its
  schematic variables fixed meanwhile; t == the form, none where the two are the same*)
fun of_value_arg ctxt t =
  if not (Concept_Type.may_rewrite ctxt t) then NONE
  else
    let
      fun formed ctxt' t' =
        let val eq = Concept_Type.selector_conv ctxt' (Thm.cterm_of ctxt' t') in
          if Thm.is_reflexive eq then NONE
          else SOME (Conv.fconv_rule (Conv.arg_conv Drule.beta_eta_conversion) eq)
        end;
    in
      if Term.maxidx_of_term t = ~1 then formed ctxt t
      else
        let val {context, fix, thaw_thm, ...} = Concept_Type.fix_schematics ctxt [t]
        in Option.map thaw_thm (formed context (fix t)) end
    end;

(*the form of the concept fact that prop states, Trueprop (C t); there is no theorem*)
fun of_prop thy prop =
  let val (C, _, t) = the (dest_fact thy prop) in
    Form
     {concept = C, structure_term = t, inner = Concept_Type.below_major_views thy t,
      prop = prop, equation = NONE}
  end;

(*A theorem ... ==> C t in beta-eta normal form, with its conclusion in the form, and each
  premise that concludes a concept fact; its schematic variables have index 0.  Each is brought
  into its form where the premises before it are held as true (3.1 of the plan of fact entries),
  as Simplifier.asm_lr_simplify does, which would rewrite the other premises too*)
datatype fact = Fact of {thm: thm, conclusion: form};

fun thm_of (Fact {thm, ...}) = thm;
fun conclusion (Fact {conclusion, ...}) = conclusion;

(*the fact of a theorem whose premises and conclusion are in their forms*)
fun formed ctxt th0 =
  let
    val thy = Proof_Context.theory_of ctxt;
    val th = Drule.zero_var_indexes th0;
    val (C, _, t) = the (dest_fact thy (Thm.concl_of th));
  in
    Fact
     {thm = th,
      conclusion =
        Form
         {concept = C, structure_term = t, inner = Concept_Type.below_major_views thy t,
          prop = Thm.concl_of th, equation = NONE}}
  end;

fun of_thm {hold, look_up} ctxt th0 =
  let
    val thy = Proof_Context.theory_of ctxt;
    val th = Conv.fconv_rule Drule.beta_eta_conversion th0;
  in
    if is_none (dest_fact thy (Thm.concl_of th)) then NONE
    else
      let
        fun fact_conv ctxt' ct =
          (case dest_fact thy (Thm.term_of ct) of
            SOME (C, c, t) =>
              (case fixed_form ctxt' (C, c, t) (SOME (Thm.dest_arg ct)) of
                Form {equation = SOME eq, ...} => Lazy.force eq
              | _ => Thm.reflexive ct)
          | NONE => Thm.reflexive ct);
        fun first_prem_conv ctxt' =
          Conv.implies_conv
            (Conv.params_conv ~1 (Conv.concl_conv ~1 o fact_conv) ctxt') Conv.all_conv;
        (*The premises of th1 in turn, then its conclusion; assumed: the premises before th1.  A
          premise in its form is assumed, by Thm.assume_hyps, so that a procedure may prove from
          it, and discharged again: it stays a premise.  holding: ctxt' where assumed is held as
          true, made where a run first needs it, so that each premise is put once; held: whether
          the run needs it.  Premises held change the tables of the context: holding has no table
          of the concept cache (4.11 of the plan of the cache)*)
        fun parts assumed holding ctxt' th1 =
          let
            fun convert conv held ctxt'' =
              Conv.fconv_rule
                (conv (if held then look_up assumed (Lazy.force holding) else ctxt'')) th1;
            fun form conv =
              if null assumed then convert conv false ctxt'
              else Concept_Type.held_if_needed (convert conv) ctxt';
          in
            if Thm.no_prems th1 then form fact_conv
            else
              let
                val th2 = form first_prem_conv;
                val prem = Thm.cprem_of th2 1;
                val (prem_th, ctxt1) = Thm.assume_hyps prem ctxt';
                val holding1 =
                  Lazy.lazy (fn () => Thm.assume_hyps prem (Lazy.force holding) |-> hold);
              in
                parts (assumed @ [prem_th]) holding1 ctxt1 (Thm.implies_elim th2 prem_th)
                |> Thm.implies_intr prem
              end
          end;
      in
        Concept_Type.fixing ctxt (Thm.prop_of th :: Thm.hyps_of th)
          (fn ctxt' => fn freeze => fn _ =>
            parts [] (Lazy.lazy (fn () => take_table_out ctxt')) ctxt' (freeze th))
        |> formed ctxt |> SOME
      end
  end;

(*... ==> concept u for a fact ... ==> C t, u being t below the views of major parents at its
  head (Concept_Package.concept_below).  t is in its form, and so are its subterms: the selector
  Simpset does not run again*)
fun base_fact ctxt (fact as Fact {thm, conclusion = Form {concept = C, ...}}) =
  if C = Concept_Type.base_name (Proof_Context.theory_of ctxt) then fact
  else formed ctxt (Concept_Package.concept_below ctxt thm);

(*... ==> D u for a fact of which ... ==> concept u is the base fact, u being made by an instance
  with the theorem of_concept: concept (c ?xs) ==> D (c ?xs); u is as the fact has it, which is
  its form unless the step bound of the selector Simpset stopped the simplification of the fact*)
fun companion ctxt of_concept fact =
  try (fn th => th RS of_concept) (thm_of (base_fact ctxt fact))
  |> Option.map (formed ctxt o Conv.fconv_rule Drule.beta_eta_conversion);

end;

type form = Form.form;
val form_of_goal = Form.of_goal;
val form_of_value_arg = Form.of_value_arg;
val form_prop = Form.prop;
val form_equation = Form.equation;



(** the table **)

(* keys *)

(*The key of an entry and of a goal is read off the structure term itself: the constant at its
  head, a view of a major parent included; a variable of the context; one key for all structures
  with a schematic variable at the head, under which the table has nothing (insert).  The rules of
  the user about an arbitrary structure have a key of their own, read off no term: no goal has
  it, and every goal reads it after its own (arbitrary_structure_rules).  The rows of these rules
  that only activation reads are under a concept's name, or a relation's predicate, behind a key
  of their own (activation_key; 31.3 and 31.6 of CONCEPT_DESIGN_B_REASONING.md).  No constant has
  a name like the last four*)

val schematic_key = "?";
val arbitrary_structure_key = "?rules";
fun activation_key name = "?act " ^ name;

(*a key that no structure term has, among those under which the table has entries*)
fun no_structure_key key =
  key = arbitrary_structure_key orelse String.isPrefix (activation_key "") key;

(*The key of such a row for the loop detection, the same in every run and theory (13.5): the
  name it is filed under and the proposition of its rule.  Printed once, at registration, and
  kept as a tag of the row's theorem*)
val loop_key_tag = "concept_loop_key";
fun print_rule_prop L = ML_Syntax.print_term (Term.map_abs_vars (K "") L);
fun loop_key name L = "?rule " ^ name ^ " " ^ print_rule_prop L;

fun key_of t =
  (case Term.head_of t of
    Const (c, _) => c
  | Free (x, _) => ":" ^ x
  | _ => schematic_key);

(*the structure term of the conclusion of a proposition H1 ==> ... ==> C t*)
fun prop_structure prop =
  (case Logic.strip_imp_concl prop of
    \<^Const_>\<open>Trueprop for \<open>_ $ t\<close>\<close> => SOME t
  | _ => NONE);

(*the schematic variable at the head of the structure of a form: such a structure is any
  structure.  It is read off the term itself: on a view of a major parent there is one structure
  for each value of the variable below it*)
fun schematic_head form =
  (case Term.head_of (Form.structure_term form) of head as Var _ => SOME head | _ => NONE);


(* structure positions and value positions *)

(*The argument positions of an application whose head is a constant or a free variable
  (CONCEPT_SKELETON_MATCHING_PLAN.md 0): a structure position where the type of the argument
  is a concept type, of sort concept; a value position otherwise.  Where a rule is paired with a
  goal, the goal's term decides.  The structure term of a concept fact is at a structure
  position.  What stands at a structure position is taken apart again; a value argument, the
  argument at a value position, is taken whole.  A variable, a constant, an abstraction and an
  application with a schematic variable at its head are not taken apart.
  structure_positions: the head and the arguments of t, each with whether it is at a structure
  position, where t is so taken apart.  positions_by: the same, a position being a structure
  position where its type satisfies at_structure*)
fun positions_by at_structure t =
  let fun position u = (u, at_structure (fastype_of u)) in
    (case Term.strip_comb t of
      (_, []) => NONE
    | (head as Const _, args) => SOME (head, map position args)
    | (head as Free _, args) => SOME (head, map position args)
    | _ => NONE)
  end;

fun concept_typed thy T = Sign.of_sort thy (T, \<^sort>\<open>concept\<close>);

fun structure_positions thy = positions_by (concept_typed thy);

(*t with each value argument, as positions_by at_structure takes t apart, a schematic variable
  ?v of its own numbered from i on; and the value arguments, in their order*)
fun abstract_value_args at_structure i t =
  let
    fun walk u (n, args) =
      (case positions_by at_structure u of
        SOME (head, positions) => fold_map argument positions (n, args) |>> curry list_comb head
      | NONE => (u, (n, args)))
    and argument (u, true) acc = walk u acc
      | argument (u, false) (n, args) = (Var (("v", i + n), fastype_of u), (n + 1, u :: args));
    val (t', (_, args)) = walk t (0, []);
  in (t', rev args) end;

(*the value arguments of a structure term t, at every depth, in their order*)
fun value_args thy = #2 o abstract_value_args (concept_typed thy) 0;

(*conv at each value argument of ct, as positions_by at_structure takes it apart*)
fun value_args_conv at_structure conv ct =
  (case positions_by at_structure (Thm.term_of ct) of
    SOME (_, positions) =>
      fold (fn (_, at) => fn cv =>
          Conv.combination_conv cv (if at then value_args_conv at_structure conv else conv))
        positions Conv.all_conv ct
  | NONE => Conv.all_conv ct);

(*t with each value argument a schematic variable of its own, of an index above those of t,
  which stands for any term: as a query of the net (Key_Entries.candidates_unifying), t without
  schematic variables, its candidates are the entries whose structure terms match t at its
  structure positions, and perhaps others*)
fun structure_query thy t =
  #1 (abstract_value_args (concept_typed thy) (Term.maxidx_of_term t + 1) t);

(*The value arguments of t, each with the term at its position in s, the structure term of a
  rule, in their order, where s matches t literally at the structure positions of t under env,
  which this extends; none where it does not.  Where t is not taken apart at a position, s and t
  are matched there as a whole*)
fun match_structure thy (s, t) env =
  let
    fun walk (s', t') (pairs, env') =
      (case (structure_positions thy s', structure_positions thy t') of
        (SOME (head', args'), SOME (head, args)) =>
          if length args' <> length args then raise Pattern.MATCH
          else fold argument (map #1 args' ~~ args) (pairs, Pattern.match thy (head', head) env')
      | _ => (pairs, Pattern.match thy (s', t') env'))
    and argument (s', (t', true)) (pairs, env') = walk (s', t') (pairs, env')
      | argument (s', (t', false)) (pairs, env') = ((s', t') :: pairs, env');
  in
    SOME (walk (s, t) ([], env) |>> rev)
      handle Pattern.MATCH => NONE | Pattern.Pattern => NONE
  end;


(* entries of one proposition *)

(*a term with its schematic variables named in the order in which they first occur: the same
  for terms that differ in the names of schematic variables only*)
val canonical = Loop.canonical;

fun stronger (Safe_By_System, _) = Safe_By_System
  | stronger (_, Safe_By_System) = Safe_By_System
  | stronger (Safe_By_User, _) = Safe_By_User
  | stronger (_, safety) = safety;

(*What a part of the table has for one proposition, and what the set says of a key: one value
  usable everywhere, or one for each premise of the simplifier that gave it, with the mask of
  that premise, in the order they came; never both.  A value is added only where none serves
  the call, so masks are never compared.  That a masked value is used only where it holds, and
  wherever it holds, rests on the simplifier: a premise in force stays in force below*)
datatype 'a masked = Unmasked of 'a | Masked of ('a * (Proof.context -> bool)) list;

fun map_masked f (Unmasked a) = Unmasked (f a)
  | map_masked f (Masked alts) = Masked (map (apfst f) alts);

fun usable _ (Unmasked a) = SOME a
  | usable ctxt (Masked alts) = Option.map #1 (find_first (fn (_, mask) => mask ctxt) alts);

(*a value usable wherever what a call with this mask writes is used.  A masked call runs where
  its premise is in force (destruct_facts): a masked value usable there is usable wherever
  that premise is*)
fun serving ctxt mask m =
  (case (mask, m) of
    (_, Unmasked a) => SOME a
  | (NONE, Masked _) => NONE
  | (SOME _, _) => usable ctxt m);

fun add_masked (NONE, a) _ = Unmasked a
  | add_masked (SOME mask, a) NONE = Masked [(a, mask)]
  | add_masked (SOME mask, a) (SOME (Masked alts)) = Masked (alts @ [(a, mask)])
  | add_masked (SOME _, _) (SOME m) = m;

(*the mask of what a masked call writes for the theorem th0 that the handler of simp got*)
fun mask_of th0 ctxt = Raw_Simplifier.simproc_can_use_thm ctxt th0;

(*How completion made an entry (32.2, 32.3 of CONCEPT_DESIGN_B_REASONING.md).  walked: the
  declarations whose equations made it, by their names (declaration_name), none of which it is
  completed against again; record: none while no step that made it gave values, so that it
  takes every step, as an entry in the table in its own right does; else whether one of those
  steps was of an instance (closed), and the term and the type variables that the last of them
  brought in, by their places in the order of canonical on its proposition*)
type depth_record = {closed: bool, brought: int list * int list};
type depth = {walked: string list, record: depth_record option};

(*the names of the term and the type variables of a proposition, in the order of canonical*)
fun canonical_variables prop =
  (map #1 (rev (Term.add_vars prop [])), map #1 (rev (Term.add_tvars prop [])));

(*the places in names of those of xs that it has*)
fun places_in names xs =
  map_filter (fn x => (case find_index (fn y => y = x) names of ~1 => NONE | i => SOME i)) xs;

(*a record with its positions moved from the variables of prop onto those of prop', which calls
  them as rename and renameT say*)
fun moved_record prop (rename, renameT) prop' ({closed, brought = (is, js)}: depth_record) =
  let
    val (names, tnames) = canonical_variables prop;
    val (names', tnames') = canonical_variables prop';
  in
    {closed = closed,
     brought =
      (places_in names' (map_filter (rename o nth names) is),
       places_in tnames' (map_filter (renameT o nth tnames) js))}: depth_record
  end;

(*a depth with its record moved so (32.4, 32.5)*)
fun moved_depth prop renames prop' : depth option -> depth option =
  Option.map (fn {walked, record} =>
    {walked = walked, record = Option.map (moved_record prop renames prop') record});

(*an entry as the table keeps it.  name: as entry has it; depth: none for an entry that is in the
  table in its own right; through_body: made at an instance in a concept, by the import or by a
  completion with the declaration of that instance, or made of an entry that was (33.4)*)
type stored =
 {concept: string, rules: thm masked, user: bool, safety: safety, pos: Position.T,
  name: Thm_Name.T, depth: depth option, through_body: bool};

fun first_rule ({rules, ...}: stored) =
  (case rules of Unmasked th => th | Masked alts => #1 (hd alts));

(*the declarations that have made an entry of this depth*)
fun walked_by (depth: depth option) = (case depth of SOME {walked, ...} => walked | NONE => []);

(*whether a step of completion that gave values took the equations of an instance (32.3)*)
fun closed (s: stored) =
  (case #depth s of SOME {record = SOME {closed, ...}, ...} => closed | _ => false);

fun handed_out ctxt (s: stored) : entry =
  {concept = #concept s, rule = Thm.transfer' ctxt (first_rule s), user = #user s,
   safety = #safety s, pos = #pos s, name = #name s};

fun map_rules f ({concept, rules, user, safety, pos, name, depth, through_body}: stored)
    : stored =
  {concept = concept, rules = map_masked f rules, user = user, safety = safety, pos = pos,
   name = name, depth = depth, through_body = through_body};

fun with_mark safety
    ({concept, rules, user, safety = safety', pos, name, depth, through_body}: stored) : stored =
  {concept = concept, rules = rules, user = user, safety = stronger (safety, safety'), pos = pos,
   name = name, depth = depth, through_body = through_body};

(*two depths alike, whatever the order of their lists*)
fun eq_record (r: depth_record, r': depth_record) =
  #closed r = #closed r' andalso
  eq_set (op =) (#1 (#brought r), #1 (#brought r')) andalso
  eq_set (op =) (#2 (#brought r), #2 (#brought r'));
fun eq_depth (d: depth, d': depth) =
  eq_set (op =) (#walked d, #walked d') andalso eq_option eq_record (#record d, #record d');

(*for tests: two entries alike; the masks of masked rules, functions, are not compared*)
fun eq_stored (s: stored, s': stored) =
  #concept s = #concept s' andalso
  (case (#rules s, #rules s') of
    (Unmasked th, Unmasked th') => Thm.eq_thm (th, th')
  | (Masked alts, Masked alts') => eq_list (Thm.eq_thm o apply2 #1) (alts, alts')
  | _ => false) andalso
  #user s = #user s' andalso #safety s = #safety s' andalso #pos s = #pos s' andalso
  eq_option eq_depth (#depth s, #depth s') andalso #through_body s = #through_body s';

(*the variables that a record lets a step give values: none where it is closed*)
fun open_variables ({closed, brought}: depth_record) = if closed then ([], []) else brought;

(*the depth of two entries of one proposition: in the table in its own right where one of the
  two is; else made by the declarations of both, so that neither is walked again, with the more
  open record: none where one of the two has none; else closed only where both are, with the
  open variables of both*)
fun join_records (SOME r, SOME r') =
      let val ((is, js), (is', js')) = (open_variables r, open_variables r') in
        SOME
         {closed = #closed r andalso #closed r',
          brought = (union (op =) is' is, union (op =) js' js)}
      end
  | join_records _ = NONE;
fun join_depths (SOME d, SOME d') =
      SOME
       {walked = union (op =) (#walked d') (#walked d),
        record = join_records (#record d, #record d')}
  | join_depths _ = NONE;

(*whether the depth d' lets an entry take a step that d does not; the same of records*)
fun more_open_record (NONE, _) = false
  | more_open_record (SOME _, NONE) = true
  | more_open_record (SOME r, SOME r') =
      let val ((is, js), (is', js')) = (open_variables r, open_variables r') in
        not (#closed r') andalso
          (#closed r orelse not (subset (op =) (is', is)) orelse not (subset (op =) (js', js)))
      end;
fun more_open (NONE, _) = false
  | more_open (SOME _, NONE) = true
  | more_open (SOME d, SOME d') =
      not (subset (op =) (#walked d, #walked d')) orelse
      more_open_record (#record d, #record d');

(*whether completion takes with s0 every step that it takes with s, and gives at least as
  strong a mark: s is no more open, its mark is no stronger, and it has passed through an
  instance in a concept where s0 has*)
fun completion_covers (s0: stored, s: stored) =
  not (more_open (#depth s0, #depth s)) andalso
  stronger (#safety s0, #safety s) = #safety s0 andalso
  (#through_body s orelse not (#through_body s0));

(*of two entries of one proposition one stays: one without a mask, then one of a user, then the
  lesser theorem; where the two tie in all of these, the first, so after a merge the entry of
  the first parent.  It stays with its position, and with its name, or where it has none that of
  the other.  Two with masks keep the theorems of both, those of the first one first (append
  joins the two lists).  Its mark is the stronger of the two, its depth that of the two joined;
  it has passed through an instance in a concept where both have*)
fun join_entries_by append (s: stored, s': stored) : stored =
  let
    fun rank ({rules, user, ...}: stored) =
      (case rules of Unmasked _ => false | Masked _ => true, not user);
    val ord = prod_ord bool_ord bool_ord o apply2 rank ||| Thm.thm_ord o apply2 first_rule;
    val (kept: stored, other: stored) = if ord (s, s') = GREATER then (s', s) else (s, s');
    val {concept, rules, user, pos, name, ...} = kept;
    val rules' =
      (case (#rules s, #rules s') of
        (Masked alts, Masked alts') => Masked (append (alts, alts'))
      | _ => rules);
  in
    {concept = concept, rules = rules', user = user, safety = stronger (#safety s, #safety s'),
     pos = pos, name = if Thm_Name.is_empty name then #name other else name,
     depth = join_depths (#depth s, #depth s'),
     through_body = #through_body s andalso #through_body s'}
  end;

val join_entries = join_entries_by (op @);

(*the masked values of the second that the first lacks by eq, behind those of the first*)
fun append_masked eq (alts, alts') =
  fold (fn alt as (a, _) => fn acc =>
    if exists (fn (a', _) => eq (a, a')) acc then acc else acc @ [alt]) alts' alts;

(*for a merge of work done elsewhere: a theorem that the first has, hypotheses included, is not
  added again, so that an entry does not grow with the merges*)
val merge_entries = join_entries_by (append_masked Thm.eq_thm);

(*xq and yq, each in the order ord, merged into one in that order, as far as it is asked for;
  of two equal elements that of xq first.  merge takes what pulling them gave, so that the
  sequence whose element waits is not pulled again*)
fun merge_ordered ord xq yq =
  let
    fun merge NONE y = y
      | merge x NONE = x
      | merge (x as SOME (a, xq')) (y as SOME (b, yq')) =
          if ord (b, a) = LESS then SOME (b, Seq.make (fn () => merge x (Seq.pull yq')))
          else SOME (a, Seq.make (fn () => merge (Seq.pull xq') y));
  in Seq.make (fn () => merge (Seq.pull xq) (Seq.pull yq)) end;

(*the elements of a list one by one, each taken as it is asked for (Seq.of_list makes the
  whole sequence at once)*)
fun list_seq [] = Seq.empty
  | list_seq (x :: xs) = Seq.make (fn () => SOME (x, list_seq xs));

(*the sequences, each in the order ord, merged into one in that order: by halves, so that an
  element passes through as many merges as the logarithm of their number; of equal elements
  that of the earlier sequence first*)
fun merge_all_ordered _ [] = Seq.empty
  | merge_all_ordered _ [xq] = xq
  | merge_all_ordered ord xqs =
      let val (front, back) = chop (length xqs div 2) xqs
      in merge_ordered ord (merge_all_ordered ord front) (merge_all_ordered ord back) end;

structure Key_Entries :> CONCEPT_KEY_ENTRIES =
struct

(*the entries of one structure term, and these in the order of the key, made at the first read*)
type 'a group = {entries: 'a Termtab.table, in_order: (term * 'a) list lazy};

datatype 'a T =
  Key_Entries of
   {by_prop: 'a Termtab.table, groups: 'a group Termtab.table, net: term Net.net,
    ord: 'a * 'a -> order};

fun init ord =
  Key_Entries {by_prop = Termtab.empty, groups = Termtab.empty, net = Net.empty, ord = ord};

fun table (Key_Entries {by_prop, ...}) = by_prop;

(*a proposition without a structure term is filed as one on any structure*)
fun structure_of prop = canonical (the_default (Var (("S", 0), dummyT)) (prop_structure prop));

(*the order of the key: ord, ties by the propositions*)
fun key_ord ord ((prop, x), (prop', x')) =
  (case ord (x, x') of EQUAL => Term_Ord.fast_term_ord (prop, prop') | r => r);

fun make_group ord entries : 'a group =
  {entries = entries, in_order = Lazy.lazy (fn () => sort (key_ord ord) (Termtab.dest entries))};

(*(prop, x) into its group, which is made again, and its structure term into the net where the
  group is new*)
fun add_entry ord (prop, x) (groups, net) =
  let val s = structure_of prop in
    (case Termtab.lookup groups s of
      SOME {entries, ...} =>
        (Termtab.update (s, make_group ord (Termtab.update (prop, x) entries)) groups, net)
    | NONE =>
        (Termtab.update (s, make_group ord (Termtab.make [(prop, x)])) groups,
         Net.insert_term (K false) (s, s) net))
  end;

fun update (prop, x) (Key_Entries {by_prop, groups, net, ord}) =
  let val (groups', net') = add_entry ord (prop, x) (groups, net) in
    Key_Entries
     {by_prop = Termtab.update (prop, x) by_prop, groups = groups', net = net', ord = ord}
  end;

fun map_entry prop f es =
  (case Termtab.lookup (table es) prop of
    SOME x => (update (prop, f x) es handle Termtab.SAME => es)
  | NONE => es);

fun delete_safe prop (es as Key_Entries {by_prop, groups, net, ord}) =
  if Termtab.defined by_prop prop then
    let
      val s = structure_of prop;
      val entries = Termtab.delete prop (#entries (the (Termtab.lookup groups s)));
      val (groups', net') =
        if Termtab.is_empty entries
        then (Termtab.delete s groups, Net.delete_term (op aconv) (s, s) net)
        else (Termtab.update (s, make_group ord entries) groups, net);
    in
      Key_Entries
       {by_prop = Termtab.delete prop by_prop, groups = groups', net = net', ord = ord}
    end
  else es;

(*the tables joined by Termtab.join; the groups and the net of the larger side, with each entry
  of the other side as joined.  A side whose table is the joined one stays as it is.  Both sides
  were made by init with the same order*)
fun join f (es as Key_Entries {by_prop, ...}, es' as Key_Entries {by_prop = by_prop', ...}) =
  let val joined = Termtab.join f (by_prop, by_prop') in
    if pointer_eq (joined, by_prop) then es
    else if pointer_eq (joined, by_prop') then es'
    else
      let
        val (Key_Entries {groups, net, ord, ...}, smaller) =
          if Termtab.size by_prop' > Termtab.size by_prop then (es', by_prop) else (es, by_prop');
        val (groups', net') =
          Termtab.fold (fn (prop, _) => add_entry ord (prop, the (Termtab.lookup joined prop)))
            smaller (groups, net);
      in Key_Entries {by_prop = joined, groups = groups', net = net', ord = ord} end
  end;

(*the groups whose structure terms the net gives t; Net.match_term needs t in beta-eta normal
  form, and the net hands out each structure term once*)
fun matching_groups groups net t =
  map (the o Termtab.lookup groups) (Net.match_term net (Envir.beta_eta_contract t));

(*those that the net gives a query whose variables stand for any term, each once*)
fun unifying_groups groups net q = map (the o Termtab.lookup groups) (Net.unify_term net q);

fun candidates_by groups_of select t (Key_Entries {by_prop, groups, net, ...}) =
  let
    val found =
      groups_of groups net t
      |> maps (fn {entries, ...} => filter (select o #1) (Termtab.dest entries));
  in if length found = Termtab.size by_prop then by_prop else Termtab.make found end;

fun candidates select t es = candidates_by matching_groups select t es;
fun candidates_unifying select q es = candidates_by unifying_groups select q es;

(*the entries of the groups gs merged in the order of the key*)
fun merged ord gs =
  merge_all_ordered (key_ord ord)
    (map (fn {in_order, ...} => list_seq (Lazy.force in_order)) gs);

fun ordered read (Key_Entries {groups, net, ord, ...}) =
  merged ord
    (case read of
      NONE => Termtab.fold (cons o #2) groups []
    | SOME t => matching_groups groups net t);

fun ordered_unifying q (Key_Entries {groups, net, ord, ...}) =
  merged ord (unifying_groups groups net q);

fun beyond q t (Key_Entries {net, ...}) =
  let val literal = Net.match_term net (Envir.beta_eta_contract t)
  in exists (fn s => not (member (op aconv) literal s)) (Net.unify_term net q) end;

(*The net has the structure term of each group once, and nothing else; a group has the
  entries of the key under its structure term as by_prop has them, in the order of the key.
  eq: two values alike.  That a value of a group is the object that by_prop has cannot be
  asked: a minor garbage collection by several threads may copy an immutable object twice*)
fun index_agrees eq (Key_Entries {by_prop, groups, net, ord}) =
  eq_list (op aconv) (sort Term_Ord.fast_term_ord (Net.content net), Termtab.keys groups) andalso
  Termtab.forall (fn (prop, _) =>
    (case Termtab.lookup groups (structure_of prop) of
      SOME {entries, ...} => Termtab.defined entries prop
    | NONE => false)) by_prop andalso
  Termtab.forall (fn (s, {entries, in_order}) =>
    member (op aconv) (Net.lookup net (Net.key_of_term s)) s andalso
    Termtab.forall (fn (prop, x) =>
      structure_of prop aconv s andalso
        (case Termtab.lookup by_prop prop of SOME x' => eq (x, x') | NONE => false))
      entries andalso
    eq_list (eq_pair (op aconv) eq)
      (Lazy.force in_order, sort (key_ord ord) (Termtab.dest entries)))
    groups;

end;

(*the entries of a key, each by its proposition with canonical variables, with the index within
  the key: one entry of one proposition*)
type table = stored Key_Entries.T Symtab.table;

fun entries_of tab key =
  (case Symtab.lookup tab key of SOME es => Key_Entries.table es | NONE => Termtab.empty);

(*e into es, entries by their propositions: where es has one for prop, the two joined, the one
  that es has first*)
fun join_into join (prop, e) es =
  Key_Entries.update
    (prop, (case Termtab.lookup (Key_Entries.table es) prop of SOME e' => join (e', e) | NONE => e))
    es;


(* registration *)

(*what goes into the table is a fact in its form: the key and the proposition of the entry are
  read off it*)
type registration =
 {fact: Form.fact, user: bool, safety: safety, mask: (Proof.context -> bool) option,
  pos: Position.T, name: Thm_Name.T,
  base: bool};   (*a base fact, which strengthening made of another entry*)

(*the proposition by which the table tells the entry of a fact from its other entries*)
fun entry_prop fact = canonical (Thm.prop_of (Form.thm_of fact));

(*the proposition by which a rule is known: as it is stated, whatever the names of its
  variables*)
fun rule_prop th = canonical (Envir.beta_eta_contract (Thm.prop_of th));

(*What puts an entry into the part of the theory.  Rule: the declaration of a rule, of the user
  or of the package, known by the proposition that the rule states; it puts the own entries of
  the rule.  Completion: the completion of an entry, known by the proposition of that entry; it
  puts the own entries of what the entry is completed to.  Given: what a declaration or a
  completion gave when it was taken apart, the products of forward-use rules among it, also
  those that a late pass makes (32.2), and what the attribute extract_concepts put: every
  entry reached, whether the theory had it then or not (destruction_entries); and what the
  declaration of a concept registers: the entries of its views and its item rules (3 and 14.4
  of the plan of item rules); no deletion takes that back (2.3 of the entry plan)*)
datatype source = Rule of term | Completion of term | Given;

fun eq_source (Rule p, Rule q) = p aconv q
  | eq_source (Completion p, Completion q) = p aconv q
  | eq_source (Given, Given) = true
  | eq_source _ = false;

(*a place of the table, a source, and the entry that this source alone puts there*)
type row = (string * term) * (source * stored);

(*The sources of an entry of a theory, kept beside it.  One: the entry is what that source
  puts.  Several: two sources or more, each with what it alone puts; the entry is these
  joined*)
datatype sources = One of source | Several of (source * stored) list;

fun source_rows (e: stored, One source) = [(source, e)]
  | source_rows (_, Several rows) = rows;

(*for tests: two entries of a theory with their sources alike*)
fun eq_with_sources (e, e') =
  eq_stored (#1 e, #1 e') andalso
  eq_list (eq_pair eq_source eq_stored) (source_rows e, source_rows e');

(*two entries of one proposition with their sources: the entries joined, and the sources of
  both; what one source has put twice is joined*)
fun join_with_sources ((e, srcs), (e', srcs')) =
  (join_entries (e, e'),
   (case (srcs, srcs') of
     (One source, One source') =>
       if eq_source (source, source') then srcs else Several [(source', e'), (source, e)]
   | _ =>
       Several
        (AList.join eq_source (K join_entries)
          (source_rows (e, srcs), source_rows (e', srcs')))));

structure Term2tab =
  Table(type key = term * term val ord = prod_ord Term_Ord.fast_term_ord Term_Ord.fast_term_ord);

(*the two rows of one theorem among the concept facts of a context: that of a stated fact, and
  that of a fact that assumption destruction gave (by a rule, an instance, an activation or
  strengthening).  A stated fact: one that came into assumption destruction (a statement, a
  premise of a subgoal or of the simplifier, a fact that the package hands in), a part of it,
  or the form of either*)
type rows = {stated: thm masked option, derived: thm masked option};

val no_rows: rows = {stated = NONE, derived = NONE};

fun row_of stated ({stated = s, derived = d}: rows) = if stated then s else d;

fun put_row stated row ({stated = s, derived = d}: rows) : rows =
  if stated then {stated = SOME row, derived = d} else {stated = s, derived = SOME row};

(*The concept facts that have come into a context, for the instantiation of the schematic
  variables of a goal (concept_fact.ML).  A row offers one theorem: the form of a
  fact, or the fact as it came in where that is another proposition.  Its key: the proposition
  of the form with that of the theorem offered, so the row of a form has the form twice.  The
  rows of stated facts are apart from the others: their order depends on the stated facts
  alone.  Under the concept of each fact, its rows (whether stated, and the key), newest first,
  each with its number in the order of arrival; next: the number of the next one*)
type context_facts =
 {facts: rows Term2tab.table, by_concept: (int * (bool * (term * term))) list Symtab.table,
  next: int};

(*what work on a context wrote into its concept facts: the rows that it changed, and the rows
  that came in with their concepts, in the order of arrival*)
type context_rows =
 {facts: ((term * term) * rows) list, arrivals: (string * (bool * (term * term))) list};

(*An equation of a declaration, A1 ==> ... ==> Ak ==> P ==> l = r, as the package has handed it
  over (2.5 of the plan of fact entries).  conditions: k, the number of its first premises that
  are conditions, such as concept (c ?xs) that the command rewrites left in front; they go in
  front of a completion, the premises P of the user do not.  taken_apart: whether what it
  completes is taken apart (32.4 of CONCEPT_DESIGN_B_REASONING.md): so the rewrites of an
  instance, not the equations of a concept nor those that the type layer gives for an instance*)
type rewrite = {equation: thm, conditions: int, taken_apart: bool};

fun left_side equation =
  let val eq = Logic.strip_imp_concl (Thm.prop_of equation) in
    #1 (Logic.dest_equals eq handle TERM _ => HOLogic.dest_eq (HOLogic.dest_Trueprop eq))
  end;

(*the constant at the head of a left side; no constant has the empty name*)
fun head_constant l = (case Term.head_of l of Const (c, _) => c | _ => "");
fun left_head ({equation, ...}: rewrite) = head_constant (left_side equation);

(*What declares equations (32.3 of CONCEPT_DESIGN_B_REASONING.md): the definition of a concept, for
  its projection equations and the values of its mapped fields, by the name of the concept; an
  instance, for all of its equations, by the name of the instance.  One step of completion takes the
  equations of one declaration*)
datatype declaration = Concept_Definition of string | Instance of string;

(*the names of the two kinds apart*)
fun declaration_name (Concept_Definition c) = "concept " ^ c
  | declaration_name (Instance c) = "instance " ^ c;

(*whether a declaration is that of an instance in a concept, through whose body what it puts
  passes*)
fun in_body thy (Instance c) = is_some (Concept_Package.ambient_of thy c)
  | in_body _ (Concept_Definition _) = false;

(*the equations of a declaration as a theory records them.  instance: an instance made them, so
  that a step of it that gives values closes; in_body: an instance in a concept, whose step makes
  what has passed through it, and which an entry that has passed through one does not take
  (33.4)*)
type equations = {instance: bool, in_body: bool, rewrites: rewrite list};

(*A forward-acting rule, by its proposition: an introduction rule about an arbitrary structure or
  an entailment that the user registers (Arbitrary_Rule); or a forward-use rule, a rule of
  concept_extraction whose first premise is a concept fact (Forward_Use_Rule, 28).  Each
  completes by the late pass (32.5)*)
datatype forward_acting = Arbitrary_Rule of term | Forward_Use_Rule of term;

(*a declaration as a theory records it (32.2).  Selector_Rule: a rule that the user has added to
  the selector Simpset (33.6), by the left sides of the rewrite rules that the simplifier makes
  of it*)
datatype declared =
  Equations of equations | Forward_Acting of forward_acting | Selector_Rule of term list;

fun forward_acting_prop (Arbitrary_Rule L) = L
  | forward_acting_prop (Forward_Use_Rule L) = L;

(*the names of the records of the two kinds, apart from those of declarations of equations and
  from each other*)
fun rule_declaration_name (Arbitrary_Rule L) = "rule " ^ print_rule_prop L
  | rule_declaration_name (Forward_Use_Rule L) = "forward-use rule " ^ print_rule_prop L;

(*that of a rule added to the selector Simpset, by its proposition, apart from all of these*)
fun selector_rule_name L = "selector rule " ^ print_rule_prop L;

(*the constants at the heads of the left sides of the equations of a declaration*)
fun declaration_heads ({rewrites, ...}: equations) = distinct (op =) (map left_head rewrites);


(* the work that the limit has stopped *)

(*What an activation result needs beyond the list that gave it (4A.3).  at: the fact that the
  work is at, the entry that the table holds in the result's place, the result or the companion
  that replaces it (strengthen); changed: the selector Simpset has changed the head of its
  structure; apart: into an instance, whose term is to be taken apart; supplements: the new
  entries that strengthening gave it in another concept, each with a list still to activate*)
type 'fact further =
  {fact: 'fact, at: 'fact, changed: bool, apart: bool, supplements: 'fact list};

(*A step that the limit has refused a node (4A.5).  In a context its concept facts are in their
  forms and it has its chain (stopped_step); kept in a theory it has theorems without context
  and no chain (kept_step)*)
datatype ('fact, 'chain) step =
  Apply_Rules of thm * (int * (string * int)) list * 'chain
    (*to a relation fact; the keys of the rules that the detection has withheld there, and the
      chain of steps by extraction rules that led to the node: the continuation leaves those
      rules out and goes on with the chain*)
| Take_Apart of 'fact    (*a concept fact of the first stage*)
| Forward_Batch of 'fact * (string * int) list * 'chain
    (*at the place of a batch (31.5): the theorem standing there, the keys of the rules
      that the detection has withheld there, and the chain*)
| Further_Work of 'fact further;   (*of an activation result in the table*)

(*the kind of a step*)
val forward_batch_kind = 3;
fun step_kind (Apply_Rules _) = 0
  | step_kind (Take_Apart _) = 1
  | step_kind (Further_Work _) = 2
  | step_kind (Forward_Batch _) = forward_batch_kind;

(*the theorem that a step is applied to, of a fact by thm_of*)
fun step_thm _ (Apply_Rules (th, _, _)) = th
  | step_thm thm_of (Forward_Batch (fact, _, _)) = thm_of fact
  | step_thm thm_of (Take_Apart fact) = thm_of fact
  | step_thm thm_of (Further_Work {at, ...}) = thm_of at;

(*a step with its theorem of rules, its facts and its chain mapped; the chain with the theorem
  mapped*)
fun map_step on_thm _ on_chain _ (Apply_Rules (th, held, chain)) =
      let val th' = on_thm th in Apply_Rules (th', held, on_chain th' chain) end
  | map_step _ on_fact _ on_fact_chain (Forward_Batch (fact, held, chain)) =
      let val fact' = on_fact fact in Forward_Batch (fact', held, on_fact_chain fact' chain) end
  | map_step _ on_fact _ _ (Take_Apart fact) = Take_Apart (on_fact fact)
  | map_step _ on_fact _ _ (Further_Work {fact, at, changed, apart, supplements}) =
      Further_Work
       {fact = on_fact fact, at = on_fact at, changed = changed, apart = apart,
        supplements = map on_fact supplements};

(*A piece of work that the limit refused a declaration of a theory, as the theory keeps it: its
  step; size, by which the work is bounded (as stopped has it); names: entries of the theory, under
  which it is named.  Its identity: the kind of its step and the key of its node, the proposition
  that the step is applied to with canonical variables.  The theory has one piece of an identity,
  whichever declarations left it*)
type kept_step = (thm, unit) step;
type kept_piece = {step: kept_step, size: int, names: Termset.T};

structure Piece_Ids =
  Table(type key = int * term val ord = prod_ord int_ord Term_Ord.fast_term_ord);

fun kept_id (step: kept_step) = (step_kind step, canonical (Thm.prop_of (step_thm I step)));

(*the step a does at least what the step b of the same identity does: it withholds no rule that
  b applies, takes the instance term apart where b does, and makes the supplementary
  activations of b (on results that may differ: join_kept)*)
fun covers (a: kept_step, b: kept_step) =
  (case (a, b) of
    (Apply_Rules (_, held, ()), Apply_Rules (_, held', ())) => subset (op =) (held, held')
  | (Forward_Batch (_, held, ()), Forward_Batch (_, held', ())) => subset (op =) (held, held')
  | (Take_Apart _, Take_Apart _) => true
  | (Further_Work w, Further_Work w') =>
      (#apart w orelse not (#apart w')) andalso
      subset (op aconv) (apply2 (map (canonical o Thm.prop_of) o #supplements) (w', w))
  | _ => false);

(*the piece a does at least what the piece b of the same identity does: its step does (covers),
  within a size bound no smaller, and it is named under every name of b*)
fun does_at_least (a: kept_piece, b: kept_piece) =
  covers (#step a, #step b) andalso #size b <= #size a andalso Termset.subset (#names b, #names a);

(*Two bodies of one piece joined: the step that does what each of them does, the larger size, the
  names of both.  The theorems that their steps are at state one proposition up to the names of
  its variables (step_thm); the lesser stays.  The results of two further works at one entry may
  differ (a companion and facts it replaces): the lesser stays too, as what the list of either
  gives was made where it was formed.  Where the first does at least what the second does, it
  stays as it is (SAME)*)
fun join_kept (a: kept_piece, b: kept_piece) : kept_piece =
  if does_at_least (a, b) then raise Piece_Ids.SAME
  else
    let
      fun lesser (th, th') = if Thm.thm_ord (th, th') = GREATER then th' else th;
      val step =
        (case (#step a, #step b) of
          (Apply_Rules (th, held, ()), Apply_Rules (th', held', ())) =>
            Apply_Rules (lesser (th, th'), inter (op =) held' held, ())
        | (Forward_Batch (th, held, ()), Forward_Batch (th', held', ())) =>
            Forward_Batch (lesser (th, th'), inter (op =) held' held, ())
        | (Take_Apart th, Take_Apart th') => Take_Apart (lesser (th, th'))
        | (Further_Work w, Further_Work w') =>
            Further_Work
             {fact = lesser (#fact w, #fact w'), at = lesser (#at w, #at w'),
              changed = #changed w orelse #changed w', apart = #apart w orelse #apart w',
              supplements =
                sort_distinct (Term_Ord.fast_term_ord o apply2 (canonical o Thm.prop_of))
                  (#supplements w @ #supplements w')}
        | (step, _) => step);
    in
      {step = step, size = Int.max (#size a, #size b), names = Termset.merge (#names a, #names b)}
    end;

(*The work that the limit has stopped at the declarations of a theory.  pieces: by identity;
  named: under each entry, the pieces named under it, exactly those that have it among their
  names; begun: for a piece whose work is in the theory, the body that was begun, which does at
  least what the piece does.  Nothing takes such a piece in again; one whose body has grown since
  it was begun is begun no more.  keys: those of the entries in named, made where they are first
  asked for: an activation meets an item that it does not store only on one of them*)
type kept_work =
 {pieces: kept_piece Piece_Ids.table, named: Piece_Ids.set Termtab.table,
  begun: kept_piece Piece_Ids.table, keys: Symtab.set lazy};

(*the key of the entry of a name, a proposition H1 ==> ... ==> C t: read off its conclusion*)
fun name_key prop = (case prop_structure prop of SOME t => key_of t | NONE => schematic_key);

fun make_work {pieces, named, begun} : kept_work =
  {pieces = pieces, named = named, begun = begun,
   keys =
    Lazy.lazy (fn () =>
      Termtab.fold (fn (prop, _) => Symtab.insert_set (name_key prop)) named Symtab.empty)};

val no_work =
  make_work {pieces = Piece_Ids.empty, named = Termtab.empty, begun = Piece_Ids.empty};

(*the begun body of an identity, kept only where it does at least what the piece does*)
fun begun_at pieces id begun =
  (case (Piece_Ids.lookup begun id, Piece_Ids.lookup pieces id) of
    (SOME body, SOME piece) =>
      if does_at_least (body, piece) then begun else Piece_Ids.delete id begun
  | _ => begun);

(*a piece of an identity joined into the work, and named under its names*)
fun keep_piece (id, piece: kept_piece) ({pieces, named, begun, ...}: kept_work) : kept_work =
  let val pieces' = Piece_Ids.join (K join_kept) (pieces, Piece_Ids.make [(id, piece)]) in
    make_work
     {pieces = pieces',
      named =
        Termset.fold (fn name =>
            Termtab.map_default (name, Piece_Ids.empty) (Piece_Ids.insert_set id))
          (#names piece) named,
      begun = begun_at pieces' id begun}
  end;

(*a piece begun with this body*)
fun begin_piece (id, body: kept_piece) ({pieces, named, begun, keys}: kept_work) : kept_work =
  {pieces = pieces, named = named,
   begun = begun_at pieces id (Piece_Ids.join (K join_kept) (begun, Piece_Ids.make [(id, body)])),
   keys = keys};

(*the work of two theories joined: the pieces of both, and the bodies that either has begun,
  joined, where they do at least what the joined pieces do*)
fun join_work (a: kept_work, b: kept_work) : kept_work =
  let
    fun join_ids (ids, ids') =
      let val ids'' = Piece_Ids.merge (K true) (ids, ids')
      in if pointer_eq (ids'', ids) then raise Termtab.SAME else ids'' end;
    val pieces = Piece_Ids.join (K join_kept) (#pieces a, #pieces b);
    val begun = Piece_Ids.join (K join_kept) (#begun a, #begun b);
  in
    make_work
     {pieces = pieces, named = Termtab.join (K join_ids) (#named a, #named b),
      begun = Piece_Ids.fold (fn (id, _) => begun_at pieces id) begun begun}
  end;

(*What the traversals of a writing leave of the work that the limit has stopped: pieces, each
  with the names that it is to have, and the pieces begun, each with the body that was begun*)
type work_delta =
 {pieces: (Piece_Ids.key * kept_piece) list, begun: (Piece_Ids.key * kept_piece) list};

fun fact_place fact = (key_of (Form.structure_term (Form.conclusion fact)), entry_prop fact);

fun place ({fact, ...}: registration) = fact_place fact;

(*what a registration in its own right has: no depth, and no mark*)
val own_note: depth option * bool = (NONE, false);

(*the constants of the structure term of an entry*)
fun entry_constants thy (s: stored) =
  (case dest_fact thy (Thm.concl_of (first_rule s)) of
    SOME (_, _, t) => Term.add_const_names t []
  | NONE => []);


(* the simplified shape of an entry (CONCEPT_SKELETON_MATCHING_PLAN.md 11.3, 11.4) *)

(*a value argument a == a': by the closing simpset of the contextual simpset of ctxt, as the lookup
  table simplifies a fact (further_forms), within the bound of its own counter; none where that
  reaches the bound or changes nothing*)
fun simplify_value ctxt a =
  let val closing = Concept_Type.closing_simpset ctxt (Concept_Type.contextual_simpset ctxt) in
    Concept_Type.closing_rewrite ctxt closing (Thm.cterm_of ctxt a)
    |> Option.mapPartial (Option.filter (not o Thm.is_reflexive))
  end;

(*The simplified shape of the rule th of thy: th with each value argument of the structure term
  of its conclusion simplified once by simplify_value in ctxt, its schematic variables fixed
  meanwhile; an argument whose simplification fails or reaches the bound stays.  The positions
  are those of th as it is, with no goal to decide: a type variable that a concept type may
  instantiate makes a structure position (0 of the plan).  None where nothing changes; ctxt is
  forced only where th has a value argument*)
fun simplified_shape_of thy ctxt0 th =
  let
    fun may_be_concept T =
      concept_typed thy T orelse
      (case T of
        TFree (_, S) => Sign.subsort thy (\<^sort>\<open>concept\<close>, S)
      | TVar (_, S) => Sign.subsort thy (\<^sort>\<open>concept\<close>, S)
      | _ => false);
    val concl = Thm.concl_of th;
    val has_value_arg =
      (case (dest_fact thy concl, try (Term.dest_comb o HOLogic.dest_Trueprop) concl) of
        (SOME (_, _, t), SOME (_, t0)) =>
          t0 aconv t andalso not (null (#2 (abstract_value_args may_be_concept 0 t)))
      | _ => false);
  in
    if not has_value_arg then NONE
    else
      let
        val ctxt = Lazy.force ctxt0;
        fun simplify ct =
          Concept_Type.fixing ctxt [Thm.term_of ct] (fn ctxt' => fn freeze => fn fix =>
            (case Option.join (\<^try>\<open>simplify_value ctxt' (fix (Thm.term_of ct))\<close>) of
              SOME eq => eq
            | NONE => freeze (Thm.reflexive ct)));
        val th' =
          th
          |> Conv.fconv_rule (Conv.concl_conv ~1
              (HOLogic.Trueprop_conv (Conv.arg_conv (value_args_conv may_be_concept simplify))))
          |> Conv.fconv_rule Drule.beta_eta_conversion |> Drule.zero_var_indexes;
      in if canonical (Thm.prop_of th') aconv canonical (Thm.prop_of th) then NONE else SOME th' end
  end;

(*of each entry that has a simplified shape, the canonical proposition of the shape, by the
  canonical proposition of the entry: what tells the search that the two are of one source.
  Each writing of the entry makes its shape with the simpset of that moment.  An earlier shape
  stays in the table as a row of the source that wrote it, and goes when that source is deleted;
  the record names the shape written last; at a merge the shapes of both parents stay, and of two
  records the first parent's holds.  So a shape outlives its record where the entry is written
  again under a simpset that gives another shape, or where a merge keeps the other parent's
  record: it is then an entry without a record.  A record outlives its shape where a deletion
  takes the shape; only a record whose shape stands in the table at its key counts
  (simplified_shape)*)
structure Simplified_Shapes = Generic_Data
(
  type T = term Termtab.table;
  val empty = Termtab.empty;
  fun merge data = Termtab.join (K #1) data;
);

fun note_shape (th, th') =
  Simplified_Shapes.map
    (Termtab.update (canonical (Thm.prop_of th), canonical (Thm.prop_of th')));


local

(*the two parts of the table: nothing outside this block writes them.  The part of the theory
  has each entry with its sources beside it (join_with_sources): an entry is what its sources
  put, joined, and is in the table exactly while it has a source.  The search reads the
  entries; a deletion reads the sources (unregister_theory).  by_constant: for each constant,
  the entries whose structure terms have it, by their propositions with their keys, so that
  completion reads only the entries that an equation can meet.  declared: the declarations of
  equations by their names (declaration_name), the forward-acting rules by theirs
  (rule_declaration_name), and the rules added to the selector Simpset by theirs
  (selector_rule_name); by_head: the names of the first by the constants at the heads of the
  left sides of their equations, for what a registration is completed against: an added rule is
  not there, for an entry registered after it is formed with it already; forward_acting: the
  names of the forward-acting rules, so that a traversal asks in one step whether there are any
  (31.4).
  pending: the declarations against which not every entry is completed: in a merge, those that
  one parent has and another has not, and those that a parent has pending; the step at the
  beginning of a theory completes against them, and every entry is completed against the
  others.  joined: where a merge joined two entries that are not one object, for that step.
  All are one value: a parent that holds entries then holds these too.  work: what the limit
  has stopped at declarations, named under entries of this part; a merge joins the work of
  both parents*)
structure Static = Theory_Data
(
  type T =
   {entries: (stored * sources) Key_Entries.T Symtab.table,
    by_constant: string Termtab.table Symtab.table,
    declared: declared Symtab.table, by_head: string list Symtab.table,
    forward_acting: Symtab.set, pending: Symtab.set,
    joined: Termtab.set Symtab.table, work: kept_work};
  val empty: T =
    {entries = Symtab.empty, by_constant = Symtab.empty, declared = Symtab.empty,
     by_head = Symtab.empty, forward_acting = Symtab.empty, pending = Symtab.empty,
     joined = Symtab.empty, work = no_work};
  (*an entry that both parents have from one ancestor, unchanged, is one object, unless a
    garbage collection has copied it twice: joined with its copy it is the same*)
  fun merge_entry (e, e') =
    if pointer_eq (e, e') then raise Termtab.SAME else join_with_sources (e, e');
  (*the places where both have an entry and the two are not one object, into joined*)
  fun differing (es, es') =
    Symtab.fold (fn (key, under') =>
      (case Symtab.lookup es key of
        SOME under =>
          if pointer_eq (under, under') then I
          else
            Termtab.fold (fn (prop, e') =>
              (case Termtab.lookup (Key_Entries.table under) prop of
                SOME e =>
                  not (pointer_eq (e, e')) ?
                    Symtab.map_default (key, Termtab.empty) (Termtab.insert_set prop)
              | NONE => I)) (Key_Entries.table under')
      | NONE => I)) es';
  fun only_in (a: T) (b: T) =
    Symtab.fold (fn (name, _) => not (Symtab.defined (#declared b) name) ? Symtab.insert_set name)
      (#declared a);
  fun merge (a: T, b: T) : T =
    {entries = Symtab.join (K (Key_Entries.join (K merge_entry))) (#entries a, #entries b),
     by_constant = Symtab.join (K (Termtab.merge (K true))) (#by_constant a, #by_constant b),
     declared = Symtab.merge (K true) (#declared a, #declared b),
     by_head = Symtab.join (K (Library.merge (op =))) (#by_head a, #by_head b),
     forward_acting = Symtab.merge (K true) (#forward_acting a, #forward_acting b),
     pending =
       Symtab.merge (K true) (#pending a, #pending b) |> only_in a b |> only_in b a,
     joined =
       Symtab.join (K (Termtab.merge (K true))) (#joined a, #joined b)
       |> differing (#entries a, #entries b),
     work = join_work (#work a, #work b)};
);

(*the entries of a theory, each with its sources*)
val theory_part = #entries o Static.get;

structure Contextual = Proof_Data
(
  type T = table;
  fun init _ = Symtab.empty;
);

(*beside the contextual part: filed where assumption destruction looks at a concept fact, where a
  premise in force is put, and where an entry enters the contextual part*)
structure Context_Facts = Proof_Data
(
  type T = context_facts;
  fun init _ = {facts = Term2tab.empty, by_concept = Symtab.empty, next = 0};
);

(*The sources kept beside the contextual part: by place, the rows of what a context was given,
  each source with what it alone put there, as the part of the theory keeps them
  (join_with_sources).  add_contextual writes one at each call that has a source, outside proof
  bodies and without a mask, whether it writes the entry or the theory covers it; the rule at
  the put reads them (only_by_rules), a capped fact keeps them in its snapshot (again), and a
  deletion on a level drops some, there and in the snapshots (unregister_contextual,
  forget_entries)*)
structure Contextual_Sources = Proof_Data
(
  type T = (stored * sources) Key_Entries.T Symtab.table;
  fun init _ = Symtab.empty;
);

(*the entry of a registration, with its depth and whether it has passed through an instance in
  a concept*)
fun entry_of (depth, through_body) ({fact, user, safety, mask, pos, name, ...}: registration)
    : stored =
  {concept = Form.concept (Form.conclusion fact),
   rules = add_masked (mask, Form.thm_of fact) NONE, user = user, safety = safety, pos = pos,
   name = name, depth = depth, through_body = through_body};

(*by_constant with an entry at a place, or without it*)
fun index_entry thy (key, prop) s =
  fold (fn c => Symtab.map_default (c, Termtab.empty) (Termtab.update (prop, key)))
    (entry_constants thy s);
fun unindex_entry thy (_, prop) s =
  fold (fn c => Symtab.map_entry c (Termtab.delete_safe prop)) (entry_constants thy s);


(*the entries of a key in the order of their theorems: the part of the theory is read in this
  order; the contextual part is sorted at each read (contextual_entries)*)
val no_contextual_entries: stored Key_Entries.T =
  Key_Entries.init (Thm.thm_ord o apply2 first_rule);
val no_theory_entries: (stored * sources) Key_Entries.T =
  Key_Entries.init (Thm.thm_ord o apply2 (first_rule o #1));

fun contextual_key_entries ctxt key =
  the_default no_contextual_entries (Symtab.lookup (Contextual.get ctxt) key);
fun theory_key_entries thy key =
  the_default no_theory_entries (Symtab.lookup (theory_part thy) key);

(*nothing enters at the key of a schematic structure: it would serve every goal.  The rules
  about an arbitrary structure have a key of their own.  none: the key without entries*)
fun insert_by none join (key, prop) e tab =
  if key = schematic_key then tab
  else
    Symtab.update (key, join_into join (prop, e) (the_default none (Symtab.lookup tab key))) tab;

val insert = insert_by no_contextual_entries join_entries;

(*What the traversals of a writing left, joined into the work where the entries of the writing
  are in: a piece is named under entries of the part alone, and one without such a name is not
  kept*)
fun add_delta entries (delta: work_delta) work =
  let
    fun is_entry prop = Termtab.defined (entries_of entries (name_key prop)) prop;
    fun add (id, {step, size, names}: kept_piece) =
      let val names' = Termset.restrict is_entry names in
        if Termset.is_empty names' then I
        else keep_piece (id, {step = step, size = size, names = names'})
      end;
  in work |> fold add (#pieces delta) |> fold begin_piece (#begun delta) end;

(*entries that leave the part leave the names of the pieces; a piece left without a name
  leaves the work*)
fun forget_names props (work: kept_work) : kept_work =
  fold (fn prop => fn (work' as {pieces, named, begun, ...}: kept_work) =>
    (case Termtab.lookup named prop of
      NONE => work'
    | SOME ids =>
        make_work
         {pieces =
            Piece_Ids.fold (fn (id, ()) => fn pieces' =>
              (case Piece_Ids.lookup pieces' id of
                SOME {step, size, names} =>
                  let val names' = Termset.remove prop names in
                    if Termset.is_empty names' then Piece_Ids.delete id pieces'
                    else Piece_Ids.update (id, {step = step, size = size, names = names'}) pieces'
                  end
              | NONE => pieces')) ids pieces,
          named = Termtab.delete prop named, begun = begun})) props work;

in

(*the row of a registration at a place, under a source; note: the depth of the entry and
  whether it has passed through an instance in a concept, own_note for a registration in its own
  right*)
fun row_at at source note r : row =
  (at, (source, map_rules Thm.trim_context (entry_of note r)));

(*the rows of sourced registrations, each at the place of its fact*)
fun rows_of note (registrations: (source * registration) list) : row list =
  map (fn (source, r) => row_at (place r) source note r) registrations;

(*a row whose entry has passed through an instance in a concept*)
fun row_through_body ((place, (source, s)): row) : row =
  (place,
   (source,
    {concept = #concept s, rules = #rules s, user = #user s, safety = #safety s, pos = #pos s,
     name = #name s, depth = #depth s, through_body = true}));

(*the entries of rows put into a table: where the table has the entry, or the rows give it
  twice, the two are joined*)
fun put_rows (rows: row list) = fold (fn (place, (_, s)) => insert place s) rows;

(*The only writer of the part of the theory that adds.  made gets the theory before anything
  of this registration is in it; what it gives goes in at once, so no entry of a registration
  can hide the activation of another.  Each row goes in as the entry of its one source, joined
  with the entry that is there and its sources; an unmasked row at the key of a structure brings
  the row of its simplified shape, of the same source, where the rule has one and, for a
  completion, the shape leaves no variable without value (33.1), without a name and with the
  depth moved onto the shape's proposition.  The shape comes after what made gives, so this
  writing does not complete it; from then on it is an entry as any other, which later
  declarations, late passes and the put-back after a deletion take.  Then what the traversals of
  the writing left of the work that the limit stopped goes into the work*)
fun write_theory (made: theory -> row list * work_delta list) thy =
  let
    val (rows0, deltas) = made thy;
    val ctxt = Lazy.lazy (fn () => Proof_Context.init_global thy);
    val shapes = Unsynchronized.ref (Termtab.empty: thm option Termtab.table);
    fun shape th =
      let val prop = Thm.prop_of th in
        (case Termtab.lookup (! shapes) prop of
          SOME r => r
        | NONE =>
            let val r = simplified_shape_of thy ctxt (Thm.transfer thy th)
            in Unsynchronized.change shapes (Termtab.update (prop, r)); r end)
      end;
    (*no shape of a completion that leaves a variable without value (33.1)*)
    fun kept_shape (Completion _) th' = not (leaves_variable_without_value thy th')
      | kept_shape _ _ = true;
    fun shape_row (((key, _), (source, s)): row) =
      if key = schematic_key orelse no_structure_key key then []
      else
        (case #rules s of
          Unmasked th =>
            (case shape th |> Option.mapPartial (Option.filter (kept_shape source)) of
              SOME th' =>
                [(((key, canonical (Thm.prop_of th')),
                  (source,
                   {concept = #concept s, rules = Unmasked (Thm.trim_context th'),
                    user = #user s, safety = #safety s, pos = #pos s, name = Thm_Name.empty,
                    depth = moved_depth (Thm.prop_of th) (SOME, SOME) (Thm.prop_of th') (#depth s),
                    through_body = #through_body s})), (th, th'))]
            | NONE => [])
        | Masked _ => []);
    val shaped = maps shape_row rows0;
    val rows = rows0 @ map #1 shaped;
  in
    thy |> Static.map (fn {entries, by_constant, declared, by_head, forward_acting, pending,
        joined, work} =>
      let
        val entries' =
          fold (fn (place, (source, s)) =>
              insert_by no_theory_entries join_with_sources place (s, One source))
            rows entries;
        val by_constant' =
          fold (fn (place as (key, prop), (_, s)) =>
              (not (Termtab.defined (entries_of entries key) prop) andalso
                Termtab.defined (entries_of entries' key) prop) ?
              index_entry thy place s)
            rows by_constant;
      in
        {entries = entries', by_constant = by_constant', declared = declared, by_head = by_head,
         forward_acting = forward_acting, pending = pending, joined = joined,
         work = fold (add_delta entries') deltas work}
      end)
    |> Context.theory_map (fold (note_shape o #2) shaped)
  end;

(*the entry that the theory has at this key of this proposition*)
fun theory_entry thy (key, prop) =
  Option.map #1 (Termtab.lookup (entries_of (theory_part thy) key) prop);

(*whether the theory has an entry at this key of this proposition*)
fun in_theory thy (key, prop) = Termtab.defined (entries_of (theory_part thy) key) prop;

(*the sources of the entry that a table of rows, of the theory or kept beside a contextual
  part, has at this key of this proposition; none where it has no entry*)
fun sources_at tab (key, prop) =
  (case Termtab.lookup (entries_of tab key) prop of
    SOME e => map #1 (source_rows e)
  | NONE => []);

fun theory_sources thy = sources_at (theory_part thy);

(*the entries of a table, each with its key and its proposition*)
fun table_entries tab =
  Symtab.fold (fn (key, es) =>
    Termtab.fold (fn (prop, s) => cons ((key, prop), s)) (Key_Entries.table es)) tab [];

(*places (key, proposition) as a set*)
fun place_member places (key, prop) =
  (case Symtab.lookup places key of
    SOME props => Termtab.defined props prop
  | NONE => false);
fun place_insert (key, prop) =
  Symtab.map_default (key, Termtab.empty) (Termtab.update (prop, ()));
fun fold_places f =
  Symtab.fold (fn (key, props) => Termtab.fold (fn (prop, ()) => f (key, prop)) props);

(*the declaration of this name, that of a forward-acting rule or of a rule added to the selector
  Simpset, leaves the record (32.8, 33.6), and is pending no more; neither is in by_head*)
fun forget_declaration name =
  Static.map (fn {entries, by_constant, declared, by_head, forward_acting, pending, joined,
      work} =>
    {entries = entries, by_constant = by_constant, declared = Symtab.delete_safe name declared,
     by_head = by_head, forward_acting = Symtab.delete_safe name forward_acting,
     pending = Symtab.delete_safe name pending, joined = joined, work = work});
val forget_forward_acting = forget_declaration o rule_declaration_name;

(*The only one that takes entries away: for the deletion of the rule that states the
  proposition rule.  The candidates are the places of the entries that the rule put, those of
  the entries that the completions of these put, and so on (31.6 of
  CONCEPT_DESIGN_B_REASONING.md: by key and proposition; a completion names its proposition).
  They leave the table with their sources.  It gives the
  rows that sources which stay put at the candidates: the declaration of another rule, what was
  given, the completion of an entry that is no candidate.  These are to be registered again
  (unregister_and_complete).  The record of the rule goes too, where there is one.  None where
  no entry has the rule among its sources.  A merge with a theory that still has the rule brings
  it back.  A candidate that no source which stays puts leaves the names of the work*)
fun unregister_theory rule thy =
  let
    val {entries, by_constant, declared, by_head, forward_acting, pending, joined, work} =
      Static.get thy;
    fun deleted (Rule p) = p aconv rule
      | deleted _ = false;
    (*the entries that the rule put, each with what the rule put there*)
    val own =
      Symtab.fold (fn (key, under_key) => Termtab.fold (fn (prop, e) =>
        (case AList.lookup eq_source (source_rows e) (Rule rule) of
          SOME s => cons ((key, prop), s)
        | NONE => I)) (Key_Entries.table under_key)) entries [];
  in
    if null own then NONE
    else
      let
        (*the places of the completions of each entry*)
        fun completion place (Completion q) = Termtab.cons_list (q, place)
          | completion _ _ = I;
        fun completions place e = fold (completion place o #1) (source_rows e);
        val completed_to =
          Symtab.fold (fn (key, under_key) => Termtab.fold (fn (prop, e) =>
            completions (key, prop) e) (Key_Entries.table under_key)) entries Termtab.empty;
        fun reach [] candidates = candidates
          | reach ((place as (_, prop)) :: more) candidates =
              if place_member candidates place then reach more candidates
              else
                reach (Termtab.lookup_list completed_to prop @ more)
                  (place_insert place candidates);
        val candidates = reach (map #1 own) Symtab.empty;
        val candidate_props = fold_places (Termtab.insert_set o #2) candidates Termtab.empty;
        fun stays (Completion q) = not (Termtab.defined candidate_props q)
          | stays source = not (deleted source);
        val put_back: row list =
          fold_places (fn place as (key, prop) =>
            (case Termtab.lookup (entries_of entries key) prop of
              SOME e => append (map (pair place) (filter (stays o #1) (source_rows e)))
            | NONE => I)) candidates [];
        val staying = fold (Termtab.insert_set o #2 o #1) put_back Termtab.empty;
        val leaving =
          Termtab.fold (fn (prop, ()) => not (Termtab.defined staying prop) ? cons prop)
            candidate_props [];
        fun delete (key, prop) = Symtab.map_entry key (Key_Entries.delete_safe prop);
        fun unindex (place as (key, prop)) =
          (case Termtab.lookup (entries_of entries key) prop of
            SOME (s, _) => unindex_entry thy place s
          | NONE => I);
      in
        SOME (put_back,
          thy
          |> Static.put
           {entries = fold_places delete candidates entries,
            by_constant = fold_places unindex candidates by_constant, declared = declared,
            by_head = by_head, forward_acting = forward_acting, pending = pending,
            joined = joined, work = forget_names leaving work}
          |> forget_forward_acting (Arbitrary_Rule rule))
      end
  end;

(*for tests: the sources of the entry of the theory with this proposition*)
fun entry_sources thy prop =
  get_first (fn ((_, prop'), e) => if prop aconv prop' then SOME (source_rows e) else NONE)
    (table_entries (theory_part thy))
  |> Option.map (fn rows =>
     {rules = map_filter (fn (Rule p, _) => SOME p | _ => NONE) rows,
      given = exists (fn (Given, _) => true | _ => false) rows,
      completions_of = map_filter (fn (Completion q, _) => SOME q | _ => NONE) rows});

(*for tests: every entry with several sources is what they put, joined: its mark, its note,
  its user flag and the proposition of its theorem*)
fun sources_agree thy =
  let
    fun same (s: stored, s': stored) =
      #safety s = #safety s' andalso #user s = #user s' andalso
      eq_option eq_depth (#depth s, #depth s') andalso #through_body s = #through_body s' andalso
      Thm.prop_of (first_rule s) aconv Thm.prop_of (first_rule s');
  in
    table_entries (theory_part thy) |> forall (fn (_, (s, srcs)) =>
      (case srcs of
        One _ => true
      | Several rows =>
          (case rev (map #2 rows) of
            s' :: (more as _ :: _) =>
              same (s, fold (fn s2 => fn s1 => join_entries (s1, s2)) more s')
          | _ => false)))
  end;

(*the entries of a theory, each with its key and its proposition*)
fun theory_entries thy = map (apsnd #1) (table_entries (theory_part thy));

(*for tests: the propositions of the entries of a theory*)
fun theory_propositions thy = map (#2 o #1) (theory_entries thy);

(*the declaration of this name that the theory has recorded*)
fun declaration_of thy name = Symtab.lookup (#declared (Static.get thy)) name;

(*the equations of the declaration of this name; none for a forward-acting rule and for one added
  to the selector Simpset*)
fun equations_of thy name =
  (case declaration_of thy name of SOME (Equations e) => SOME e | _ => NONE);

(*the recorded declarations whose equations have the left sides of some of them headed by a
  constant of cs, each with its name*)
fun declarations_meeting thy cs =
  let val {by_head, ...} = Static.get thy in
    fold (fn c => fold (Library.insert (op =)) (Symtab.lookup_list by_head c)) cs []
    |> map (fn name => (name, the (equations_of thy name)))
  end;

(*the entries of the theory whose structure terms have one of the constants cs, each with its
  key and its proposition*)
fun entries_with thy cs =
  let val {entries, by_constant, ...} = Static.get thy in
    fold (fn c => fn found =>
        Termtab.merge (K true) (found, the_default Termtab.empty (Symtab.lookup by_constant c)))
      cs Termtab.empty
    |> (fn found => Termtab.fold (fn (prop, key) =>
        (case Termtab.lookup (entries_of entries key) prop of
          SOME (s, _) => cons ((key, prop), s)
        | NONE => I)) found [])
  end;

(*for tests: the indexes of completion are what a scan of the table and of the declarations
  gives, and entries_with and declarations_meeting answer as that scan does; the index within
  each key is exact (Key_Entries.index_agrees); forward_acting names the rules recorded*)
fun index_agrees thy =
  let
    val {by_constant, declared, by_head, forward_acting, ...} = Static.get thy;
    val entries = theory_entries thy;
    val eq_place = eq_pair (op =) (op aconv);
    val indexed =
      Symtab.fold (fn (c, props) => Termtab.fold (fn (prop, key) => cons (c, (key, prop))) props)
        by_constant [];
    val scanned = maps (fn (place, s) => map (rpair place) (entry_constants thy s)) entries;
    fun scan c = map_filter (fn (c', place) => if c' = c then SOME place else NONE) scanned;
    val equations = map_filter (fn (name, Equations e) => SOME (name, e) | _ => NONE)
      (Symtab.dest declared);
    fun meeting c =
      fold (fn (name, e) => member (op =) (declaration_heads e) c ? cons name) equations [];
    val heads = maps (declaration_heads o #2) equations;
  in
    Symtab.forall (Key_Entries.index_agrees eq_with_sources o #2) (theory_part thy) andalso
    eq_set (eq_pair (op =) eq_place) (indexed, scanned) andalso
    forall (fn (c, _) => eq_set eq_place (map #1 (entries_with thy [c]), scan c)) scanned andalso
    forall (fn c => eq_set (op =) (map #1 (declarations_meeting thy [c]), meeting c))
      (Symtab.keys by_head @ heads) andalso
    eq_set (op =)
      (Symtab.keys forward_acting,
       map_filter (fn (name, Forward_Acting _) => SOME name | _ => NONE) (Symtab.dest declared))
  end;

(*the declaration recorded with its equations.  In the theory it is completed against at once, so it
  is not pending*)
fun record_declaration declaration equations thy =
  let
    val name = declaration_name declaration;
    val (instance, in_body) =
      (case declaration of
        Concept_Definition _ => (false, false)
      | Instance _ => (true, in_body thy declaration));
    val rewrites' =
      map (fn {equation, conditions, taken_apart} =>
        {equation = Thm.trim_context equation, conditions = conditions,
         taken_apart = taken_apart}) equations;
  in
    thy |> Static.map (fn {entries, by_constant, declared, by_head, forward_acting, pending,
        joined, work} =>
      {entries = entries, by_constant = by_constant,
       declared =
         Symtab.update (name,
           Equations {instance = instance, in_body = in_body, rewrites = rewrites'}) declared,
       by_head =
         fold (fn c => Symtab.map_default (c, []) (Library.insert (op =) name))
           (map left_head rewrites') by_head,
       forward_acting = forward_acting, pending = pending, joined = joined, work = work})
  end;

(*the forward-acting rule recorded (32.2), so that a traversal sees it (has_forward_acting_rules);
  in the theory it is completed against at once (complete_rule), so it is not pending*)
fun record_forward_acting rule =
  let val name = rule_declaration_name rule in
    Static.map (fn {entries, by_constant, declared, by_head, forward_acting, pending, joined,
        work} =>
      {entries = entries, by_constant = by_constant,
       declared = Symtab.update (name, Forward_Acting rule) declared, by_head = by_head,
       forward_acting = Symtab.insert_set name forward_acting, pending = pending,
       joined = joined, work = work})
  end;

(*a rule added to the selector Simpset, given with its name and its left sides, recorded; in the
  theory it is completed against at once (add_selector_rule), so it is not pending*)
fun record_selector_rule (name, lefts) =
  Static.map (fn {entries, by_constant, declared, by_head, forward_acting, pending, joined,
      work} =>
    {entries = entries, by_constant = by_constant,
     declared = Symtab.update (name, Selector_Rule lefts) declared, by_head = by_head,
     forward_acting = forward_acting, pending = pending, joined = joined, work = work});

(*the recorded rules of the selector Simpset, each with its name and its left sides*)
fun recorded_selector_rules thy =
  Symtab.fold (fn (name, Selector_Rule lefts) => cons (name, lefts) | _ => I)
    (#declared (Static.get thy)) [];

(*the recorded forward-acting rules, of both kinds*)
fun recorded_rules thy =
  Symtab.fold (fn (_, Forward_Acting rule) => cons rule | _ => I) (#declared (Static.get thy)) [];

(*for tests: the recorded forward-use rules, by their propositions*)
fun forward_use_rules thy =
  map_filter (fn Forward_Use_Rule L => SOME L | _ => NONE) (recorded_rules thy);

(*whether the theory records a forward-acting rule: a traversal asks this once (31.4)*)
fun has_forward_acting_rules thy = not (Symtab.is_empty (#forward_acting (Static.get thy)));

(*the recorded introduction rules about an arbitrary structure and entailments that the user
  registers (Arbitrary_Rule), the two kinds that complete levels, by their propositions*)
fun recorded_arbitrary_rules thy =
  map_filter (fn Arbitrary_Rule L => SOME L | _ => NONE) (recorded_rules thy);

(*Whether an entry of the proposition prop with the sources srcs is there only by the rules of
  the two kinds whose propositions are rules, the one test of the rule at the put (4.0 of
  block_deletion_plan.md; 25 and 32.7 of CONCEPT_DESIGN_B_REASONING.md): it has a source, and
  none outlives these rules.  Such a source is Rule p with p among rules, or Completion q where
  the entry of q in the theory is again there only so: a completion of their entries goes with
  them (31.6), as far as unregister_theory reaches.  A q that the theory does not have stays, as
  there; one met again on the way ends a cycle.  q is looked up as known_in does, once every
  other source is such a rule*)
fun only_by_rules thy rules prop srcs =
  let
    fun of_rules (Rule p) = member (op aconv) rules p
      | of_rules (Completion _) = true
      | of_rules Given = false;
    fun only visited srcs' =
      not (null srcs') andalso forall of_rules srcs' andalso
      forall (fn Completion q => completed visited q | _ => true) srcs'
    and completed visited q =
      Termtab.defined visited q orelse
      (case prop_structure q of
        SOME t => only (Termtab.insert_set q visited) (theory_sources thy (key_of t, q))
      | NONE => false);
  in not (null rules) andalso only (Termtab.make_set [prop]) srcs end;

(*whether every entry of the theory is completed against the declaration of this name*)
fun completed_in thy name =
  let val {declared, pending, ...} = Static.get thy
  in Symtab.defined declared name andalso not (Symtab.defined pending name) end;

(*what the beginning of a theory completes for: the pending declarations by their names, and
  where its merge joined entries that are not one object*)
fun merge_state thy =
  let val {pending, joined, ...} = Static.get thy in
    {pending = pending,
     joined =
       Symtab.fold (fn (key, props) => Termtab.fold_rev (fn (prop, ()) => cons (key, prop)) props)
         joined []}
  end;

(*every entry is now completed against every declaration*)
val merge_done =
  Static.map (fn {entries, by_constant, declared, by_head, forward_acting, work, ...} =>
    {entries = entries, by_constant = by_constant, declared = declared, by_head = by_head,
     forward_acting = forward_acting, pending = Symtab.empty, joined = Symtab.empty,
     work = work});

(*the work that the limit has stopped at declarations of the theory*)
val theory_work = #work o Static.get;

(*for tests: the pieces of the work, each by its identity with its names, its size and the rules
  that it withholds; the pieces begun*)
fun stored_work thy =
  let val {pieces, begun, ...} = theory_work thy in
    {pieces =
       Piece_Ids.fold_rev (fn ((kind, key), {step, size, names}) =>
           cons
            {kind = kind, key = key, names = Termset.dest names, size = size,
             held = (case step of Apply_Rules (_, held, ()) => held | _ => [])})
         pieces [],
     begun = Piece_Ids.keys begun}
  end;

(*A concept fact is filed: the row of its form, then, where written is given and is
  another proposition, the row of the fact as it came in.  So a fact as it came in is newer
  than its form, and a form that is filed again never comes before it.  A row that serves the
  call stays as it is.  stated: whether the fact is stated (rows).  A stated fact looks at its
  own row alone, so a fact given first and stated later arrives anew; a fact given is not filed
  where either row serves the call.  The latter only spares rows: what is offered is decided by
  context_facts, which leaves out a row given whose key has a usable stated row*)
fun add_context_fact {stated} mask fact written ctxt =
  let
    val form = Form.thm_of fact;
    fun file key th ctxt' =
      let
        val {facts, by_concept, next} = Context_Facts.get ctxt';
        val rows = the_default no_rows (Term2tab.lookup facts key);
        val there = row_of stated rows;
        fun serves row = is_some (Option.mapPartial (serving ctxt' mask) row);
        fun put by_concept' next' =
          Context_Facts.put
           {facts = Term2tab.update (key, put_row stated (add_masked (mask, th) there) rows) facts,
            by_concept = by_concept', next = next'}
            ctxt';
      in
        if serves there orelse not stated andalso serves (#stated rows) then ctxt'
        else if is_some there then put by_concept next
        else
          put
            (Symtab.cons_list (Form.concept (Form.conclusion fact), (next, (stated, key)))
              by_concept)
            (next + 1)
      end;
    val F = entry_prop fact;
  in
    ctxt |> file (F, F) form
    |> (case written of
        SOME th =>
          let val W = canonical (Thm.prop_of th)
          in if W aconv F then I else file (F, W) th end
      | NONE => I)
  end;

(*Whether the proposition is new to the table, and whether the entry is added: neither the
  static part covers it nor an entry of the context serves the call; new implies added.
  Nothing is written where the static part has the entry with a mark at least as strong: the
  contextual part stays small.  But outside a proof, where arbitrary gives the propositions of
  the rules of the two kinds, the static part covers a put only through a source that stays and
  whose own row has a mark at least as strong as the put's: of the sources of such rows, not
  all go with those rules, following completions (only_by_rules).  A deletion of such a rule
  would else leave the context without the entry, or with a weaker mark (4.0 of
  block_deletion_plan.md; 32.7 of CONCEPT_DESIGN_B_REASONING.md).  So on a level of a block and
  in the context of a statement; none at the level of a theory, whose context is dropped.  Such
  an entry is then written, not new.  Where an entry serves the call, a masked registration
  only gives it its mark.  The concept facts of the context get the fact either way; so does
  the row of the source of the call beside the contextual part (Contextual_Sources), where the
  call has a source, outside a proof*)
fun add_contextual_one arbitrary source (r: registration) ctxt0 =
  let
    val (key, prop) = place r;
    val e = entry_of own_note r;
    (*a masked call runs where a premise of the simplifier is in force (destruct_facts)*)
    val in_proof = is_some (#mask r) orelse Variable.is_body ctxt0;
    val ctxt =
      ctxt0
      |> add_context_fact {stated = false} (#mask r) (#fact r) NONE
      |> (case source of
          SOME src =>
            if in_proof then I
            else
              Contextual_Sources.map
                (insert_by no_theory_entries join_with_sources (key, prop) (e, One src))
        | NONE => I);
    val thy = Proof_Context.theory_of ctxt;
    val static = Termtab.lookup (entries_of (theory_part thy) key) prop;
    val tab = Contextual.get ctxt;
    fun by_rules srcs =
      not in_proof andalso has_forward_acting_rules thy andalso
      (case arbitrary of
        SOME rules => only_by_rules thy (rules ()) prop srcs
      | NONE => false);
    fun as_strong (s: stored) = stronger (#safety s, #safety r) = #safety s;
    val covered =
      (case static of
        SOME (s, srcs) =>
          as_strong s andalso
          not (by_rules (map #1 (filter (as_strong o #2) (source_rows (s, srcs)))))
      | NONE => false);
    val served =
      (case Termtab.lookup (entries_of tab key) prop of
        SOME s => is_some (serving ctxt (#mask r) (#rules s))
      | NONE => false);
  in
    if covered then ({new = false, added = false}, ctxt)
    else
      ({new = is_none static andalso not served, added = not served},
       Contextual.put
        (if served andalso is_some (#mask r)
         then Symtab.map_entry key (Key_Entries.map_entry prop (with_mark (#safety r))) tab
         else insert (key, prop) e tab) ctxt)
  end;

(*add_contextual_one, and for a registration that is not masked, the same of the simplified
  shape of its fact (simplified_shape_of), without a name, in the context as the first has left
  it, where the fact has one; what is told is of the first.  A fact handed later at the shape's
  place is not new, as one at a completed entry (32.4)*)
fun add_contextual arbitrary source (r: registration) ctxt0 =
  let val (result, ctxt) = add_contextual_one arbitrary source r ctxt0 in
    if is_some (#mask r) then (result, ctxt)
    else
      (case
        simplified_shape_of (Proof_Context.theory_of ctxt) (Lazy.value ctxt)
          (Form.thm_of (#fact r))
       of
        SOME th' =>
          (result,
           #2 (add_contextual_one arbitrary source
            {fact = Form.formed ctxt th', user = #user r, safety = #safety r, mask = #mask r,
             pos = #pos r, name = Thm_Name.empty, base = #base r} ctxt)
           |> Context.proof_map (note_shape (Form.thm_of (#fact r), th')))
      | NONE => (result, ctxt))
  end;

(*whether the table has an entry at this place that serves a call with the mask: where
  add_contextual finds a registration there not new*)
fun in_table ctxt mask (key, prop) =
  is_some (theory_entry (Proof_Context.theory_of ctxt) (key, prop)) orelse
  (case Termtab.lookup (entries_of (Contextual.get ctxt) key) prop of
    SOME s => is_some (serving ctxt mask (#rules s))
  | NONE => false);

(*the canonical proposition of the simplified shape of the entry whose canonical proposition is
  prop, where the record of Simplified_Shapes has one that stands in the table at its key*)
fun simplified_shape ctxt prop =
  Termtab.lookup (Simplified_Shapes.get (Context.Proof ctxt)) prop
  |> Option.mapPartial (Option.filter (fn shape => in_table ctxt NONE (name_key shape, shape)));

(*the contextual part as a whole: a fact that the limit has cut is taken apart again on what
  its context had before (4A.5 of the plan of defining contexts)*)
val contextual_part = Contextual.get;
val put_contextual_part = Contextual.put;

(*The rows of new, a contextual part or the sources kept beside one, that are not those of
  old: what work on old wrote.  An unchanged row among them, where its object was copied,
  changes nothing: merge_entries and merge_context_rows add no theorem again, and
  join_with_sources joins what one source has put twice*)
fun changed_rows old new =
  Symtab.fold (fn (key, es) => Termtab.fold (fn (prop, e) =>
    (case Termtab.lookup (entries_of old key) prop of
      SOME e' => if pointer_eq (e, e') then I else cons ((key, prop), e)
    | NONE => cons ((key, prop), e))) (Key_Entries.table es)) new [];

(*rows that work done elsewhere wrote, merged into a contextual part*)
val merge_rows = fold (fn (place, e) => insert_by no_contextual_entries merge_entries place e);

(*such rows of sources, joined into the sources kept beside a contextual part*)
val join_source_rows =
  fold (fn (place, e) => insert_by no_theory_entries join_with_sources place e);

(*the concept facts of a context as a whole, and what work wrote into them*)
val context_facts_part = Context_Facts.get;
val put_context_facts_part = Context_Facts.put;

fun changed_context_facts ({facts = facts0, next = next0, ...}: context_facts)
    ({facts, by_concept, ...}: context_facts) : context_rows =
  {facts =
    Term2tab.fold (fn (key, m) =>
      (case Term2tab.lookup facts0 key of
        SOME m' => if pointer_eq (m, m') then I else cons (key, m)
      | NONE => cons (key, m))) facts [],
   arrivals =
    Symtab.fold (fn (C, entries) =>
      fold (fn (n, key) => n >= next0 ? cons (n, (C, key))) entries) by_concept []
    |> sort (int_ord o apply2 #1) |> map #2};

(*such rows merged: a theorem that a row has, hypotheses included, is not added again; the
  rows new to the facts come in under their concepts in their order of arrival, as a run that
  does the work itself has them*)
fun merge_context_rows ({facts = changed, arrivals}: context_rows)
    ({facts, by_concept, next}: context_facts) : context_facts =
  let
    fun merge (SOME (Masked alts), SOME (Masked alts')) =
          SOME (Masked (append_masked Thm.eq_thm (alts, alts')))
      | merge (m as SOME (Unmasked _), _) = m
      | merge (m, NONE) = m
      | merge (_, m) = m;
    fun merged (key, r: rows) tab =
      Term2tab.update (key,
        (case Term2tab.lookup tab key of
          SOME (r': rows) =>
            {stated = merge (#stated r', #stated r), derived = merge (#derived r', #derived r)}
        | NONE => r)) tab;
    fun there (stated, key) =
      (case Term2tab.lookup facts key of SOME r => is_some (row_of stated r) | NONE => false);
    val (by_concept', next') =
      fold (fn (C, row) => fn (tab, n) =>
          if there row then (tab, n) else (Symtab.cons_list (C, (n, row)) tab, n + 1))
        arrivals (by_concept, next);
  in {facts = fold merged changed facts, by_concept = by_concept', next = next'} end;

(*the sources kept beside the contextual part as a whole: a snapshot of the contextual part
  keeps them beside it (Capped)*)
val contextual_sources = Contextual_Sources.get;
val put_contextual_sources = Contextual_Sources.put;
val map_contextual_sources = Contextual_Sources.map;

(*The rows of the rules whose propositions are rules leave the sources kept beside a contextual
  part, or beside a snapshot of one (forget_entries).  A place left with rows has what they
  put, joined as write_theory joins them; a place left without a row leaves.  It gives the
  places left without a row, each with the concept of its entry, the places left with rows,
  each with their join, and the table*)
fun drop_rule_rows rules tab =
  let
    fun deleted (Rule p, _) = member (op aconv) rules p
      | deleted _ = false;
    (*each place with a row of the rules: the concept of its entry, and the rows that stay*)
    val losing =
      Symtab.fold (fn (key, es) => Termtab.fold (fn (prop, e as (s: stored, _)) =>
        let val rows = source_rows e in
          if exists deleted rows then cons ((key, prop), (#concept s, filter_out deleted rows))
          else I
        end) (Key_Entries.table es)) tab [];
    val (left, staying) = List.partition (null o #2 o #2) losing;
    val kept =
      staying |> map (fn (place, (_, rows)) =>
        (place, foldl1 join_with_sources (map (fn (source, e) => (e, One source)) rows)));
    fun leave ((key, prop), _) = Symtab.map_entry key (Key_Entries.delete_safe prop);
  in
    (map (fn (place, (C, _)) => (place, C)) left, kept,
     tab |> fold leave left
     |> fold (fn ((key, prop), e) => Symtab.map_entry key (Key_Entries.update (prop, e))) kept)
  end;

(*a contextual part, of a level or of a snapshot, after drop_rule_rows on its sources: the
  places left without a row leave it, and an entry left with rows is what their join puts*)
fun drop_rule_entries (left, kept) entries =
  entries
  |> fold (fn ((key, prop), _) => Symtab.map_entry key (Key_Entries.delete_safe prop)) left
  |> fold (fn ((key, prop), (s, _)) => Symtab.map_entry key (Key_Entries.map_entry prop (K s)))
    kept;

(*At a deletion on a level (level_deletion), as unregister_theory at one in the theory: the rows
  of the rules whose propositions are rules leave the sources kept beside the contextual part,
  and the contextual part follows them (drop_rule_rows).  A place left without a row leaves the
  contextual part, and its entry leaves the concept facts of the context, also where the theory
  covers it (32.7 of CONCEPT_DESIGN_B_REASONING.md).  It gives none where the level has no row of
  the rules, else the places left without a row*)
fun unregister_contextual rules ctxt =
  let val (left, kept, sources) = drop_rule_rows rules (Contextual_Sources.get ctxt) in
    if null left andalso null kept then NONE
    else
      let
        (*the row of the entry F of the concept C that add_contextual filed, (F, F) as derived*)
        fun forget_fact ((_, F), C) ({facts, by_concept, next}: context_facts)
            : context_facts =
          (case Term2tab.lookup facts (F, F) of
            SOME {stated, derived = SOME _} =>
              {facts =
                if is_some stated
                then Term2tab.update ((F, F), {stated = stated, derived = NONE}) facts
                else Term2tab.delete (F, F) facts,
               by_concept =
                 Symtab.map_entry C
                   (filter_out (fn (_, (stated', (F', W))) =>
                     not stated' andalso F' aconv F andalso W aconv F))
                   by_concept,
               next = next}
          | _ => {facts = facts, by_concept = by_concept, next = next});
      in
        SOME
         (map #1 left,
          ctxt
          |> Contextual_Sources.put sources
          |> Contextual.map (drop_rule_entries (left, kept))
          |> Context_Facts.map (fold forget_fact left))
      end
  end;

(*those of the contextual entries es that select accepts; an entry that premises of the
  simplifier gave has the first of their theorems that holds now, and is left out where none
  does*)
fun now ctxt select (es: stored Termtab.table) =
  Termtab.fold (fn (prop, s: stored) =>
    if not (select prop) then Termtab.delete prop
    else
      (case #rules s of
        Unmasked _ => I
      | Masked alts =>
          (case find_first (fn (_, mask) => mask ctxt) alts of
            SOME alt =>
              Termtab.update (prop,
                {concept = #concept s, rules = Masked [alt], user = #user s,
                 safety = #safety s, pos = #pos s, name = #name s, depth = #depth s,
                 through_body = #through_body s})
          | NONE => Termtab.delete prop))) es es;

(*what a read of a key takes: all of it; the candidates of a structure term
  (Key_Entries.candidates); those of a query whose variables stand for any term
  (Key_Entries.candidates_unifying)*)
datatype read = Whole | Of_Term of term | Of_Query of term;

fun read_table read select es =
  (case read of
    Whole => Key_Entries.table es
  | Of_Term t => Key_Entries.candidates select t es
  | Of_Query q => Key_Entries.candidates_unifying select q es);

fun read_ordered read es =
  (case read of
    Whole => Key_Entries.ordered NONE es
  | Of_Term t => Key_Entries.ordered (SOME t) es
  | Of_Query q => Key_Entries.ordered_unifying q es);

(*the contextual entries under key that read and select give, as now gives them, each joined
  with the entry of the theory for its proposition where there is one.  Now and the join can
  change the theorem of an entry, so this part is sorted at each read, not kept in order*)
fun contextual_entries ctxt select read key =
  let
    val es = contextual_key_entries ctxt key;
    val of_theory = Key_Entries.table (theory_key_entries (Proof_Context.theory_of ctxt) key);
    val read_entries = read_table read select es;
  in
    now ctxt select read_entries
    |> Termtab.map (fn prop => fn s' =>
        (case Termtab.lookup of_theory prop of SOME (s, _) => join_entries (s, s') | NONE => s'))
  end;

(*those under key whose propositions select accepts and that read gives, those of the context
  as contextual_entries gives them; in no order*)
fun entries_at ctxt select read key =
  let
    val es = theory_key_entries (Proof_Context.theory_of ctxt) key;
    val of_theory = read_table read select es;
    val contextual = contextual_entries ctxt select read key;
  in
    Termtab.fold (fn (prop, (s, _)) =>
        (select prop andalso not (Termtab.defined contextual prop)) ? cons s)
      of_theory (Termtab.fold (cons o #2) contextual [])
    |> map (handed_out ctxt)
  end;

(*those under key that read gives and keep accepts, in the order of their theorems, one by one:
  the part of the theory in the order of its key (read_ordered), merged with the few of the
  context, sorted.  The two parts never tie: entries of distinct propositions have theorems of
  distinct propositions*)
fun ordered_entries_at ctxt keep read key : entry Seq.seq =
  let
    val contextual = contextual_entries ctxt (K true) read key;
    val rule_ord = Thm.thm_ord o apply2 first_rule;
  in
    read_ordered read (theory_key_entries (Proof_Context.theory_of ctxt) key)
    |> Seq.map_filter (fn (prop, (s, _)) =>
        if Termtab.defined contextual prop then NONE else SOME s)
    |> (fn xq =>
        merge_ordered rule_ord xq
          (list_seq (sort rule_ord (Termtab.fold (cons o #2) contextual []))))
    |> Seq.filter keep |> Seq.map (handed_out ctxt)
  end;

fun goal_structure ctxt goal = #3 (the (dest_fact (Proof_Context.theory_of ctxt) goal));

(*those under the key of the goal, in the order of their theorems*)
fun entries_for ctxt goal =
  let val t = goal_structure ctxt goal
  in Seq.list_of (ordered_entries_at ctxt (K true) Whole (key_of t)) end;

fun goal_entry_seq keep ctxt goal =
  let val t = goal_structure ctxt goal in ordered_entries_at ctxt keep (Of_Term t) (key_of t) end;

val candidate_entry_seq = goal_entry_seq (K true);
val unclosed_candidate_entry_seq = goal_entry_seq (not o closed);

(*the structure term of the goal and its structure query, the schematic variables of the goal
  fixed, so that they meet only variables of entries*)
fun structure_of_goal ctxt goal =
  let
    val t = goal_structure ctxt goal;
    val fixed =
      if Term.maxidx_of_term t = ~1 then t else #fix (Concept_Type.fix_schematics ctxt [t]) t;
  in (t, structure_query (Proof_Context.theory_of ctxt) fixed) end;

fun structure_entry_seq ctxt goal =
  let val (t, q) = structure_of_goal ctxt goal
  in ordered_entries_at ctxt (K true) (Of_Query q) (key_of t) end;

fun structure_beyond ctxt goal =
  let
    val (t, q) = structure_of_goal ctxt goal;
    val key = key_of t;
  in
    Key_Entries.beyond q t (theory_key_entries (Proof_Context.theory_of ctxt) key) orelse
    Key_Entries.beyond q t (contextual_key_entries ctxt key)
  end;

(*Where the structure term has a variable at its head, its instances have every key: the keys in
  the order of their names.  Each key in the order of its theorems*)
fun theory_entries_for thy pattern =
  let
    val ctxt = Proof_Context.init_global thy;
    fun entries_at_key key = Seq.list_of (ordered_entries_at ctxt (K true) Whole key);
    val t = goal_structure ctxt pattern;
  in
    if is_Var (Term.head_of t)
    then
      Symtab.keys (theory_part thy) |> filter_out no_structure_key |> sort_strings
      |> maps entries_at_key
    else entries_at_key (key_of t)
  end;

(*those without premises under the key of the structure term t, in no order*)
fun entries_without_premises ctxt t =
  entries_at ctxt Logic.no_prems (Of_Term t) (key_of t);
fun entries_without_premises_in_full ctxt t =
  entries_at ctxt Logic.no_prems Whole (key_of t);


(* introduction rules about an arbitrary structure *)

(*The rules of the user whose conclusion is a concept fact D ?S on a bare structure variable
  (3.1 and 3.3 of CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md), declared in a theory: entries of
  the part of the theory under arbitrary_structure_key, each in its form, with the declaration
  as its source.  They are written, and written back, with no completion: a bare structure
  variable has no constant for the left side of an equation (completions).  Nor is the theorem
  taken apart*)

(*all of them, of the theory and of the context, in the order of their theorems*)
fun arbitrary_structure_rules ctxt =
  Seq.list_of (ordered_entries_at ctxt (K true) Whole arbitrary_structure_key);
(*their rows that only activation reads, under the name of a concept or a relation's predicate,
  each with the proposition of its rule (its source), which tells the rules apart (31.4).  These
  rules are of the theory alone*)
fun activation_rules ctxt name =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun rule_row (Rule p, entry) =
          let val rule = Thm.transfer thy (first_rule entry) in
            cons {rule = rule, source = p,
              key = (the (AList.lookup (op =) (Thm.get_tags rule) loop_key_tag), 0)}
          end
      | rule_row _ = I;
  in Termtab.fold (fold rule_row o source_rows o #2)
      (entries_of (theory_part thy) (activation_key name)) []
  end;
fun has_activation_rules thy name =
  not (Termtab.is_empty (entries_of (theory_part thy) (activation_key name)));

(*the rule of such a row, with its name, as the search has it: its entry under
  arbitrary_structure_key; an entailment has none there, and is its own row*)
fun rule_of_row ctxt {rule, source, key = _: string * int} =
  let
    val rules = entries_of (theory_part (Proof_Context.theory_of ctxt)) arbitrary_structure_key;
    fun of_source (_, entry as (s, _)) =
      if AList.defined eq_source (source_rows entry) (Rule source) then SOME (handed_out ctxt s)
      else NONE;
  in
    (case Termtab.get_first of_source rules of
      SOME ({rule = th, name, ...}: entry) => {thm = th, name = name}
    | NONE => {thm = rule, name = Concept_Package.name_hint rule})
  end;

(*the names under which rows that only activation reads are filed*)
fun activation_names thy =
  Symtab.fold (fn (key, _) => fn names =>
      (case try (unprefix "?act ") key of SOME name => name :: names | NONE => names))
    (theory_part thy) [];

(*The rule th, in the form fact, declared at pos with the mark safety, unless it is an
  entailment, which the search reads from Concept_Package (30, 31.6); and its rows that only
  activation reads, each (name, facing) of arbitrary_structure_shape: the form with the premise
  facing a fact of name moved first, or O ?S ==> the form for the owner concept O (31.3, 31.6),
  keeping the rule's name hint for the loop message (26)*)
fun add_arbitrary_structure_rule entailment safety pos th fact rows thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val form_th = Form.thm_of fact;
    val S = #3 (the (dest_fact thy (Thm.concl_of form_th)));
    fun row_thm (_, SOME i) = Drule.rearrange_prems [i] form_th
      | row_thm (owner, NONE) =
          Thm.implies_intr
            (Thm.cterm_of ctxt (HOLogic.mk_Trueprop (Concept_Type.holds owner S))) form_th;
    val source = rule_prop th;
    fun row key fact' =
      row_at (key, entry_prop fact') (Rule source) own_note
        {fact = fact', user = true, safety = safety, mask = NONE, pos = pos,
         name = Concept_Package.name_hint th, base = false};
  in
    write_theory (K
      ((if entailment then [] else [row arbitrary_structure_key fact]) @
        map (fn r =>
          row (activation_key (#1 r))
            (Form.formed ctxt
              (row_thm r |> Concept_Package.save_hint th
                |> Thm.tag_rule (loop_key_tag, loop_key (#1 r) source)))) rows,
       [])) thy
  end;

end;

(*for tests: the depth of the entry of the theory with this proposition, and whether it has
  passed through an instance in a concept*)
fun entry_note thy prop =
  get_first (fn ((_, prop'), s: stored) =>
      if prop aconv prop' then SOME (#depth s, #through_body s) else NONE)
    (theory_entries thy);

(*for tests: how many theorems each entry with masks of the contextual part holds*)
fun masked_theorem_counts ctxt =
  table_entries (contextual_part ctxt) |> map_filter (fn (_, s: stored) =>
    (case #rules s of Masked alts => SOME (length alts) | Unmasked _ => NONE));

(*for tests: the index within each key of the contextual part is exact*)
fun context_index_agrees ctxt =
  Symtab.forall (Key_Entries.index_agrees eq_stored o #2) (contextual_part ctxt);

(*for tests: the propositions of the entries of the contextual part, and the keys of the rows of
  the concept facts of the context, each with whether it is the row of a stated fact*)
fun contextual_contents ctxt =
  {entries = map (#2 o #1) (table_entries (contextual_part ctxt)),
   facts =
    Term2tab.fold (fn (key, {stated, derived}: rows) =>
        (is_some stated ? cons (true, key)) #> (is_some derived ? cons (false, key)))
      (#facts (context_facts_part ctxt)) []};



(** matching a rule against a goal **)

(*discharged: of each premise that a fact in hand has given and that is no longer among premises
  (Concept_Search), the entry of that fact, and the steps from the fact to the premise
  (Concept_Package.by_steps)*)
type matched =
 {premises: term list, rule: thm lazy, concept_distance: int lazy,
  discharged: (entry * Concept_Package.step list) list};

fun fresh_index maxidx =
  let val i = serial () in if i > maxidx then i else fresh_index maxidx end;

(*whether a concept gives another on one structure, itself included: entails by the entailments
  of the definitions, for the activation list and for an entailment that the user registers
  (30); entails_in_search as the search reads them*)
fun entails thy C D = C = D orelse is_some (Concept_Package.entailment thy C D);
fun entails_in_search thy C D =
  C = D orelse is_some (Concept_Package.entailment_in_search thy C D);

(*whether another of the facts, each a concept and its structure term, gives C t: one on t whose
  concept entails C by the definitions*)
fun given_by_another thy facts (C, t) =
  facts |> exists (fn (D, u) => u aconv t andalso D <> C andalso entails thy D C);

(*for the marks of a declaration; what the search reads is Concept_Package.given_in_search*)
val gives_along_parent_edges = Concept_Package.gives_along_parent_edges;

(*The concept distance of a rule of the concept N, where the entailment as the search reads it
  says distance (5.2 of the search plan): the layers from N to the concept C of the goal, or to
  a concept that the term of the goal presupposes of itself and that gives C, where these are
  fewer.  presupposed: these concepts*)
fun concept_distance thy N presupposed distance =
  let
    fun layers P =
      if P = N then 0
      else
        (case Concept_Package.entailment_in_search thy N P of
          SOME {distance = d, ...} => d
        | NONE => distance);
  in fold (fn P => fn d => Int.min (layers P, d)) presupposed distance end;

(*a theorem under a certified instantiation, and under a matcher, in beta-eta normal form*)
fun instance_at cinst th =
  th
  |> Thm.instantiate cinst
  |> Conv.fconv_rule Drule.beta_eta_conversion;

fun instance_of ctxt env =
  instance_at (Concept_Type.certify ctxt (Concept_Type.instantiation env));

(*v = u of v == u, its schematic variables as they are, which RS would rename*)
fun obj_eq eq =
  let val (v, u) = Thm.dest_equals (Thm.cprop_of eq) in
    Thm.implies_elim
      (Thm.instantiate' [SOME (Thm.ctyp_of_cterm v)] [SOME v, SOME u] @{thm meta_eq_to_obj_eq}) eq
  end;

(*ct == t, where ct and t differ only at places where an equation l == r of eqs has ct's l and
  t's r: by congruence on the applications above those places*)
fun congruent eqs t ct =
  if Thm.term_of ct aconv t then Thm.reflexive ct
  else
    (case
      find_first (fn eq =>
        Thm.lhs_of eq aconvc ct andalso Thm.term_of (Thm.rhs_of eq) aconv t) eqs
     of
      SOME eq => eq
    | NONE =>
        let val (f, u) = Term.dest_comb t
        in Conv.combination_conv (congruent eqs f) (congruent eqs u) ct end);

(*What a rule makes of a goal.  Literal: its structure term matches that of the goal literally.
  Structure: it matches at the structure positions of the goal literally and some value
  arguments do not (CONCEPT_SKELETON_MATCHING_PLAN.md 2.1).  The first premises of matched, one
  for each of those, are the argument equations, goal's argument = rule's argument, which a call
  closes at the match or else takes no step of the rule; the theorem gives the goal as it is
  written.  forms: for each equation, in their order, the equation closed where comparison 1 or
  2 closed it in the goal's simplified writing or comparison 2 in its writing.  Not_Literal: the
  concept of the rule gives that of the goal, and its structure term matches the goal's neither
  literally nor, where in_form is given, at the structure positions.  Unmatched: none of these*)
datatype match =
    Literal of matched
  | Structure of {matched: matched, forms: thm option list}
  | Not_Literal
  | Unmatched;

(*A rule ... ==> N s on a goal C t, N being C or entailing it as the search reads entailments:
  s is matched against t as written (3 of the search plan).  Where that fails and in_form is
  given, s against t at the structure positions of t as written (match_structure), then each
  value argument v of t in turn, the values found before in place, against the term u at its
  position in s (2.2, 11.4 of the plan): literally (comparison 1); else where the form of u at
  those values, which in_form entry gives where it differs from u, matches v, no schematic
  variable of the goal getting another value (comparison 2); else, where goal_side entry gives
  v == v', the simplified writing of v, the two compared again with v'.  Of a pair that
  comparison 2 or one with v' closes the argument equation v = u is closed; of any other, its
  equation is v = u, or v' = u where there is v', for the third comparison; where may_close
  refuses one, the rule does not match.  An equation is at the values of all.  The variables
  of the rule that the open equations alone have stay.  The schematic variables of the goal
  stay.  Those of the rule have index 0; the ones that the match leaves get an index that no
  other call gives.  The goal is given once for all entries tried on it: what the distance reads
  of it is computed at most once.  trace: whether a rule that does not apply literally says
  why, which the caller decides*)
fun match_entry ctxt {trace, in_form, goal_side, may_close} goal =
  let
    val thy = Proof_Context.theory_of ctxt;
    val (C, _, t) = the (dest_fact thy goal);
    val presupposed =
      Lazy.lazy (fn () =>
        Concept_Package.presupposed thy t
        |> maps (fn fact => Concept_Package.given_in_search thy fact t)
        |> filter (fn P => entails_in_search thy P C));
  in
    fn entry as ({concept = N, rule, pos, ...}: entry) =>
      let
        val i = fresh_index (Term.maxidx_of_term goal);
        val shift = Logic.incr_indexes ([], i);
        val (_, _, s) = the (dest_fact thy (shift (Thm.concl_of rule)));

        (*under trace, a rule of a concept that gives that of the goal says why it does not
          apply; a rule of another concept is passed over in silence*)
        fun say reason =
          if trace then
            tracing ("concept_fact: the rule " ^ Thm.string_of_thm ctxt rule ^ Position.here pos ^
              " does not apply to " ^ Syntax.string_of_term ctxt goal ^ ": " ^ reason)
          else ();

        (*the instance of the rule under a matcher of s, in beta-eta normal form like the goal and
          the premises handed back*)
        fun instance env = instance_of ctxt env (Thm.incr_indexes i rule);
        fun at env =
          Envir.beta_eta_contract o Term_Subst.instantiate (Concept_Type.instantiation env);
        fun instantiated env = at env o shift;
      in
        (case
          if N = C then SOME NONE
          else Option.map SOME (Concept_Package.entailment_in_search thy N C)
         of
          NONE => Unmatched
        | SOME up =>
            let
              (*N u ==> C u*)
              fun entail th =
                (case up of SOME {entailment, ...} => th RS Lazy.force entailment | NONE => th);
              fun result premises derive =
                if exists (fn prem => prem aconv goal) premises then
                  (say "one of its premises is the goal"; NONE)
                else
                  SOME
                   {premises = premises, rule = Lazy.lazy derive,
                    concept_distance =
                      Lazy.lazy (fn () =>
                        (case up of
                          NONE => 0
                        | SOME {distance, ...} =>
                            concept_distance thy N (Lazy.force presupposed) distance)),
                    discharged = []};

              (*the argument equation w = u of a pair, at env*)
              fun argument_equation env ((u, w), _, _) =
                HOLogic.mk_Trueprop (HOLogic.mk_eq (w, at env u));

              (*The rule at env with the value arguments v of the goal in place of the terms u
                at their positions, of pairs ((u, w), formed, side): the equations w = u as its
                first premises, w being v or v'.  The variables are fixed while the theorem is
                made, an equation assumed and the conclusion turned into the goal by congruence
                (congruent), the equation read backwards, through v == v' (side) where w is v'.
                formed, at env: u == v where comparison 2 matched v; u == v' where comparison 1
                or 2 matched v', w being v*)
              fun generalised env unequal =
                let
                  val equations = map (argument_equation env) unequal;
                  val premises = map (instantiated env) (Thm.prems_of rule);
                  val cinst =
                    Lazy.lazy (fn () =>
                      Concept_Type.certify ctxt (Concept_Type.instantiation env));
                  fun derive () =
                    let val th = instance_at (Lazy.force cinst) (Thm.incr_indexes i rule) in
                      Concept_Type.fixing ctxt [goal, Thm.prop_of th]
                        (fn ctxt' => fn freeze => fn fix =>
                          let
                            val assumed = map (Thm.cterm_of ctxt' o fix) equations;
                            fun backwards (ceq, (_, formed, side)) =
                              let val b = Thm.symmetric (Thm.assume ceq RS @{thm eq_reflection})
                              in
                                (case (formed, side) of
                                  (NONE, SOME e) => Thm.transitive b (Thm.symmetric (freeze e))
                                | _ => b)
                              end;
                          in
                            freeze th |> entail
                            |> Conv.fconv_rule (Conv.concl_conv ~1
                                (congruent (map backwards (assumed ~~ unequal)) (fix goal)))
                            |> Drule.implies_intr_list assumed
                          end)
                    end;
                  (*v = u, through v == v' where comparison 1 or 2 matched v'*)
                  fun closing side eq =
                    let val eq' = instance_at (Lazy.force cinst) eq in
                      obj_eq (Thm.symmetric
                        (case side of SOME e => Thm.transitive eq' (Thm.symmetric e) | NONE => eq'))
                    end;
                in
                  result (equations @ premises) derive
                  |> Option.map (fn matched =>
                    {matched = matched,
                     forms =
                      map (fn (_, formed, side) => Option.map (closing side) formed) unequal})
                end;
            in
              (case try (Pattern.match thy (s, t)) (Vartab.empty, Vartab.empty) of
                SOME env =>
                  let val premises = map (instantiated env) (Thm.prems_of rule) in
                    result premises (fn () =>
                      if is_none up then instance env
                      else
                        Concept_Type.fixing ctxt (goal :: premises) (fn _ => fn freeze => fn _ =>
                          entail (freeze (instance env))))
                    |> (fn SOME matched => Literal matched | NONE => Unmatched)
                  end
              | NONE =>
                  (say "its structure does not match that of the goal";
                    (case in_form of
                      NONE => Not_Literal
                    | SOME form_of =>
                        (case match_structure thy (s, t) (Vartab.empty, Vartab.empty) of
                          NONE => Not_Literal
                        | SOME (pairs, env0) =>
                            let
                              val form = form_of entry;
                              (*v == v', the simplified writing of v in beta-eta normal form*)
                              val side =
                                (case goal_side of
                                  SOME f =>
                                    Option.map (Conv.fconv_rule
                                      (Conv.arg_conv Drule.beta_eta_conversion)) o f entry
                                | NONE => K NONE);
                              (*a match that gives no schematic variable of the goal another
                                value*)
                              fun of_rule (tyenv, tenv) =
                                Vartab.forall (fn (xi as (_, j), (S, T)) =>
                                  j >= i orelse T = TVar (xi, S)) tyenv andalso
                                Vartab.forall (fn (xi as (_, j), (T, u)) =>
                                  j >= i orelse Envir.aeconv (u, Var (xi, T))) tenv;
                              (*comparison 2: the form of u at env matched against v*)
                              fun in_form_of env (u, v) =
                                form (at env u) |> Option.mapPartial (fn eq =>
                                  (case try (Pattern.match thy (Thm.term_of (Thm.rhs_of eq), v)) env
                                   of
                                    SOME env' => if of_rule env' then SOME (env', eq) else NONE
                                  | NONE => NONE));
                              (*comparisons 1 and 2 of u against w, with u == w where 2 matched*)
                              fun compared env (u, w) =
                                (case try (Pattern.match thy (u, w)) env of
                                  SOME env' => SOME (env', NONE)
                                | NONE => Option.map (apsnd SOME) (in_form_of env (u, w)));
                              (*the value arguments in turn, the values flowing on: those that
                                do not match as written, as generalised takes them*)
                              fun value_arg (pair as (u, v)) (env, unequal) =
                                (case compared env pair of
                                  SOME (env', NONE) => (env', unequal)
                                | SOME (env', formed) => (env', (pair, formed, NONE) :: unequal)
                                | NONE =>
                                    (case side v of
                                      NONE => (env, (pair, NONE, NONE) :: unequal)
                                    | SOME e =>
                                        let val v' = Thm.term_of (Thm.rhs_of e) in
                                          (case compared env (u, v') of
                                            SOME (env', formed) =>
                                              (env',
                                                (pair,
                                                  SOME
                                                    (case formed of
                                                      SOME eq => eq
                                                    | NONE =>
                                                        Thm.reflexive
                                                          (Thm.cterm_of ctxt (at env u))),
                                                  SOME e) :: unequal)
                                          | NONE => (env, ((u, v'), NONE, SOME e) :: unequal))
                                        end));
                              fun refused env (pair as (_, NONE, _)) =
                                    not (may_close (argument_equation env pair))
                                | refused _ _ = false;
                            in
                              (case fold value_arg pairs (env0, []) of
                                (_, []) => Unmatched
                              | (env, unequal) =>
                                  if exists (refused env) unequal then Unmatched
                                  else
                                    (case generalised env (rev unequal) of
                                      SOME by_values => Structure by_values
                                    | NONE => Unmatched))
                            end))))
            end)
      end
  end;

(*the same where only a literal match counts: for the readers of the table that match
  literally (CONCEPT_SKELETON_MATCHING_PLAN.md 2.5)*)
fun match_rule ctxt {trace} goal =
  let
    val matching =
      match_entry ctxt {trace = trace, in_form = NONE, goal_side = NONE, may_close = K true} goal
  in fn entry => (case matching entry of Literal matched => SOME matched | _ => NONE) end;

(*The most general instance of P at which u, a term made of P, is also an instance of s, a term
  of a rule, whose variables are not those of P; none where there is no such instance.  Variables
  of u that P has not (as structure_query makes them) stand for anything too.  P is a pattern:
  its schematic term and type variables stand for anything, all else for itself.  Where it has
  none, and where s or u is no higher-order pattern, P as it is: what then matches s against u
  has the variables of P fixed, as match_rule has those of a goal*)
fun instance_meeting ctxt =
  let val quiet = Context.Proof (Loop.quiet ctxt) in
    fn (s, u) => fn P =>
      let val i = Term.maxidx_of_term P in
        if i = ~1 then SOME P
        else
          let
            val j = Int.max (i, Term.maxidx_of_term u);
            val s' = Logic.incr_indexes ([], j + 1) s;
            (*as Pure.term s' and Pure.term u: the types of the two are unified first*)
            val env =
              Pattern.unify quiet (apply2 Logic.mk_term (s', u))
                (Envir.empty (Term.maxidx_term s' j));
          in SOME (Envir.beta_eta_contract (Envir.norm_term env P)) end
          handle Pattern.Unif => NONE | Pattern.Pattern => SOME P
      end
  end;

(*whether the term s of a rule matches an instance of the pattern u*)
fun meets ctxt =
  let
    val thy = Proof_Context.theory_of ctxt;
    val instance = instance_meeting ctxt;
  in
    fn (s, u) =>
      (case instance (s, u) u of SOME u' => Pattern.matches thy (s, u') | NONE => false)
  end;

(*a matched rule at values of variables that the match has left: its premises and its theorem
  under the instantiation, in beta-eta normal form; inst as Concept_Type.instantiation gives
  one: a term variable at its type after the type instantiation*)
fun instantiate_matched ctxt inst ({premises, rule, concept_distance, discharged}: matched)
    : matched =
  {premises = map (Envir.beta_eta_contract o Term_Subst.instantiate inst) premises,
   rule = Lazy.map (fn th => instance_at (Concept_Type.certify ctxt inst) th) rule,
   concept_distance = concept_distance, discharged = discharged};



(** derivations **)

type equation = thm lazy;

(*a solution: a rule and its premises.  entry: that of the table whose rule it is; none
  for the step from a goal as it was written to the goal of its form, whose rule is F ==> W, for
  that from a goal as it was given to its beta-eta normal form (Concept_Search.as_given), and
  for a fact proved in the same call.  discharged: the premises that facts in hand have given, as
  matched has them; neither rule nor premises has them.  The two are read by
  Concept_Search.rules_taken and by tests alone.  A parameter of a premise: the name that its
  binder has in the rule, and the free variable that stands for it in the hypotheses and below.
  The goal of a premise: its number in the derivation.
  A hypothesis of a premise: as the rule has it, with the equation to what is given to the user
  where that is another proposition, like a condition.  A condition that a closing has closed:
  closed, the theorem H1 ==> ... ==> Hn ==> the condition as it is given to the user, the Hi being
  hypotheses in force where it stands*)
datatype premise =
    Concept of
     {params: (string * (string * typ)) list, hyps: {hyp: term, simp: equation option} list,
      goal: int}
  | Remaining of {cond: term, simp: equation option, closed: thm option};

datatype solution =
  Solution of
   {entry: entry option, rule: thm lazy, discharged: (entry * Concept_Package.step list) list,
    premises: premise list};

(*what a search has found of the goal of number top: this goal and those that it needs, each with
  its solutions, alternatives of one another.  A number is higher than those of the goals that
  its solutions need.  What the search has made of a goal at one place has one number, however
  many premises use it; a goal that it has made anew at other places has a number for each*)
type derivation = {top: int, goals: {goal: term, solutions: solution list} Inttab.table};

(*f on every term that a derivation speaks of, the parameters of its wrappers among them, goal
  by goal; lazy: also on the propositions of its lazy values, the rules and the equations, which
  are forced, else they are left alone.  Every pattern names all fields: one added later must be
  taken here*)
fun fold_derivation_terms {lazy} f ({top = _, goals}: derivation) =
  let
    fun forced th = if lazy then f (Thm.prop_of (Lazy.force th)) else I;
    fun equation (simp: equation option) = fold forced (the_list simp);
    fun premise (Concept {params, hyps, goal = _}) =
          fold (f o Free o #2) params #> fold (fn {hyp, simp} => f hyp #> equation simp) hyps
      | premise (Remaining {cond, simp, closed}) =
          f cond #> equation simp #> fold (f o Thm.prop_of) (the_list closed);
    fun solution (Solution {entry = _, rule, discharged = _, premises}) =
      forced rule #> fold premise premises;
  in Inttab.fold (fn (_, {goal, solutions}) => f goal #> fold solution solutions) goals end;

(*every term that a derivation speaks of, the parameters of its wrappers among them: with their
  schematic variables fixed, nothing in it has one*)
fun derivation_terms derivation = build_rev (fold_derivation_terms {lazy = true} cons derivation);

(*a condition, and a hypothesis of a premise, as it is given to the user: what the selector Simpset
  made of it, pruned (Concept_Search.selector_equation), where that is another proposition*)
fun shown (A, simp: equation option) =
  (case simp of
    SOME eq => #2 (Logic.dest_equals (Thm.prop_of (Lazy.force eq)))
  | NONE => A);
fun shown_condition {cond, simp, closed = _: thm option} = shown (cond, simp);
fun shown_hypothesis {hyp, simp} = shown (hyp, simp);

(*a proposition as a formula of HOL*)
fun formula_of (\<^Const_>\<open>Trueprop for A\<close>) = A
  | formula_of (\<^Const_>\<open>Pure.conjunction for A B\<close>) =
      HOLogic.mk_conj (formula_of A, formula_of B)
  | formula_of (\<^Const_>\<open>Pure.imp for A B\<close>) = HOLogic.mk_imp (formula_of A, formula_of B)
  | formula_of (\<^Const_>\<open>Pure.all T for \<open>Abs (x, _, A)\<close>\<close>) =
      HOLogic.all_const T $ Abs (x, T, formula_of A)
  | formula_of (\<^Const_>\<open>Pure.all T for A\<close>) =
      HOLogic.all_const T $ Abs ("x", T, formula_of (Term.incr_boundvars 1 A $ Bound 0))
  | formula_of (\<^Const_>\<open>Pure.eq T for A B\<close>) = HOLogic.eq_const T $ A $ B
  | formula_of A = raise TERM ("formula_of", [A]);

(*A == Trueprop (formula_of A), for A in beta normal form with every !! on an abstraction*)
fun formula_conv ctxt ct =
  let
    fun binary rule = (Conv.binop_conv (formula_conv ctxt) then_conv Conv.rewr_conv rule) ct;
  in
    (case Thm.term_of ct of
      \<^Const_>\<open>Trueprop for _\<close> => Conv.all_conv ct
    | \<^Const_>\<open>Pure.conjunction for _ _\<close> => binary @{thm atomize_conj}
    | \<^Const_>\<open>Pure.imp for _ _\<close> => binary @{thm atomize_imp}
    | \<^Const_>\<open>Pure.all _ for \<open>Abs _\<close>\<close> =>
        (Conv.arg_conv (Conv.abs_conv (formula_conv o #2) ctxt) then_conv
          Conv.rewr_conv @{thm atomize_all}) ct
    | \<^Const_>\<open>Pure.eq _ for _ _\<close> => Conv.rewr_conv @{thm atomize_eq} ct
    | _ => raise CTERM ("formula_conv", [ct]))
  end;

(*the first premise of th of which formula_conv makes no formula of HOL, as PROP P or an
  equation on propositions: left as a condition, it could not be given to the user*)
fun meta_premise ctxt th =
  let
    fun has_formula ct =
      (case Thm.term_of ct of
        \<^Const_>\<open>Trueprop for _\<close> => true
      | _ =>
          can (formula_conv ctxt)
            (Thm.rhs_of (Thm.beta_conversion true (Thm.transfer_cterm' ctxt ct))));
  in find_first (not o has_formula) (Thm.cprems_of th) |> Option.map Thm.term_of end;

(*what the declaration of such a rule by the attribute kind says*)
fun refuse_meta_premise kind ctxt th =
  (case meta_premise ctxt th of
    SOME prem =>
      error ("A " ^ kind ^ " rule cannot have a meta premise falling out of HOL: " ^
        quote (Syntax.string_of_term ctxt prem))
  | NONE => ());

(*a proposition under the parameters and the hypotheses of a premise again: each parameter is
  bound under the name that its binder has in the rule*)
fun under {params, hyps} prop =
  Logic.list_implies (hyps, prop) |> fold_rev (fn (x, v) => Logic.all_name (x, Free v)) params;


(* the terms and theorems of a derivation *)

fun map_derivation (f: term -> term) (g: thm -> thm) ({top, goals}: derivation) : derivation =
  let
    val eq = Option.map (Lazy.map g);
    fun premise (Concept {params, hyps, goal}) =
          Concept
           {params = map (apsnd (dest_Free o f o Free)) params,
            hyps = map (fn {hyp, simp} => {hyp = f hyp, simp = eq simp}) hyps, goal = goal}
      | premise (Remaining {cond, simp, closed}) =
          Remaining {cond = f cond, simp = eq simp, closed = Option.map g closed};
    fun solution (Solution {entry, rule, discharged, premises}) =
      Solution
       {entry = entry, rule = Lazy.map g rule, discharged = discharged,
        premises = map premise premises};
    fun solved {goal, solutions} = {goal = f goal, solutions = map solution solutions};
  in {top = top, goals = Inttab.map (K solved) goals} end;


(* the result of a search *)

datatype failure = No_Plan | Stopped | Not_Concept_Goal;

datatype 'a result = Found of {value: 'a, cut_short: bool} | Failed of failure;



(** the options of assumption destruction; where a declaration applies **)

(*The two limits, in the words of their documentation (the owner, 2026-12-03 07:55:39 UTC; the
  sentence on what counts, 2026-12-05 06:55:16 UTC; the defaults, 2026-12-05 13:49:33 UTC; the
  first text shortened a little, its round one of steps by rules or by definitions, by a Fable
  agent, to whom the owner left it, 2026-12-23 15:10:15 UTC; the sentence on the fact itself,
  2026-12-27 05:27:20 UTC):*)

(*concept_extraction_limit (default 100)
  How much work concept extraction does on one fact handed to it or declared in a theory,
  before it stops.  Each concept fact counts 1, the fact itself included, and so does each
  fact worked out from the definition of a concept; a fact that a rule of the concept gives
  anyway is not worked out and counts nothing.  Each further fact that an extraction rule is
  applied to counts 1.  No extraction rule is applied to a proposition more than this many
  symbols larger than the fact.  The rules that fit the fact itself are applied to it
  whatever the limit; the limit stops only the work on the facts obtained from it, those
  worked out from the definition of a concept included.

  At the limit, concept extraction keeps what it has found and warns.  Prove a missing
  concept fact with the attribute extract_concepts, or raise the limit and state the fact
  again.

  That rules come to an end is up to whoever declares them; where they do not, the limit is
  reached however high it is.  But where concept extraction can show that repeating a round
  of steps, by rules or by definitions of concepts, would make larger and larger facts
  without end, it makes the round once and shows it in a warning.  To obtain the next round,
  prove the last fact of the round with the attribute extract_concepts.

  Inside simp and proof methods, concept extraction says none of this unless
  concept_extraction_trace is on.*)
val extraction_limit = Attrib.setup_config_int \<^binding>\<open>concept_extraction_limit\<close> (K 100);

(*concept_extraction_limit_in_nested (default 50)
  The same limit as concept_extraction_limit, for concept extraction inside the run of
  another tool: on a premise that the simplifier assumes while it works on a goal (a fact
  given by "using" becomes one), on the premises of the goal of concept_fact, and on a fact
  that use_concept proves, with its premises, when it decides which rules of the concept need
  a copy there.  What this limit stops is said only where concept_extraction_trace is on.*)
val extraction_limit_in_nested =
  Attrib.setup_config_int \<^binding>\<open>concept_extraction_limit_in_nested\<close> (K 50);
(*concept_extraction_limit_in_nested is in the key of the cache of searches
  (Concept_Search.option_values); concept_extraction_limit is not: no search reads it*)
val extraction_trace = Attrib.setup_config_bool \<^binding>\<open>concept_extraction_trace\<close> (K false);
(*a declaration of concept_extraction that the check does not accept is an error and registers
  nothing, not a warning: strict mode against flex mode*)
val extraction_strict = Concept_Package.strict_mode;

(*The application of a registration to a level of a local theory does nothing: the one to the
  theory has put the entry where every level reads it, and that of a declaration in a locale or
  a class comes where the locale is interpreted (Locale.add_facts).  In a proof, and on an
  assumption of a statement, a registration that takes effect in proofs puts its entry into the
  context; one that takes effect only in the theory is refused where the user writes it
  (on_theory).  On a layer of a block, an introduction rule about an arbitrary structure or an
  entailment completes the level, and its deletion takes back what it put there
  (level_registration, level_deletion)*)
val on_level = Concept_Package.on_level;

(*A registration that takes no effect in its context does not pass silently (the owner,
  2026-12-07): written by the user in a proof it is an error (on_theory), elsewhere a warning.
  Of the applications of one registration, the one that says so: in a locale or a class, the
  one to the working context; a bundle brought into a context alone; a locale activated in a
  proof, as by "interpret".  An activation on a level (a local interpretation, "sublocale",
  "subclass", the import of a locale, a locale opened again) says nothing: the declaration said
  so where it was written.  Nor does an evaluation, whose context is dropped*)
fun speaks (Context.Theory _) = false
  | speaks (context as Context.Proof ctxt) =
      (case Context_Position.application_of ctxt of
        Context_Position.Command =>
          (*the working context of a locale or class target: its stored target contexts are
            neither visible nor redeclaring*)
          on_level context andalso is_some (Named_Target.bottom_locale_of ctxt) andalso
          (Context_Position.is_visible ctxt orelse Local_Theory.redeclaring ctxt)
      | Context_Position.Inclusion => true
      | Context_Position.Activation => not (on_level context)
      | Context_Position.Evaluation => false);

(*the warning where speaks holds.  what: "A concept_intro rule", "An extract_concepts fact";
  in_proofs: the registration takes effect in proofs too*)
fun warn_local_context {deleted, in_proofs} what pos =
  warning (what ^ Position.here pos ^
    (if deleted then
      " cannot be deleted in a local context; the deletion takes effect only in the theory"
     else if in_proofs then
      " cannot be added to a local context; it takes effect only in the theory and in proofs"
     else " cannot be added to a local context; it takes effect only in the theory"));

(*What is done in the theory alone: the declaration and the deletion of an extraction rule and
  of a rule of concept_import_simp or a pattern of concept_import_too_general, the deletion of an
  introduction rule, and the declaration of an introduction rule about an arbitrary structure;
  change: what it does there.  In a proof, and on an assumption of a statement, it is refused
  where the user writes it.  The application while a locale or a class is read, to an assumption
  outside a local theory, does nothing: the notes of the locale say so.  pos: where the attribute
  stands; what: what the texts call the thing, as "concept_extraction rule" or
  "concept_import_too_general pattern"*)
fun on_theory_as what {deleted} pos change context =
  (case context of
    Context.Theory thy => Context.Theory (change thy)
  | Context.Proof ctxt =>
      if speaks context then
        (warn_local_context {deleted = deleted, in_proofs = false} ("A " ^ what) pos; context)
      else if on_level context orelse not (Context_Position.is_visible ctxt) then context
      else if not (Variable.is_body ctxt) andalso Local_Theory.level ctxt = 0 then context
      else if deleted then error ("Cannot delete a " ^ what ^ " inside a proof context")
      else error ("Cannot declare a " ^ what ^ " inside a proof context"));

fun on_theory {kind, deleted} = on_theory_as (kind ^ " rule") {deleted = deleted};

(*The applications of deletions to the visible theory, each by where the attribute stands and
  by the proposition or the pattern.  A deletion written inside a locale is applied to the
  visible theory once for each interpretation that the locale has there (Locale.add_facts);
  the later ones of these applications are known by this record.  Nothing after the theory
  needs it: it is empty at the beginning of each theory*)
structure Deletions = Theory_Data
(
  type T = (Position.T * term) list;
  val empty = [];
  fun merge _ = [];
);

val _ =
  Theory.setup (Theory.at_begin (fn thy =>
    if null (Deletions.get thy) then NONE else SOME (Deletions.put [] thy)));

(*A deletion applied to a theory.  what: what the text calls the thing deleted, as
  "concept_intro rule"; key: the term by which Deletions knows it; text: how it is shown.  Where
  it took nothing out and the theory is visible, it says that the thing is not declared: so not
  where a locale that stores the deletion is activated (Locale.activate_facts).  "simp del" says
  the like of a rule that the simpset has not, in its application to the local theory where the
  deletion is written; the rules here are in the theory alone, so three cases differ from it:
  an attribute that ML applies to a theory, and a bundle opened at theory level, warn here and
  not there; a theorem of a locale none of whose instances is declared warns here once for each
  interpretation, there once*)
fun note_deletion_as what pos (key, text) {found} thy =
  let val applied = Deletions.get thy in
    if not (Context_Position.is_visible_global thy) orelse
      member (eq_pair (op =) (op aconv)) applied (pos, key)
    then thy
    else
     (if found then () else warning ("Not a declared " ^ what ^ ":\n" ^ text thy);
      Deletions.put ((pos, key) :: applied) thy)
  end;

(*the same for the theorem th of the proposition prop*)
fun note_deletion kind pos (prop, th) =
  note_deletion_as (kind ^ " rule") pos (prop, fn thy => Thm.string_of_thm_global thy th);



(** theorems that assumption destruction is not to take **)

(*the mark of a theorem that assumption destruction has dealt with, or that it has made: the
  hook on the facts of a context lets such a theorem pass (2.1 of the plan of defining
  contexts)*)
val handledN = "concept_handled";

fun mark_handled th = Thm.tag_rule (handledN, "") th;

fun is_handled th = Properties.defined (Thm.get_tags th) handledN;



(** extraction rules **)

(*A rule that takes a proposition apart: one that is no concept fact, such as
  sub C G H ==> C G (section 4 of the plan of defining contexts), or a concept fact, such as
  group (prod G H) ==> group G (a forward-use rule, 28 of CONCEPT_DESIGN_B_REASONING.md).  The
  proposition is matched against its first premise; further premises stay on what it takes
  out, as in ALL x:A. P x ==> x : A ==> P x.  The rules are kept in beta-eta normal form, by
  their first premises.  The store holds declarations: each has a key of its own, the number of
  ancestors of the theory of the declaration, the full name of that theory and the number of the
  declaration among those of that theory, those deleted since included, so a merge of theories is
  a union.  The rules of one proposition are used in the order of their keys, whatever the order
  of the imports: a theory has more ancestors than each that it imports, so its rules come after
  theirs, in the order of the declarations; unrelated theories are ordered by those numbers, then
  by name.  A rule declared more than once, also with other names of its variables, is used once,
  at its least key, under the name of the first declaration that has one*)

(*name: that of the theorem as it was declared, empty where it had none; deepens: the rule can
  make a fact deeper, so the detection of loops asks about it and may withhold it*)
type extraction = {rule: thm, key: int * (string * int), name: Thm_Name.T, deepens: bool};

structure Extractions = Theory_Data
(
  (*the rules; for each theory, how many declarations it has made: a deletion does not give a
    key back*)
  type T = extraction Item_Net.T * int Symtab.table;
  val empty =
    (Item_Net.init (fn (e: extraction, e': extraction) => #key e = #key e')
      (single o Logic.dest_implies o Thm.prop_of o #rule #> map #1),
     Symtab.empty);
  fun merge ((rules, declared), (rules', declared')) =
    (Item_Net.merge (rules, rules'), Symtab.join (K Int.max) (declared, declared'));
);

val extraction_rules = #1 o Extractions.get;

(*for tests: the declarations of extraction rules, by their propositions*)
fun extraction_declarations thy =
  map (canonical o Thm.prop_of o #rule) (Item_Net.content (extraction_rules thy));

val extraction_ord: extraction ord =
  prod_ord int_ord (prod_ord string_ord int_ord) o apply2 #key;

(*the rules that retrieve finds for a proposition in beta-eta normal form and whose premise fits
  it, the declarations of one proposition as one rule*)
fun extractions_by retrieve fits thy prop =
  let
    (*the declarations of one proposition, in the order of their keys*)
    fun joined declared : extraction =
      let
        val {rule, key, deepens, ...} = hd declared;
        val name = find_first (not o Thm_Name.is_empty) (map #name declared);
      in
        {rule = Thm.transfer thy rule, key = key, name = the_default Thm_Name.empty name,
         deepens = deepens}
      end;
  in
    retrieve (extraction_rules thy) prop
    |> filter (fn {rule, ...} => fits (hd (Thm.prems_of rule), prop))
    |> sort extraction_ord
    |> map (`(canonical o Thm.prop_of o #rule))
    |> Termtab.make_list |> Termtab.dest
    |> map (joined o #2)
    |> sort extraction_ord
  end;

(*those whose premise the proposition matches; those whose premise an instance of the
  proposition, a pattern, matches*)
fun extractions_for thy =
  extractions_by Item_Net.retrieve_matching (Pattern.matches thy) thy;
fun extractions_meeting ctxt =
  extractions_by Item_Net.retrieve (meets ctxt) (Proof_Context.theory_of ctxt);

(*A forward-use rule (28) is a rule here whose first premise is a concept fact; no other rule
  matches a concept fact (refuse_extraction), so extractions_for gives a concept fact these
  alone.  Whether one is filed under the concept A: the net is asked with A on a variable, of
  no type, which the net does not read*)
fun has_forward_use_rules thy A =
  Item_Net.retrieve (extraction_rules thy)
    (HOLogic.mk_Trueprop (Concept_Type.holds A (Var (("S", 0), dummyT))))
  |> exists (fn {rule, ...} =>
      (case dest_fact thy (hd (Thm.prems_of rule)) of
        SOME (A', _, _) => A' = A
      | NONE => false));



(** the lookup table **)

(* the parts of a fact *)

(*a theorem in the form of a fact that comes in, and a theorem opened at the conjunctions and
  universal quantifications of HOL at the head of its conclusion, with the rules that took each
  part out or without them: as a forward step has them (forward_loop_detection.ML of session
  Template_Rules)*)
val normal = Loop.normal;
val open_moves = Loop.open_moves;
val open_fact = Loop.open_fact;

(*The parts of a theorem th by which a fact in hand is used where the conditions of rules are
  closed: th in the form of a fact that comes in (normal), opened at the conjunctions and
  universal quantifications of HOL at the head of its conclusion (open_fact); then the rules that
  the simplifier of HOL takes out of th beyond those where it takes a premise apart
  (Simpdata.mk_atomize with the pairs of HOL and Set, as Main has them): at an implication, a
  bounded universal quantification or a conditional, and at what is below them.  The premises of
  th stay on every part, first; a rule has premises of its own after them.  Each part is in
  beta-eta normal form.  Of a fact without premises, the parts without premises are those of
  open_fact, by which its forms enter the lookup table (lookup_parts); all of them serve where a
  fact stands in force, as a premise of a subgoal or of the simplifier*)
fun fact_parts ctxt th0 =
  let
    val th = normal ctxt th0;
    val rules =
      Simpdata.mk_atomize ctxt Simpdata.mksimps_pairs th
      |> filter (fn part => Thm.nprems_of part > Thm.nprems_of th)
      |> map (Conv.fconv_rule Drule.beta_eta_conversion);
  in open_fact th @ rules end;


(* the table *)

(*The facts of a context that are propositions of HOL and no concept facts, in the forms in
  which a condition may be written (4.3 of the plan of conditions), each form by its parts.  The
  concept facts of a context are in the intro table.  The table belongs to the package: its
  theorems are not noted, so the function on the indexed facts never meets them.  Two facts are
  one where their propositions differ in the names of schematic variables only*)
structure Lookup = Proof_Data
(
  type T = thm Item_Net.T;
  fun init _ =
    Item_Net.init (op aconv o apply2 (canonical o Thm.prop_of)) (single o Thm.prop_of);
);

val lookup_table = Item_Net.content o Lookup.get;

(*A theorem of the proposition prop, which is in beta-eta normal form: an instance of a fact of
  the table.  Only the schematic variables of the fact are instantiated; those of prop stay*)
fun lookup_fact ctxt prop =
  let
    val thy = Proof_Context.theory_of ctxt;
    val i = Term.maxidx_of_term prop + 1;
    fun instance th0 =
      let val th = Thm.incr_indexes i th0 in
        try (Pattern.match thy (Thm.prop_of th, prop)) (Vartab.empty, Vartab.empty)
        |> Option.map (fn env => instance_of ctxt env th)
      end;
  in get_first instance (Item_Net.retrieve_matching (Lookup.get ctxt) prop) end;

(*the facts of the table that may unify with the proposition prop, which is in beta-eta normal
  form: the latest first, the order in which lookup_fact tries them.  A loose bound variable
  of prop stands for a parameter of a subgoal: it unifies with a variable of a fact only*)
fun lookup_candidates ctxt prop = Item_Net.retrieve (Lookup.get ctxt) prop;

(*the parts by which a form goes in: what open_fact gives of it, without True, without the
  concept facts, which the intro table has, and without what is no proposition of HOL, as a
  part with premises*)
fun lookup_parts thy th =
  open_fact th |> filter (fn part =>
    (case Thm.prop_of part of
      \<^Const_>\<open>Trueprop for \<^Const_>\<open>True\<close>\<close> => false
    | prop as \<^Const_>\<open>Trueprop for _\<close> => is_none (dest_fact thy prop)
    | _ => false));

(*the first theorem of a proposition stays*)
fun add_part th table = if Item_Net.member table th then table else Item_Net.update th table;

(*The forms of a fact th after the one as written: th rewritten by the selector Simpset; that,
  or th where there is none, simplified once by the closing simpset of the contextual simpset,
  in which a search closes its conditions.  A step that fails, as with a simproc of the user
  that fails, gives no form, like a simplification for which the steps do not suffice; nothing
  is said, and no error of it reaches the proof of the user.  The schematic variables of th are
  fixed meanwhile*)
fun further_forms ctxt th =
  let
    val closing = Concept_Type.closing_simpset ctxt (Concept_Type.contextual_simpset ctxt);
    val {context = ctxt', freeze, thaw_thm, ...} =
      Concept_Type.fix_schematics ctxt (Thm.prop_of th :: Thm.hyps_of th);
    fun step conv th' =
      Option.join (\<^try>\<open>conv (Thm.cprop_of th')\<close>)
      |> Option.map (fn eq => Thm.equal_elim eq th');
    val rewritten =
      if Concept_Type.may_rewrite ctxt (Thm.prop_of th) then
        step (SOME o (Concept_Type.selector_conv ctxt' then_conv Drule.beta_eta_conversion))
          (freeze th)
      else NONE;
    val simplified =
      step (Concept_Type.closing_rewrite ctxt' closing) (the_default (freeze th) rewritten);
  in map thaw_thm (the_list rewritten @ the_list simplified) end;

(*A fact that comes in enters the table by the parts of its forms, unless the table has every
  part of the fact as written: the same fact comes in more than once, and what is there is not
  simplified again.  A fact with premises has no part, nor has a concept fact*)
fun enter_lookup th0 ctxt =
  let
    val parts = lookup_parts (Proof_Context.theory_of ctxt);
    val th = normal ctxt th0;
    val written = parts th;
  in
    if forall (Item_Net.member (Lookup.get ctxt)) written then ctxt
    else
      Lookup.map (fold add_part (written @ maps parts (further_forms ctxt th))) ctxt
  end;



(** the premises of a fact held as true **)

(*the mark of what a traversal or the handler of simp puts: a fact without premises is safe;
  under premises it is a rule whose premises are only sufficient*)
fun put_safety fact = if Thm.no_prems (Form.thm_of fact) then Safe_By_System else Unsafe;

(*the propositions of the premises of the simplifier of ctxt, and their batches
  (Simplifier.prem_batches), each as the number of its premises and whether their rewrite rules
  came with them: the key of the concept cache compares both*)
fun simp_premises ctxt =
  let val batches = Simplifier.prem_batches ctxt
  in (maps (map Thm.prop_of o fst) batches, map (apfst length) batches) end;

(*The premises dealt with in a context, by the handler of simp or held while a fact is brought
  into its form (hold_premise), the latest first: each as the theorem dealt with (its
  proposition and hypotheses), how, and the premises of the simplifier in the context it was
  dealt with in, with their batches (simp_premises).  The key of the concept cache reads them
  (item 7 of 4.3 of the plan of the cache).  fresh: where the work on it started a search inside
  another one (the simp runs in the work of a search: a closing, or a run of the selector
  Simpset), a serial of its own, so that it equals no other item*)
datatype handling = Taken_Apart | Registered_Only | Merged;
type handled =
  {prop: term, hyps: term list, how: handling, prems: term list, batches: (int * bool) list,
   fresh: serial option};

structure Handled = Proof_Data
(
  type T = handled list;
  fun init _ = [];
);

(*the work on th, how th is dealt with, and its item*)
fun deal_with how th work ctxt0 =
  let
    val (ctxt, searched) = Concept_Type.noting_searches work ctxt0;
    val (prems, batches) = simp_premises ctxt0;
  in
    ctxt |> Handled.map (cons
      {prop = Thm.prop_of th, hyps = Thm.hyps_of th, how = how, prems = prems, batches = batches,
       fresh = if searched then SOME (serial ()) else NONE})
  end;

fun handled_premises ctxt = rev (Handled.get ctxt);

(*f where the hypotheses of th0 are premises of the simplifier in force, as wherever what f
  writes for th0 is read; the simpset of the context is put back, the same value: so the
  handler of simp never changes the simpset of the simplifier that calls it.  f runs without a
  table of the concept cache, for the intro table is half made (4.11 of the plan of the
  cache)*)
fun with_premise th0 f ctxt0 =
  Concept.without_concept_cache (fn ctxt => fn () =>
      ctxt
      |> Simplifier.add_prems (map Thm.assume (Thm.chyps_of th0))
      |> f
      ||> Simplifier.put_simpset (Simplifier.simpset_of ctxt))
    ctxt0 ();

(*What goes into the table for a fact C t (6 of the plan of the reasoner).  Let u be t below the
  views of major parents at its head; these keep the hidden field.  Where u is made by an
  instance declared as D, a fact that does not give D u gets a companion that concludes D u, from
  the theorem of the instance.  The companion replaces the fact where it gives the fact back along
  parent edges, unless keep holds; else both go in, the companion as unsafe.  Where t is such a
  view of a u that is neither made by an instance nor a view with a qualifier nor schematic, the
  base fact concept u goes in beside the fact, as unsafe under premises.  base: which it is*)
type strengthened = {fact: Form.fact, safety: safety, base: bool};

fun strengthen {keep} ctxt (fact, safety): strengthened list =
  let
    val thy = Proof_Context.theory_of ctxt;
    val form = Form.conclusion fact;
    val C = Form.concept form;
    val t = Form.structure_term form;
    val u = Form.inner form;
    val head = Term.head_of u;
    val itself = {fact = fact, safety = safety, base = false};
    val instance =
      (case head of Const (c, _) => Concept_Type.get_instance thy c | _ => NONE);
    val made_as =
      (case (instance, head) of
        (SOME {concept = (_, D), ...}, Const (c, _)) =>
          Concept_Package.instance_facts thy c
          |> Option.map (fn {of_concept, ...} => (D, of_concept))
      | _ => NONE);
    fun has_base_fact () =
      not (t aconv u) andalso is_none instance andalso
      (case head of
        Const (c, _) => is_none (Concept_Type.view_concept thy c)
      | _ => not (is_Var head));
  in
    (case made_as of
      SOME (D, of_concept) =>
        if gives_along_parent_edges thy (C, t) (D, u) then [itself]
        else
          (case Form.companion ctxt of_concept fact of
            NONE => [itself]
          | SOME companion =>
              if not keep andalso gives_along_parent_edges thy (D, u) (C, t)
              then [{fact = companion, safety = safety, base = false}]
              else [itself, {fact = companion, safety = Unsafe, base = false}])
    | NONE =>
        if has_base_fact () then
          [itself,
           {fact = Form.base_fact ctxt fact,
            safety = if Thm.no_prems (Form.thm_of fact) then safety else Unsafe, base = true}]
        else [itself])
  end;

val strengthened = strengthen {keep = false};

(*The companion that replaces a fact in the table, of the entries that strengthening gives the
  fact: the one entry, where it is not the fact itself*)
fun replacing fact (strengthened: strengthened list) =
  (case strengthened of
    [{fact = fact', ...}] => if entry_prop fact' aconv entry_prop fact then NONE else SOME fact'
  | _ => NONE);

(*the entries that strengthening gives a fact go into the table of a context, with a mask or
  none: each is put unless the table has what serves; each registration with whether it is new
  and whether it is added.  arbitrary, source: as add_contextual takes them; source none for no
  row*)
fun put_strengthened arbitrary source mask (strengthened: strengthened list) ctxt =
  fold_map (fn {fact = fact', safety, base} => fn ctxt' =>
      let
        val registration: registration =
          {fact = fact', user = false, safety = safety, mask = mask, pos = Position.none,
           name = Thm_Name.empty, base = base};
        val (result, ctxt'') = add_contextual arbitrary source registration ctxt';
      in ((registration, result), ctxt'') end)
    strengthened ctxt;

(*the predicate R of a relation, a proposition R ts of HOL for a constant R that the traversal
  reads whole: open_moves does not open it*)
fun relation_predicate prop =
  (case prop of
    \<^Const_>\<open>Trueprop for A\<close> =>
      (case Term.head_of A of
        Const (R, _) => if null (Loop.opening_rules prop) then SOME R else NONE
      | _ => NONE)
  | _ => NONE);

(*what a part is to the traversal, read off its conclusion; its premises are carried along
  and never taken apart.  Concept_Fact: the conclusion is C t, t has no schematic variable at
  its head, and each premise is a formula of HOL (meta_premise).  Relation: the conclusion is a
  relation that is no concept fact, given without Trueprop*)
datatype leaf = Concept_Fact of Form.fact | Relation of term | Nothing;

fun leaf_of ctxt th =
  (case fact_of ctxt th of
    SOME fact =>
      if is_some (schematic_head (Form.conclusion fact)) orelse is_some (meta_premise ctxt th)
      then Nothing else Concept_Fact fact
  | NONE =>
      (case relation_predicate (Thm.concl_of th) of
        SOME _ => Relation (HOLogic.dest_Trueprop (Thm.concl_of th))
      | NONE => Nothing))

(*A premise in force for one simplification: one that the simplifier assumes inside the selector
  Simpset (4A.6), or one held while a fact is brought into its form.  A concept fact is filed as
  it came in, then strengthened and put, with the mask of its premise, where the premise is in
  force; nothing is taken apart or activated, and a premise of another kind gives nothing*)
and put_premise th0 =
  deal_with Registered_Only th0 (#2 o with_premise th0 (fn ctxt =>
    let val th = normal ctxt th0 in
      ((),
       (case leaf_of ctxt th of
         Concept_Fact fact =>
           let val mask = SOME (mask_of th0) in
             ctxt |> add_context_fact {stated = true} mask fact (SOME th)
             |> put_strengthened NONE NONE mask (strengthened ctxt (fact, put_safety fact)) |> #2
           end
       | _ => ctxt))
    end))

(*the theorem as a fact, its premises held as true*)
and fact_of ctxt = Form.of_thm {hold = hold_premise, look_up = fold enter_lookup} ctxt

(*A premise of a theorem held as true while what follows it is brought into its form; nowhere else
  is a premise of a fact held.  The concept facts among its parts are put as a premise in force
  is put, with those held before it in force; then it is a premise of the simplifier, which makes
  the masks of those entries hold.  Nothing is taken apart, and all of it lives in the context of
  the runs of the selector Simpset on that theorem*)
and hold_premise prem ctxt =
  ctxt |> fold put_premise (open_fact (normal ctxt prem)) |> Simplifier.add_prems [prem];

(*the lookup table last: its entries are simplified with the concept facts of all of them known*)
fun hold_premises prems = fold hold_premise prems #> fold enter_lookup prems;

(*from here on a theorem becomes a fact only with its premises held as true*)
structure Form =
struct
  open Form;
  val of_thm = fact_of;
end;

(*Whether a rule ... ==> D ?S in its form, ?S a bare structure variable, is an introduction rule
  about an arbitrary structure (0 and 3.3 of CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md): some
  concept premise stands on ?S itself; or none does, each stands on a part of ?S, and one of
  them is of a predicate other than concept.  A part of ?S is a term other than ?S that comes
  down to ?S through views, those of major parents too, and components under indices: fields
  applied to the structure and indices without ?S.  A concept premise under !! or ==> counts by
  the fact that it concludes.  It gives the number of the only concept premise where that is
  concept ?S; whether the rule is C ?S ==> D ?S alone, at every type that the predicate of C
  takes, a user-registered entailment (30 of CONCEPT_DESIGN_B_REASONING.md; concept ?S ==> D ?S
  is none, for the predicate concept takes other types than that of ?S); and the rows that only
  activation reads (31.3), each a name and the premise that faces a fact of that name: where a
  concept premise stands on ?S, the first that is no nested one, under its concept, concept ?S
  only where no other is, so C for an entailment.  Else: where premise 1 is a concept premise,
  under the owner concept O of the type of ?S, facing none, and premise 1 under its concept,
  unless nested; where premise 1 is a relation (relation_predicate) on ?S, it, under its
  predicate; otherwise under O alone*)
fun arbitrary_structure_shape thy rule =
  (case dest_fact thy (Thm.concl_of rule) of
    SOME (_, _, S as Var _) =>
      let
        val base = Concept_Type.base_name thy;
        val prems = Thm.prems_of rule;
        val facts =
          map_index I prems |> map_filter (fn (i, prem) =>
            if is_concept_premise thy prem then
              SOME (i, the (dest_fact thy (Logic.strip_assums_concl prem)))
            else NONE);
        fun down w =
          w aconv S orelse
          (case Concept_Type.dest_view thy w of
            SOME s => down s
          | NONE =>
              (case strip_comb w of
                (Const (c, _), s :: (indices as _ :: _)) =>
                  Concept_Type.is_field thy c andalso
                    not (exists (fn i => Logic.occs (S, i)) indices) andalso down s
              | _ => false));
        fun on_itself (_, (_, _, u)) = u aconv S;
        (*a premise that is a concept fact itself, not nested*)
        fun top (i, _) = is_some (dest_fact thy (nth prems i));
        fun on_part (_, (_, _, u)) = not (u aconv S) andalso down u;
        val entailment =
          (case prems of
            [prem] =>
              (case dest_fact thy prem of
                SOME (_, c, u) =>
                  u aconv S andalso
                    Sign.typ_instance thy (domain_type (Sign.the_const_type thy c), fastype_of u)
              | NONE => false)
          | _ => false);
      in
        if exists on_itself facts orelse
          forall on_part facts andalso exists (fn (_, (C, _, _)) => C <> base) facts
        then
          let
            val rows =
              if exists on_itself facts then
                (case
                  find_first (fn fact as (_, (C, _, _)) =>
                    C <> base andalso on_itself fact andalso top fact) facts
                  |> (fn NONE => find_first (fn fact => on_itself fact andalso top fact) facts
                       | found => found) of
                  SOME (i, (C, _, _)) => [(C, SOME i)]
                | NONE => [])
              else
                let val owner = (#1 (the (Concept_Type.owner_of_type thy (fastype_of S))), NONE) in
                  (case facts of
                    (0, (C, _, _)) :: _ => owner :: (if top (0, ()) then [(C, SOME 0)] else [])
                  | _ =>
                      (case relation_predicate (hd prems) of
                        SOME p => if Logic.occs (S, hd prems) then [(p, SOME 0)] else [owner]
                      | NONE => [owner]))
                end;
          in
            SOME
             {concept_only =
                (case facts of
                  [fact as (i, (C, _, _))] =>
                    if C = base andalso on_itself fact then SOME i else NONE
                | _ => NONE),
              entailment = entailment, rows = rows}
          end
        else NONE
      end
  | _ => NONE);

(*what a declaration of concept_intro makes of a rule: an entry of the table, its fact; or an
  introduction rule about an arbitrary structure, under arbitrary_structure_key, or an
  entailment (entailment), with the shape that arbitrary_structure_shape gives*)
datatype intro_rule =
  Table_Rule of Form.fact
| Arbitrary_Structure_Rule of
    {fact: Form.fact, concept_only: int option, entailment: bool,
     rows: (string * int option) list};

(*an arbitrary structure of the concept C, as the texts say it*)
fun arbitrary_structure ctxt C =
  "an arbitrary " ^ quote (Proof_Context.extern_const ctxt C) ^ " structure";

(*the first sentence where concept_intro refuses a conclusion about an arbitrary structure of
  the concept C*)
fun arbitrary_conclusion ctxt C =
  "A concept_intro rule cannot have a conclusion about " ^ arbitrary_structure ctxt C ^ ".";

(*the sentence that names the attribute that declares the rule*)
fun declare_instead attribute = "Please declare your rule [" ^ attribute ^ "] instead";

(*that, and the shapes that a declaration of concept_intro refuses*)
fun check_rule ctxt th =
  let
    val print = quote o Syntax.string_of_term ctxt;
    val fact =
      (case Form.of_thm ctxt th of
        SOME fact => fact
      | NONE =>
          error ("A concept_intro rule cannot have a conclusion that is not a concept fact. \
            \The conclusion of your rule must have the form \"concept_predicate structure\""));
    val _ = refuse_meta_premise "concept_intro" ctxt th;
    val form = Form.conclusion fact;
  in
    (case schematic_head form of
      SOME head =>
        (case arbitrary_structure_shape (Proof_Context.theory_of ctxt) (Form.thm_of fact) of
          SOME {concept_only, entailment, rows} =>
            Arbitrary_Structure_Rule
              {fact = fact, concept_only = concept_only, entailment = entailment, rows = rows}
        | NONE =>
            error (arbitrary_conclusion ctxt (Form.concept form) ^ " The " ^
              Syntax.string_of_term ctxt head ^ " in your " ^
              print (HOLogic.dest_Trueprop (Thm.concl_of th)) ^ " must not be a variable"))
    | NONE =>
        (case Form.inner form of
          u as (_ $ arg) =>
            if is_Var (Term.head_of u) then
              let val show = Syntax.string_of_term ctxt in
                error ("A concept_intro rule cannot have a conclusion about a variable applied \
                  \to a term other than bound variables. The " ^ show (Term.head_of u) ^
                  " in your " ^ print (HOLogic.dest_Trueprop (Thm.concl_of th)) ^
                  " must not be applied to " ^ (if is_Var arg then show arg else print arg))
              end
            else Table_Rule fact
        | _ => Table_Rule fact))
  end;

(*th as an introduction rule about an arbitrary structure or an entailment; none for every other
  rule*)
fun as_arbitrary_structure_rule ctxt th =
  (case check_rule ctxt th of
    Arbitrary_Structure_Rule rule => SOME rule
  | Table_Rule _ => NONE)
  handle ERROR _ => NONE;

(*whether concept_intro can use the rule that check_rule makes: an introduction rule about an
  arbitrary structure, or an entry whose form leaves no variable without value (8.1 of
  CONCEPT_DESIGN_B_REASONING.md)*)
fun for_intro _ (Arbitrary_Structure_Rule _) = true
  | for_intro thy (Table_Rule fact) = not (leaves_variable_without_value thy (Form.thm_of fact));

(** which declarations of concept_extraction are accepted **)

(*An extraction rule takes a fact apart, so its conclusion may speak only of what its first
  premise already has (3.6 of the entry plan), or, where concept_intro cannot use the rule, of
  what no instance makes larger than the fact (can_grow).  The pass over the conclusion and
  can_grow read the text of the rule alone.  Two questions need the form of the conclusion, with
  the premises held as true: whether its structure is bound by the first premise, and what
  check_rule makes of the rule, which for_intro reads.  The rule is not applied and no loop is
  looked for*)

datatype extraction_verdict =
  Accepted
| Refused of string  (*an error in both modes*)
| Not_Accepted of {intro: bool, text: string};
    (*intro: check_rule accepts the shape of the rule; text: in the words of the mode in force*)

local

val ordinary =
  "Please use your rule as an ordinary lemma instead: declare it [simp], or use it by its name \
  \with the attribute OF";

(*a variable of the premise applied to something that leaves the matching several answers:
  anything but distinct bound variables.  The argument comes back with the names of the bound
  variables around it, innermost first in bs, as the user wrote it*)
fun applied_variable t =
  let
    fun bad_argument seen (arg :: args) =
          (case arg of
            Bound i => if member (op =) seen i then SOME arg else bad_argument (i :: seen) args
          | _ => SOME arg)
      | bad_argument _ [] = NONE;
    fun find bs t =
      (case strip_comb t of
        (head as Var _, args as _ :: _) =>
          (case bad_argument [] args of
            SOME arg => SOME (head, Term.subst_bounds (map Free bs, arg))
          | NONE => get_first (find bs) args)
      | (Abs (x, T, body), args) =>
          (case find ((singleton (Name.variant_list (map #1 bs)) x, T) :: bs) body of
            NONE => get_first (find bs) args
          | found => found)
      | (_, args) => get_first (find bs) args);
  in find [] t end;

(*what a declaration refuses in both modes, in the texts that the owner approved.  The shape is
  that of the rule in beta-eta normal form, th; the texts quote parts of the rule as the user
  wrote it*)
fun refuse_extraction ctxt written th =
  let
    val show = Syntax.string_of_term ctxt;
    val written_prem = quote (show (the_default Term.dummy (try hd (Thm.prems_of written))));
    fun refuse what = error ("A concept_extraction rule " ^ what);
    val prems = Thm.prems_of th;
    val prem =
      (case prems of
        prem :: _ => prem
      | [] => refuse "must have at least one premise");
    (*how the texts name the premise that a proposition is matched against*)
    val premise = if length prems = 1 then "premise" else "first premise";
    val concl = Thm.concl_of th;
    val body = (case prem of \<^Const_>\<open>Trueprop for A\<close> => A | _ => prem);
    val concl_body =
      (case concl of
        \<^Const_>\<open>Trueprop for A\<close> => A
      | _ =>
          refuse ("cannot have a conclusion that is not a proposition of HOL: " ^
            quote (show (Thm.concl_of written))));
    fun split kind =
      refuse ("cannot have " ^ kind ^ " as its " ^ premise ^ ". The " ^ written_prem ^
        " in your rule is split before any concept_extraction rule is tried");
    val _ =
      (case concl_body of
        \<^Const_>\<open>conj for _ _\<close> =>
          refuse "cannot have a conjunction as its conclusion. Split your rule into one rule \
            \for each conjunct"
      | _ => ());
    val _ = refuse_meta_premise "concept_extraction" ctxt written;
    val _ =
      (case body of
        \<^Const_>\<open>conj for _ _\<close> => split "a conjunction"
      | \<^Const_>\<open>All _ for _\<close> => split "a universal quantification"
      | \<^Const_>\<open>Pure.all _ for _\<close> => split "a universal quantification"
      | _ => ());
    val _ =
      (case Term.head_of body of
        head as Var _ =>
          refuse ("cannot have a " ^ premise ^ " that fits any proposition. The " ^ show head ^
            " in your rule must not be a variable")
      | _ => ());
    val _ =
      (case applied_variable body of
        SOME (head, arg) =>
          refuse ("cannot have a " ^ premise ^ " that applies a variable to a term. The " ^
            show head ^ " in your rule must not be applied to " ^
            (if is_Var arg then show arg else quote (show arg)))
      | NONE => ());
    (*the further premises stay on what the rule takes out: a variable of the conclusion may
      come from any of them*)
    val _ =
      (case subtract (op =) (fold Term.add_vars prems []) (rev (Term.add_vars concl [])) of
        [] => ()
      | vars =>
          refuse ("cannot have a conclusion containing " ^
            (if length vars = 1 then "a variable" else "variables") ^ " unconstrained in the " ^
            (if length prems = 1 then "premise" else "premises") ^ ": " ^
            Concept_Type.commas_and (map (show o Var) vars)));
    (*the variable at the head of the conclusion must come from the first premise, the only
      one that is matched*)
    val _ =
      (case Term.head_of concl_body of
        head as Var v =>
          if member (op =) (Term.add_vars prem []) v then ()
          else
            refuse ("cannot have a conclusion starting with a variable unconstrained in the \
              \first premise: " ^ show head)
      | _ => ());

    (*A structure that the first premise does not bind: nothing is put of what the rule takes out,
      for it is any structure, and no other rule sees it.  The conclusion is opened as the traversal
      opens it.  The variables of the rule are fixed before that: what is schematic then is the
      variable of a quantification*)
    val {context, freeze, thaw, ...} = Concept_Type.fix_schematics ctxt [Thm.prop_of th];
    val _ =
      (case map (Form.of_thm context) (open_fact (freeze th)) of
        [SOME fact] =>
          (case Term.head_of (Form.structure_term (Form.conclusion fact)) of
            Var _ =>
              refuse ("cannot have a conclusion about a structure unconstrained in the " ^ premise ^
                ". " ^ ordinary)
          | x as Free _ =>
              (case thaw x of
                head as Var (v, _) =>
                  if member (op =) (Term.add_var_names prem []) v then ()
                  else
                    refuse ("cannot have a conclusion about a structure unconstrained in the first \
                      \premise: " ^ show head ^ ". Please move a premise that contains " ^
                      show head ^ " to the front")
              | _ => ())
          | _ => ())
      | _ => ());
  in () end;

(*The terms that the conclusion has and the first premise has not, from left to right.  A
  quantified variable is opened to a free variable with a name for bound variables, made apart
  from the free variables of the rule*)
fun found_in_conclusion thy rule =
  let
    val prem = hd (Thm.prems_of rule);
    fun occurs v t = member (op =) (Term.add_var_names t []) v;
    val frees = Term.add_free_names (Thm.prop_of rule) [];
    val used = Name.make_context frees;
    fun opened_name n = #1 (Name.variant (Name.bound n) used);
    fun is_opened (Free (x, _)) = not (member (op =) frees x)
      | is_opened _ = false;

    (*n: how many binders are opened around the term*)
    fun subterms n t =
      t ::
        (case t of
          f $ u => subterms n f @ subterms n u
        | Abs (_, T, body) =>
            subterms (n + 1) (Term.subst_bound (Free (opened_name n, T), body))
        | _ => []);
    (*opened variables named in the order in which they occur: a term below binders is compared up
      to which variable stands where*)
    fun up_to_opened t =
      let
        val xs = rev (fold_aterms (fn u => is_opened u ? insert (op aconv) u) t []);
        fun rename u =
          (case find_index (fn x => x aconv u) xs of
            ~1 => u
          | i => Free (opened_name i, fastype_of u));
      in Term.map_aterms rename t end;
    val prem_terms = map up_to_opened (subterms 0 prem);
    fun in_prem t = member (op aconv) prem_terms (up_to_opened t);

    val has_prem_variable =
      Term.exists_subterm (fn Var (v, _) => occurs v prem | _ => false);
    val has_no_variable =
      not o Term.exists_subterm (fn u => is_Var u orelse is_opened u);
    fun is_structure t = is_some (Concept_Type.owner_of_type thy (fastype_of t));
    (*a field or a view*)
    fun selects c =
      Concept_Type.is_field thy c orelse is_some (Concept_Type.view_concept thy c);

    fun walk t =
      if in_prem t orelse has_no_variable t orelse is_opened t then []
      else
        (case strip_comb t of
          (Const (c, _), [s]) => if selects c then walk s else [t]
        | (head as Var (v, _), args) =>
            if occurs v prem then
              args |> maps (fn u =>
                (*the index of a family of structures*)
                if is_structure t andalso not (has_prem_variable u) then [] else walk u)
            else [head]
        | (head, args) => if is_opened head then maps walk args else [t]);

    (*membership of a map in the set of a constant is read as a relation of that name*)
    fun atom t =
      (case strip_comb t of
        (Const (\<^const_name>\<open>Set.member\<close>, _), [u, A]) =>
          (case (fastype_of u, strip_comb A) of
            (Type (\<^type_name>\<open>fun\<close>, _), (Const (c, _), args)) =>
              maps walk (if selects c then [u, A] else u :: args)
          | _ => maps walk [u, A])
      | (Const _, args) => maps walk args
      | _ => []);  (*the head is a variable*)

    fun opened_atoms n t =
      let
        val go = opened_atoms n;
        fun body_of P =
          let val x = Free (opened_name n, domain_type (fastype_of P))
          in (x, Term.betapply (P, x)) end;
        fun quantified P = opened_atoms (n + 1) (#2 (body_of P));
        fun bounded A P =
          let val (x, body) = body_of P
          in atom (HOLogic.mk_mem (x, A)) @ opened_atoms (n + 1) body end;
      in
        (case t of
          \<^Const_>\<open>implies for A B\<close> => go A @ go B
        | \<^Const_>\<open>conj for A B\<close> => go A @ go B
        | \<^Const_>\<open>disj for A B\<close> => go A @ go B
        | \<^Const_>\<open>Not for A\<close> => go A
        | \<^Const_>\<open>All _ for P\<close> => quantified P
        | \<^Const_>\<open>Ex _ for P\<close> => quantified P
        | \<^Const_>\<open>Ball _ for A P\<close> => bounded A P
        | \<^Const_>\<open>Bex _ for A P\<close> => bounded A P
        | _ => atom t)
      end;
  in opened_atoms 0 (HOLogic.dest_Trueprop (Thm.concl_of rule)) end;

in

(*The check of th as an extraction rule.  Where the pass over the conclusion finds nothing, a
  rule whose first premise is a concept fact and that concept_intro can use (for_intro), as
  C ?S ==> D (C.q ?S), is still not accepted: it belongs to concept_intro, which uses it
  backwards (28 of CONCEPT_DESIGN_B_REASONING.md).  Where it finds something, a rule that
  concept_intro cannot use and that makes no fact larger (can_grow) is accepted, as the law of
  towers C (s (s ?G ?H) ?K) ==> C (s ?G ?K).  intro_rule: what check_rule makes of th, if it
  accepts it; usable: concept_intro can use the rule*)
fun extraction_verdict' ctxt th intro_rule =
  let
    val thy = Proof_Context.theory_of ctxt;
    val rule = Conv.fconv_rule Drule.beta_eta_conversion th;
    fun intro () = is_some (Lazy.force intro_rule);
    fun usable () = (case Lazy.force intro_rule of SOME r => for_intro thy r | NONE => false);
    val verb = if Config.get ctxt extraction_strict then "cannot" else "should not";
    val premise = if Thm.nprems_of rule = 1 then "premise" else "first premise";
    (*the two sentences, the first from what the rule has*)
    fun not_accepted has intro' =
      Not_Accepted
       {intro = intro',
        text =
          "A concept_extraction rule " ^ verb ^ " have " ^ has ^ ". " ^
            (if intro' then declare_instead "concept_intro" else ordinary)};
    (*the structure term of the conclusion, a concept fact where check_rule accepts the rule*)
    fun concluded_on () = #3 (the (dest_fact thy (Thm.concl_of rule)));
  in
    (case (refuse_extraction ctxt th rule; NONE) handle ERROR msg => SOME msg of
      SOME msg => Refused msg
    | NONE =>
        (case found_in_conclusion thy rule of
          [] =>
            if is_some (dest_fact thy (hd (Thm.prems_of rule))) andalso usable () then
              not_accepted
                ("a concept fact as its " ^ premise ^ " and a concept fact about the structure " ^
                  quote (Syntax.string_of_term ctxt (concluded_on ())) ^ " as its conclusion")
                true
            else Accepted
        | found =>
            if not (Loop.can_grow rule) andalso not (usable ()) then Accepted
            else
              not_accepted
                ("a conclusion containing " ^
                  (case distinct (op aconv) found of [_] => "a term" | _ => "terms") ^
                  " that its " ^ premise ^ " does not contain")
                (intro ())))
  end;

(*the same, check_rule asked at most once*)
fun extraction_verdict ctxt th =
  extraction_verdict' ctxt th
    (Lazy.lazy (fn () => SOME (check_rule ctxt th) handle ERROR _ => NONE));

(*the result of the check; what a tool asks before it declares.  An introduction rule about an
  arbitrary structure, and an entailment, is accepted in both modes: both attributes register it
  alike (7.3 of CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md; 30 of CONCEPT_DESIGN_B_REASONING.md)*)
fun check_extraction ctxt th =
  if is_some (as_arbitrary_structure_rule ctxt th) then Accepted else extraction_verdict ctxt th;

end;

(*The attribute with which a tool declares th, a theorem in rule form: concept_intro where
  check_rule accepts it and concept_intro can use it (for_intro), else concept_extraction where
  check_extraction accepts it, else concept_intro where check_rule accepts it; none where
  neither does.  The attribute may be written with "!" exactly where the answer is
  Concept_Intro.  The same in both modes; nothing is printed*)
datatype rule_attribute = Concept_Intro | Concept_Extraction;

fun rule_attribute ctxt th =
  (case (SOME (check_rule ctxt th) handle ERROR _ => NONE) of
    SOME r =>
      if for_intro (Proof_Context.theory_of ctxt) r then SOME Concept_Intro
      else
        (case extraction_verdict' ctxt th (Lazy.value (SOME r)) of
          Accepted => SOME Concept_Extraction
        | _ => SOME Concept_Intro)
  | NONE =>
      (case extraction_verdict' ctxt th (Lazy.value NONE) of
        Accepted => SOME Concept_Extraction
      | _ => NONE));

(*an attribute that its parser makes from the position of its name: it is defined on its whole
  source, which has that position; Attrib.setup hands over the arguments alone*)
fun setup_attribute binding parser comment =
  Theory.setup
    (Attrib.define_global binding
      (fn src => Attrib.attribute_syntax (parser (#2 (Token.name_of_src src))) src) comment
      #> #2);




(** assumption destruction **)

(*What happens to a fact that enters a context (sections 2 and 4A of the plan of defining
  contexts).  The fact is taken apart: conjunctions and universal quantifications are opened,
  the instance term of a concept fact gives what the instance was declared with, a relation
  fact gives what the extraction rules make of it.  A fact may have premises: every step reads
  its conclusion, and the premises stay on what the step gives; they are never taken apart
  themselves.  Each concept fact on the way goes into the table, strengthened, and is
  activated: the activation list of its concept gives more entries, and a forward-use rule that
  matches it (28 of CONCEPT_DESIGN_B_REASONING.md) gives a fact to take apart in the next round.
  The work is done in rounds, each a first stage in breadth-first order and then its
  activations; what an activation result needs beyond its list, its further work, belongs to
  the next round.  Every rule is applied wherever it matches, except where the detection of
  loops withholds it; a limit on the count and on the size of the propositions of one fact ends
  every traversal, at every site; what the limit stops is recorded, and done when a later fact
  comes to it*)

(*what a call does beside that, and where it is made (the table of 4A.3): the site sets the
  limit and what is recorded; Activation_List also makes the traversal declaring*)
type destruct_work = {safe_intro: bool, notation: bool, masked_entries: bool};

datatype site = In_Context | Internal_Call | Host_Premise | Theory_Level | Activation_List;

(*the sites at the level of a theory: the work is for the table of a theory or for an activation
  list, not for a proof*)
fun at_theory_level site = member (op =) [Theory_Level, Activation_List] site;


(* activation lists *)

(*An item of the list of a concept C (7 of the plan of the reasoner; 4 of the plan of item
  rules).  rule: C ?S ==> ..., a fact that holds where C holds.  mark: where a rule that a
  declaration registers gives the item, its further premises and conclusion, and C ?S, or
  another item, gives its first premise (27 of CONCEPT_DESIGN_B_REASONING.md).  over: the
  structure term that the rule builds on the structure term of its premise, as an abstraction,
  its type variables TFree (Concept_Type.app); premise: the place in the list of the item that
  gives the premise, none where C ?S gives it, as it does for every item with further premises;
  rule: the rule, E ?S ==> R ==> D (over ?S), over being #3 (rule_parts thy rule), R the further
  premises of the item, kept for the activation; by_item_rule: the rule is an item rule, not one
  registered on views.
  The rule concludes a declared concept, so an item with a mark is never of the predicate
  concept.  instance: the item mentions an instance constant.  own: its item rule is
  registered.  parts: those of its rule (rule_parts), made at the declaration*)
type mark = {over: term, premise: int option, rule: thm, by_item_rule: bool};
type item =
  {rule: thm, mark: mark option, instance: bool, own: bool, parts: string * string * term};

(*What the forward half computes from the theory alone, each kept once made: the rows read under
  a name (activation_rules); whether a fact of a concept may fetch rows, and forward-use rules
  (28); the steps to the predicate concept on another term (31.5), by the concepts that name
  their keys; the extra items of a row read at a walked fact (31.2), by the row's proposition
  and the bridge's key, or the walked concept where there is none.  A traversal makes these
  tables for itself; the late passes walked together (late_rows, complete_layer) share one set
  (32.5)*)
type forward_memos =
 {rows_of: string -> {rule: thm, source: term, key: string * int} list,
  fetches: string -> bool * bool,
  base_steps: thm Symtab.table Unsynchronized.ref,
  extra_by_row: (int * item) list Symtab.table Termtab.table Unsynchronized.ref};

(*the constants at the heads on the way from the hole of over up to its top, the innermost first:
  for a mark on views, its views*)
fun mark_constants over =
  let
    fun walk t =
      (case Term.strip_comb t of
        (Const (c, _), args) =>
          (case find_first (fn a => Term.loose_bvar1 (a, 0)) args of
            SOME a => walk a @ [c]
          | NONE => [])
      | _ => []);
  in (case over of Abs (_, _, body) => walk body | _ => []) end;

(*over applied to u, the term variables of over apart from those of u*)
fun apply_over thy over u =
  Concept_Type.app thy (Logic.incr_indexes ([], maxidx_of_term u + 1) over) u;

(*of a rule C ?S ==> ... ==> D u: D, the concept of its conclusion, c its predicate, and u with
  ?S abstracted, the rule's type variables fixed*)
fun rule_parts thy rule =
  let
    val prop = Logic.unvarify_types_global (Thm.prop_of rule);
    val (_, _, v) = the (dest_fact thy (hd (Logic.strip_imp_prems prop)));
    val (D, c, u) = the (dest_fact thy (Logic.strip_imp_concl prop));
  in (D, c, Term.lambda v u) end;

(*the conclusion of a rule C ?S ==> ... on the structure term t, from the parts of the rule: its
  proposition, the rule's type variables matched against the type of t*)
fun rule_on thy (_, c, over) t =
  HOLogic.mk_Trueprop (Concept_Package.holds c (apply_over thy over t));

(*The list of a concept.  constants: the type of the structure of the concept, and the constants
  of the structure terms of the items with their types, the type variables of the declaration
  schematic: where that type is matched against the type of an activated structure, the
  constants have their types there.  None where a constant has a type variable that the type of
  the structure has not.  reach: under each concept, the places of the items without further
  premises with a mark by an item rule whose concept gives it along parent edges and views
  (Concept_Package.concepts_given), for what a goal of that concept expands (context_facts)*)
type activation =
 {items: item list, constants: (typ * (string * typ) list) option, reach: int list Symtab.table};

structure Activation = Theory_Data
(
  type T = activation Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.merge (K true);
);

fun activation_items thy C =
  (case Symtab.lookup (Activation.get thy) C of SOME {items, ...} => items | NONE => []);

(*the items of the list of D that a goal of the concept C expands, in the order of the list*)
fun reaching thy D C =
  (case Symtab.lookup (Activation.get thy) D of
    SOME {items, reach, ...} => map (nth items) (Symtab.lookup_list reach C)
  | NONE => []);

fun activation_list thy C =
  activation_items thy C
  |> map (fn {rule, mark, ...} =>
      {rule = Thm.transfer thy rule, mark = Option.map (mark_constants o #over) mark});

(*the item rules of C, in the order of its list*)
fun item_rules_of thy C = filter #own (activation_items thy C) |> map (Thm.transfer thy o #rule);

(*the names under which a fact of K fetches rows: K and its ancestors (31.4)*)
fun fetch_names thy K = K :: Concept_Package.ancestor_names thy K;

(*a new set of forward_memos; fetches K: some row, some forward-use rule under K or an ancestor*)
fun forward_memos ctxt : forward_memos =
  let
    val thy = Proof_Context.theory_of ctxt;
    val rows_of = Symtab.apply_unsynchronized_cache (activation_rules ctxt);
    val fetches =
      Symtab.apply_unsynchronized_cache (fn K =>
        let val names = fetch_names thy K
        in (exists (not o null o rows_of) names, exists (has_forward_use_rules thy) names) end);
  in
    {rows_of = rows_of, fetches = fetches, base_steps = Unsynchronized.ref Symtab.empty,
     extra_by_row = Unsynchronized.ref Termtab.empty}
  end;

(*the term of a fact K t at the type of the concept A, under which it fetches rows, none where
  there is none; the predicate concept is of every term*)
fun fetched_at thy (K, t) A =
  if A = K orelse A = Concept_Type.base_name thy then SOME t
  else Concept_Type.under_views_to thy (#owner (Concept_Type.the_info thy A)) t;

(*the structure term of premise 1 of a row, given by its proposition*)
fun facing_term thy prop = #3 (the (dest_fact thy (Logic.nth_prem (1, prop))));

(*What is matched where the row rule under the concept A is read at u, the term of the fact at
  the type of A: what the first gives of the row's proposition, against the second.  Under the
  predicate concept each is taken below the views of major parents*)
fun facing_terms thy A u rule =
  if A = Concept_Type.base_name thy then
    Concept_Package.base_premise_term thy (facing_term thy (Thm.prop_of rule)) u
    |> Option.map (pair (Concept_Type.below_major_views thy o facing_term thy))
  else SOME (facing_term thy, u);

(*the proposition of a rule at the instance at which the term of it that select gives is target;
  none where that term does not match*)
fun read_row thy select target rule =
  Concept_Type.match_at thy select target rule
  |> Option.map (fn (env, row) =>
    Term_Subst.instantiate (Concept_Type.instantiation env) (Thm.prop_of row)
    |> Envir.beta_eta_contract);


(* what reaches a forward-acting rule (32.5) *)

(*The heads of the structure terms of the facts of a concept from which a rule is reached: any,
  or these constants*)
datatype heads = Any_Head | Heads of string list;

fun join_heads (Any_Head, _) = Any_Head
  | join_heads (_, Any_Head) = Any_Head
  | join_heads (Heads cs, Heads cs') = Heads (Library.union (op =) cs cs');

fun has_head Any_Head _ = true
  | has_head (Heads cs) (SOME c) = member (op =) cs c
  | has_head (Heads cs) NONE = not (null cs);

(*A step from a fact on a term v to one on a term u keeps the term, or makes one whose head is
  not followed: the selector Simpset and the views may change it.  The heads before the step,
  from those after it*)
fun heads_before keeps hs =
  if keeps then hs else if has_head hs NONE then Any_Head else Heads [];

(*the steps (C, A, keeps) from a fact of C on S to a fact of an ancestor A, on the term at A's
  type, at which a fact of C fetches the rows under A (fetch_at); the predicate concept has no
  ancestors*)
fun ancestor_steps thy C =
  let val base = Concept_Type.base_name thy in
    if C = base then []
    else
      let val S = Free ("S", #scheme (Concept_Type.the_info thy C)) in
        Concept_Package.ancestor_names thy C |> map_filter (fn A =>
          if A = base then SOME (C, A, true)
          else
            Concept_Type.under_views_to thy (#owner (Concept_Type.the_info thy A)) S
            |> Option.map (fn u => (C, A, u aconv S)))
      end
  end;

(*The steps of the closure (32.5) besides those to ancestors: from a concept to the concept of
  each item of its list, keeping the term where the item is on ?S itself; from a name that rows
  are filed under to the concept of each row's conclusion, keeping the term where premise 1 and
  the conclusion are on one variable, but under the predicate concept, whose premise 1 is on the
  term at the base type.  Rows filed under a relation's predicate give none: a theory keeps no
  relation facts, and what is reached only through one is not completed*)
fun reach_steps thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val base = Concept_Type.base_name thy;
    fun item_steps C =
      activation_items thy C |> map (fn {parts = (D, _, over), ...} =>
        (C, D, (case over of Abs (_, _, Bound 0) => true | _ => false)));
    fun row_steps N =
      activation_rules ctxt N |> map_filter (fn {rule, ...} =>
        let val prop = Thm.prop_of rule in
          (case (dest_fact thy (Logic.nth_prem (1, prop)),
                 dest_fact thy (Logic.strip_imp_concl prop)) of
            (SOME (_, _, f), SOME (D, _, u)) =>
              SOME (N, D, N <> base andalso is_Var f andalso u aconv f)
          | _ => NONE)
        end);
    val listed = Symtab.keys (Activation.get thy);
    val steps =
      maps item_steps listed @ maps row_steps (activation_names thy);
    val concepts = distinct (op =) (listed @ map #2 steps);
  in steps @ maps (ancestor_steps thy) concepts end;

(*For a rule the heads, by concept, of the facts from which it is reached: its seeds, closed
  backwards under the steps.  The seeds: the concepts that the rows of a rule about an arbitrary
  structure are filed under, with the head that premise 1 asks there; the concept of the first
  premise of a forward-use rule, with the head of that premise*)
fun reach_of thy steps rule =
  let
    val ctxt = Proof_Context.init_global thy;
    val base = Concept_Type.base_name thy;
    fun heads_of f = (case Term.head_of f of Const (c, _) => Heads [c] | _ => Any_Head);
    fun row_seed L N =
      activation_rules ctxt N
      |> filter (fn {source, ...} => source aconv L)
      |> map (fn {rule = row, ...} =>
          (case (N = base, dest_fact thy (Logic.nth_prem (1, Thm.prop_of row))) of
            (false, SOME (_, _, f)) => heads_of f
          | _ => Any_Head))
      |> (fn [] => NONE | hs => SOME (N, foldl1 join_heads hs));
    val seeds =
      (case rule of
        Arbitrary_Rule L => map_filter (row_seed L) (activation_names thy)
      | Forward_Use_Rule L =>
          let val (C, _, f) = the (dest_fact thy (Logic.nth_prem (1, L)))
          in [(C, heads_of f)] end);
    fun lookup tab C = the_default (Heads []) (Symtab.lookup tab C);
    fun round tab =
      fold (fn (C, D, keeps) => fn (tab, changed) =>
          let
            val old = lookup tab C;
            val new = join_heads (old, heads_before keeps (lookup tab D));
          in if new = old then (tab, changed) else (Symtab.update (C, new) tab, true) end)
        steps (tab, false);
    fun fix tab = (case round tab of (tab', true) => fix tab' | (tab', false) => tab');
  in fix (Symtab.make seeds) end;

(*the head of a structure term that reach follows: a constant, or none known*)
fun head_name t = (case Term.head_of t of Const (c, _) => SOME c | _ => NONE);

(*Which of these rules, by their propositions, a fact of C on a term with the head h reaches:
  where the heads at C, or at an ancestor along its step, have h; NONE for a head not known.
  Wider than what a traversal reaches, but for what it reaches only through a relation fact
  (reach_steps): what is walked for nothing only costs time*)
fun reached_rules _ [] = K []
  | reached_rules thy rules =
  let
    val steps = reach_steps thy;
    val reaches = map (fn rule => (forward_acting_prop rule, reach_of thy steps rule)) rules;
    val at_concept = Unsynchronized.ref (Symtab.empty: (term * heads) list Symtab.table);
    fun heads_at C =
      (case Symtab.lookup (! at_concept) C of
        SOME hs => hs
      | NONE =>
          let
            fun lookup tab A = the_default (Heads []) (Symtab.lookup tab A);
            val ancestors = ancestor_steps thy C;
            fun via tab (_, A, keeps) h = join_heads (h, heads_before keeps (lookup tab A));
            val hs = reaches |> map (fn (L, tab) => (L, fold (via tab) ancestors (lookup tab C)));
          in Unsynchronized.change at_concept (Symtab.update (C, hs)); hs end);
  in
    fn (C, h) => heads_at C |> map_filter (fn (L, hs) => if has_head hs h then SOME L else NONE)
  end;

fun mentions P = Term.exists_Const (P o #1);
fun mentions_instance thy = mentions (is_some o Concept_Type.get_instance thy);

(*a value computed where it is first asked for: within one activation, or the theorem of a
  candidate that context_facts gives.  Not a lazy value: forcing one costs a promise, on every
  hand-over*)
fun once f =
  let val cell = Unsynchronized.ref NONE in
    fn () =>
      (case ! cell of
        SOME x => x
      | NONE => let val x = f () in cell := SOME x; x end)
  end;

(*What an activation records for the term that an item speaks about, and for the structure of
  the fact itself: its form, and whether what the selector Simpset makes of that form may depend
  on the context*)
type recorded = {form: unit -> term, dependent: unit -> bool};

(*The gate of an activation on an item with a mark.  over: that of the mark of the item.
  recorded: what the activation has recorded for the term that the premise of the rule of the
  mark speaks about.  The item is passed over where the activation can tell without forming the
  item that its form is what the rule of the mark gives on the form u recorded: nothing that
  the selector Simpset makes of u depends on the context, so, as argued, u stays the form of
  that term through the activation; and no entry of the selector Simpset rewrites at a term
  with a constant at its head that over builds around u, the arguments beside u included.
  Not covered, and accepted (2026-12-06): in the context where the item would be formed, the
  selector Simpset takes that term to another result than u.  Where u is what this selector
  Simpset made of that term within its step bound, that needs two rewrites on one term, one of
  them with a condition: the one with the condition fails on the way to u, the other takes its
  redex away, so that u has no trace of it, and the condition closes later in the activation.
  u is not such a form on a companion whose fact the step bound stopped, nor on a supplement of
  stopped work that a later traversal continues after the selector Simpset of the context has
  changed.
  An instance constant that the item or the structure of the fact mentions is below the views
  of the mark, in that term: where it is still in u, what it brings is asked of u; where a
  rewrite took it out on the way to u, the item can meet the case not covered*)
fun gate ctxt over ({form, dependent}: recorded) =
  not (dependent ()) andalso
  let
    val thy = Proof_Context.theory_of ctxt;
    val u = form ();
    val hole = Free (singleton (Name.variant_list (Term.add_free_names u [])) "u", fastype_of u);
    (*each term with a constant at its head that over builds around the hole
      (Concept_Type.fold_constant_heads); one under a binder of over cannot be asked, and
      refuses*)
    fun quiet t =
      let val t' = subst_free [(hole, u)] t
      in not (Term.is_open t') andalso not (Concept_Type.may_rewrite_at_head ctxt t') end;
  in forall quiet (Concept_Type.fold_constant_heads cons (apply_over thy over hole) []) end;

(*The fast step in front of the gate: whether an activation of a fact of the concept C may pass
  over every item that has a mark and mentions no instance constant, with no work on the item.
  recorded: of the structure t of the fact.  The list was made at the declaration over a free
  variable, and an item has its mark where the rule of the mark reached it there; the selector
  simprocs read a structure only through its skeleton where it holds no instance constant; what
  reads more needs one, which the conditions here exclude and these items do not mention.  So
  the mark of the declaration is the answer on t where the skeleton of t is a variable, nothing
  that the selector Simpset makes of t depends on the context, and no entry of the selector
  Simpset other than the selector simprocs has every constant of its left side among those of
  the list and of t*)
fun fast_step ctxt C ({form, dependent}: recorded) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val t = form ();
  in
    Concept_Type.skeleton_is_variable thy t andalso not (dependent ()) andalso
    (case Symtab.lookup (Activation.get thy) C of
      SOME {constants = SOME (T, consts), ...} =>
        let val tyenv = Sign.typ_match thy (T, fastype_of t) Vartab.empty in
          not (Concept_Type.other_rule_within ctxt
            (fold (fn (c, U) => cons (c, Envir.subst_type tyenv U)) consts
              (Term.add_consts t [])))
        end
    | _ => false)
  end;

(*What is settled of an item before the activation: the fast step passes it over; the gate
  does, on the records of its premise that the activation will have; it is formed, for it has
  no mark, a list is being declared or the gate refuses it; or the gate decides on the
  activation, where the record of its premise is made only there: by an item that is formed, or
  passed over above one.  The fast step never passes over an item that mentions an instance
  constant*)
datatype fate = Passed | Passed_By_Gate | Formed | By_Gate;

(*whether an activation outside a declaration may pass over the item: the one condition, which
  the fate of an item (fate_of) and the places that a goal expands (reach of declare_activation,
  read by context_facts) both ask*)
fun may_pass_over ({mark, ...}: item) = is_some mark;


(* what a context keeps beside its entries *)

(*A piece of work that the limit has stopped (4A.5): a node with the step that the limit
  refused it.  key: that of the node.  size: that of the fact that first recorded the work,
  kept through continuations, by which the work is as large as that fact allows, whoever
  continues it.  recorder: the key of the fact that came in for the traversal which recorded
  the piece; or a declaration of the theory, which left the piece that the context has taken
  in.  names: the entries under which the piece is named; a node that meets one of them
  continues the piece.  Only a call without a mask leaves pieces*)
type stopped_step = (Form.fact, loop_chain) step;

datatype recorder = By_Fact of term | By_Declaration;

fun eq_recorder (By_Fact t, By_Fact t') = t aconv t'
  | eq_recorder (By_Declaration, By_Declaration) = true
  | eq_recorder _ = false;

type stopped =
 {key: term, step: stopped_step, size: int, recorder: recorder, names: Termset.T};

(*one piece: the same step on the same proposition, the same recorder*)
fun same_stopped (piece: stopped, piece': stopped) =
  step_kind (#step piece) = step_kind (#step piece') andalso
  #key piece aconv #key piece' andalso eq_recorder (#recorder piece, #recorder piece');

(*the identity of a piece, as the theory keeps pieces*)
fun piece_id ({step, key, ...}: stopped) = (step_kind step, key);

val eq_id = eq_pair (op =) (op aconv);

(*a piece that a declaration of the theory left*)
fun of_theory ({recorder, ...}: stopped) = eq_recorder (recorder, By_Declaration);

fun add_names names ({key, step, size, recorder, names = names'}: stopped) : stopped =
  {key = key, step = step, size = size, recorder = recorder,
   names = Termset.merge (names', names)};

(*a step in the shape that the theory keeps, with the theorems that it has: for covers*)
fun kept_shape (step: stopped_step) : kept_step =
  map_step I Form.thm_of (K (K ())) (K (K ())) step;

(*a step that the theory keeps as a context has it: its theorems transferred to thy, its facts in
  the forms that they were kept in.  The theory keeps no chain of the loop detection: a kept step
  of rules starts a new chain*)
fun context_step thy ctxt (step: kept_step) : stopped_step =
  map_step (Thm.transfer thy) (Form.formed ctxt o Thm.transfer thy)
    (fn th => K (Loop.start (Thm.prop_of th)))
    (fn fact => K (Loop.start (Thm.prop_of (Form.thm_of fact)))) step;

(*The propositions that have gone through the first stage in a context (4A.4), by their keys:
  that of a concept fact, any other proposition in beta-eta normal form with canonical
  variables.  A fact that came in and below which the limit has left work is capped at that
  limit, and keeps what its context had before it was taken apart: its contextual part, the
  sources kept beside it, which the rule at the put reads (4.0 and 4.2 of
  block_deletion_plan.md), and its work.  A key has one note usable everywhere, written by a
  call without a mask, or one note for each premise of the simplifier that took the proposition
  apart*)
datatype status =
  Not_Capped
| Capped of
   {limit: int, entries: table, sources: (stored * sources) Key_Entries.T Symtab.table,
    seen: status masked Termtab.table, stopped: stopped list, taken_in: Piece_Ids.set};

(*stopped: in the order in which the pieces were recorded.  taken_in: the pieces of the theory
  that have come into the context, each once: taken in where a node met an entry under which the
  piece is named, or begun where the step of a node was its step.  One that the context has
  taken in and no longer keeps is begun*)
structure Destruction = Proof_Data
(
  type T = {seen: status masked Termtab.table, stopped: stopped list, taken_in: Piece_Ids.set};
  fun init _ = {seen = Termtab.empty, stopped = [], taken_in = Piece_Ids.empty};
);

fun map_seen f =
  Destruction.map (fn {seen, stopped, taken_in} =>
    {seen = f seen, stopped = stopped, taken_in = taken_in});
fun map_stopped f =
  Destruction.map (fn {seen, stopped, taken_in} =>
    {seen = seen, stopped = f stopped, taken_in = taken_in});
fun map_taken_in f =
  Destruction.map (fn {seen, stopped, taken_in} =>
    {seen = seen, stopped = stopped, taken_in = f taken_in});

(*the work of a context, which an internal call starts without and gives back: the pieces that it
  keeps, and the pieces of the theory that it has taken in*)
fun stopped_work ctxt =
  let val {stopped, taken_in, ...} = Destruction.get ctxt in (stopped, taken_in) end;
fun put_stopped_work (stopped, taken_in) =
  Destruction.map (fn {seen, ...} => {seen = seen, stopped = stopped, taken_in = taken_in});
val no_stopped_work = ([]: stopped list, Piece_Ids.empty);

(*for tests: the pieces of the theory that the context has taken in*)
fun taken_pieces ctxt = Piece_Ids.keys (#taken_in (Destruction.get ctxt));

(*what the set says of a key to a call with this mask*)
fun noted ctxt mask seen key = Option.mapPartial (serving ctxt mask) (Termtab.lookup seen key);

fun add_note mask (key, status) seen =
  Termtab.update (key, add_masked (mask, status) (Termtab.lookup seen key)) seen;

(*The notes of new that are not those of old: what work on old wrote.  An unchanged note must
  not be among them, as it would go over a newer one (merge_note); that it is not the object
  that old has does not tell a change, since a garbage collection may copy an object twice.
  A fact capped is taken apart again only at a higher limit, and alternatives are only added*)
fun changed_notes old new =
  let
    fun unchanged (Unmasked Not_Capped, Unmasked Not_Capped) = true
      | unchanged (Unmasked (Capped {limit = m, ...}), Unmasked (Capped {limit = n, ...})) = m = n
      | unchanged (Masked alts, Masked alts') = length alts = length alts'
      | unchanged _ = false;
  in
    Termtab.fold (fn (key, note) =>
      (case Termtab.lookup old key of
        SOME note' => if unchanged (note, note') then I else cons (key, note)
      | NONE => cons (key, note))) new []
  end;

(*a note that work done elsewhere wrote, merged as add_note puts its alternatives*)
fun merge_note (key, note) seen =
  let
    val alts =
      (case note of
        Unmasked status => [(NONE, status)]
      | Masked alts => map (fn (status, mask) => (SOME mask, status)) alts);
    val merged = fold (fn alt => SOME o add_masked alt) alts (Termtab.lookup seen key);
  in Termtab.update (key, the_default note merged) seen end;

(*for tests: the keys of the facts that are capped, each with its limit; the stopped work,
  each piece by the key of its proposition with the entries under which it is named*)
fun destruction_state ctxt =
  let val {seen, stopped, ...} = Destruction.get ctxt in
    {capped =
       Termtab.fold (fn (key, note) =>
         (case usable ctxt note of SOME (Capped {limit, ...}) => cons (key, limit) | _ => I)) seen [],
     stopped = map (fn {key, names, ...} => (key, Termset.dest names)) stopped}
  end;

(*the entries of a concept fact: what its step into the table puts or meets*)
fun entries_of ctxt fact = map (entry_prop o #fact) (strengthened ctxt (fact, Unsafe));

(*what the set says of a concept fact to a call with this mask (4A.4).  A fact recorded as not
  capped counts as absent while work is named under an entry of it: it goes through the first
  stage once more, and so comes to that work*)
fun status_of ctxt mask fact =
  (case noted ctxt mask (#seen (Destruction.get ctxt)) (entry_prop fact) of
    SOME Not_Capped =>
      (case #stopped (Destruction.get ctxt) of
        [] => SOME Not_Capped
      | work =>
          if exists (fn entry => exists (fn piece => Termset.member (#names piece) entry) work)
            (entries_of ctxt fact)
          then NONE else SOME Not_Capped)
  | status => status);


(* the parts of a fact, to a traversal *)

(*a rule with its first premise matched against the conclusion of a theorem, the theorem put in
  its place: the premises of the theorem first, then the other premises of the rule.  No rule
  given here has !! or ==> at the top of its first premise, which is matched as it is.  The match
  binds only the variables of the rule, whose indexes lie above those of the theorem; the
  composition has nothing left to unify, so the variables of the theorem stay.  Of premises that
  are the same the first stays: A ==> A ==> B is the fact A ==> B, and a rule that puts its own
  premise again would else give a new proposition at every use*)
fun elim_first ctxt rule th =
  let
    val rule' = Thm.incr_indexes (Thm.maxidx_of th + 1) rule;
    val major = Drule.strip_imp_concl (Thm.cprem_of rule' 1);
    val pat =
      if Envir.beta_eta_contract (Thm.term_of major) aconv Thm.term_of major then major
      else Thm.rhs_of (Drule.beta_eta_conversion major);
    val cinst = Thm.match (pat, Thm.transfer_cterm' ctxt (Thm.cconcl_of th));
  in
    Thm.bicompose (SOME ctxt) {flatten = false, match = true, incremented = true}
      (false, th, Thm.nprems_of th) 1 (instance_at cinst rule')
    |> Seq.hd |> normal ctxt |> Tactic.distinct_subgoals_tac |> Seq.hd
  end;

(*the rule of a mark, E ?S ==> R ==> D (over ?S), on the term w: E w ==> R ==> D (over w),
  with w for ?S in R too*)
fun mark_rule_at ctxt rule w =
  let val thy = Proof_Context.theory_of ctxt in
    Concept_Type.match_at thy (#3 o the o dest_fact thy o curry Logic.nth_prem 1) w rule
    |> the |-> instance_of ctxt
  end;

(*The concept facts of the context that a fact of the concept C may follow from along parent
  edges and views (Concept_Package.gives_concept), newest first, each where its mask holds: a
  fact as it came in before its form.  premises: the facts that have premises; else those that
  have none.  stated: the stated facts (rows); else the facts given, less those whose key has a
  usable stated row; and, among those without premises, in front of each fact whose list reaches
  C through items without further premises that an item rule marks (reaching), stated or given,
  those items on its form, the last of the list first: an activation may have passed over them
  (may_pass_over).  An item whose proposition has a usable row of its own is not given again.
  Each as its proposition with its theorem, made where it is asked for.  Looked up at the goal: a
  fact that comes in is filed under its own concept alone*)
fun context_facts {stated, premises} ctxt C =
  let
    val thy = Proof_Context.theory_of ctxt;
    val {facts, by_concept, ...} = context_facts_part ctxt;
    val offered = Option.mapPartial (usable ctxt);
    fun rows_at key = the_default no_rows (Term2tab.lookup facts key);
    fun usable_row key =
      let val rows = rows_at key
      in (case offered (#stated rows) of NONE => offered (#derived rows) | th => th) end;
    fun row_candidate th = let val th' = Thm.transfer' ctxt th in (Thm.prop_of th', K th') end;
    (*the items on the theorem th of the form of a fact of D, the last of the list first*)
    fun expanded items th =
      let val (_, _, t) = the (dest_fact thy (Thm.prop_of th)) in
        rev items |> map_filter (fn ({rule, parts, ...}: item) =>
          let
            val prop = rule_on thy parts t;
            val P = canonical prop;
          in
            if is_some (usable_row (P, P)) then NONE
            else
              SOME (prop,
                once (fn () => elim_first ctxt (Thm.transfer thy rule) (Thm.transfer' ctxt th)))
          end)
      end;
    fun own_row stated' key =
      if stated' <> stated then NONE
      else
        let val rows = rows_at key in
          if stated then offered (#stated rows)
          else if is_some (offered (#stated rows)) then NONE
          else offered (#derived rows)
        end;
    fun candidates (_, (D, given, items, stated', key as (F, _))) (expanded_forms, cs) =
      let
        val (expanded_forms', items_there) =
          if null items orelse Termset.member expanded_forms F then (expanded_forms, [])
          else
            (case usable_row (F, F) of
              SOME th => (Termset.insert F expanded_forms, expanded items th)
            | NONE => (expanded_forms, []));
        val own = if given then Option.map row_candidate (own_row stated' key) else NONE;
      in (expanded_forms', the_list own @ rev items_there @ cs) end;
  in
    Symtab.fold (fn (D, entries) =>
      let
        val given = Concept_Package.gives_concept thy D C;
        val items = if stated orelse premises then [] else reaching thy D C;
      in
        (given orelse not (null items)) ?
          fold (fn (n, (stated', key as (F, _))) =>
            Logic.no_prems F <> premises ? cons (n, (D, given, items, stated', key))) entries
      end)
      by_concept []
    |> sort (rev_order o int_ord o apply2 #1)
    |> (fn entries => fold candidates entries (Termset.empty, []))
    |> #2 |> rev
  end;

(*the readings of a concept premise as a fact: the premise as a rule, its parameters schematic,
  as it states its conclusion and as strengthening makes it*)
fun premise_readings ctxt cprem =
  (case Form.of_thm ctxt (normal ctxt (Thm.trivial cprem)) of
    SOME premise => map #fact (strengthened ctxt (premise, Unsafe))
  | NONE => []);

(*an entry is an instance of a reading: of its conclusion, under premises that the entry has*)
fun instance_of_reading thy entry reading =
  let
    val th = Form.thm_of entry;
    val rule =
      Logic.incr_indexes ([], Thm.maxidx_of th + 1) (Thm.prop_of (Form.thm_of reading));
  in
    (case
      try (Pattern.match thy (Logic.strip_imp_concl rule, Thm.concl_of th))
        (Vartab.empty, Vartab.empty)
     of
      SOME env =>
        subset (op aconv)
          (map (Envir.beta_eta_contract o Envir.subst_term env) (Logic.strip_imp_prems rule),
           Thm.prems_of th)
    | NONE => false)
  end;

(*A concept fact whose step into the table puts only what its own concept premises give: each
  entry that strengthening makes of it is an instance of a reading of one of them*)
fun given_by_premise ctxt fact =
  let val thy = Proof_Context.theory_of ctxt in
    (case
      maps (premise_readings ctxt)
        (filter (is_concept_premise thy o Thm.term_of) (Thm.cprems_of (Form.thm_of fact)))
     of
      [] => false
    | readings =>
        forall (fn {fact = entry, ...} => exists (instance_of_reading thy entry) readings)
          (strengthened ctxt (fact, Unsafe)))
  end;

(*What a step of a traversal gives, as a part.  A concept fact that its own concept premises
  give is nothing: wherever such a premise holds, it gives the fact and all that comes of it.
  The fact that comes in, and what it is opened into, is read by leaf_of*)
fun step_leaf ctxt th =
  (case leaf_of ctxt th of
    Concept_Fact fact => if given_by_premise ctxt fact then Nothing else Concept_Fact fact
  | leaf => leaf);

(*the key of a part in the set and among the propositions taken apart*)
fun leaf_key th (Concept_Fact fact) = entry_prop fact
  | leaf_key th _ = canonical (Thm.prop_of th);

(*the conditions of the instance that makes a structure, as theorems of concept u, where u is
  made by an instance that has such theorems*)
fun instance_destructions thy u =
  (case Term.head_of u of
    Const (c, _) =>
      (case Concept_Package.instance_facts thy c of
        SOME {destructions, ...} => map #2 destructions
      | NONE => [])
  | _ => []);

(*the heads of two structures are the same: a constant is its name (4A.1)*)
fun same_head (Const (c, _), Const (c', _)) = c = c'
  | same_head (t, t') = t aconv t';


(* the messages of the trace *)

fun trace ctxt lines =
  if Config.get ctxt extraction_trace then warning (cat_lines (lines ())) else ();

fun pieces_of_work 1 = "1 piece of work" | pieces_of_work n = string_of_int n ^ " pieces of work";

(*the line for the user where the limit has stopped a traversal*)
fun limit_line limit =
  "concept extraction stopped at its limit (concept_extraction_limit = " ^ string_of_int limit ^
  "): some concept facts may be missing. Please prove the ones you need with the attribute \
  \extract_concepts";

(*a proposition in one line of a message; cut after 100 symbols, with the number of all*)
fun one_line ctxt t =
  let
    val s =
      Syntax.pretty_term ctxt t |> Pretty.unformatted_string_of |> Protocol_Message.clean_output;
    val cs = Symbol.explode s;
  in
    if length cs <= 100 then s
    else implode (take 100 cs) ^ "\<dots> (" ^ string_of_int (length cs) ^ " symbols)"
  end;

(*a rule in a message: its name as the context prints it, or its proposition where it has
  none*)
fun rule_name ctxt (name, prop) =
  if Thm_Name.is_empty name then quote (one_line ctxt prop)
  else Global_Theory.print_thm_name ctxt name;

(*The lines of a message on the fact root, read in ctxt, with the first n of the loops that the
  detection has stopped in its traversal: each with its round as it ran, and with the
  propositions from which the round repeats for ever and what it makes of them.  premise: at
  the declaration of a concept, the premise that the package has put in front of each statement;
  the statement and the round are shown without it*)
fun loop_lines premise n (ctxt, (root, found: found_loop list)) =
  let
    val line = one_line ctxt;
    val shown =
      (case premise of
        NONE => line
      | SOME premise => fn t =>
          line (Logic.list_implies
            (remove (op aconv) premise (Logic.strip_imp_prems t), Logic.strip_imp_concl t)));
    (*a round that changes types only prints its two propositions alike: what becomes of each
      type variable*)
    fun types (domain, image) =
      if line domain <> line image then []
      else
        (Vartab.dest (#1 (Pattern.first_order_match (Proof_Context.theory_of ctxt)
            (domain, image) (Vartab.empty, Vartab.empty)))
          handle Pattern.MATCH => [])
        |> map_filter (fn (a, (S, T)) =>
            let val show = quote o Syntax.string_of_typ ctxt in
              if T = TVar (a, S) then NONE
              else SOME ("    the type " ^ show (TVar (a, S)) ^ " becomes " ^ show T)
            end);
    fun block ({domain, image, start, round}: found_loop) =
      "  the round:" :: ("    " ^ shown start) ::
      map (fn {label, prop, ...} =>
        "    by " ^
          (case label of
            By_Rule named => rule_name ctxt named
          | By_Definition C => "the definition of " ^ quote (Proof_Context.extern_const ctxt C)) ^
          ": " ^ shown prop) round @
      ("  in general: " ^ quote (line domain) ^ " becomes " ^ quote (line image)) ::
      types (domain, image);
  in
    ("  " ^ (if is_some premise then "statement" else "fact") ^ ": " ^ shown root) ::
    maps block (take n found)
  end;

(*the message of the loops stopped in the traversals of these facts, each fact with the context
  of its traversal and with its loops, one or more: all of them counted, the first three shown,
  each under its fact; premise: as for loop_lines*)
fun loop_message premise facts =
  let
    fun shown n ((fact as (_, (_, found))) :: rest) =
          if n <= 0 then [] else loop_lines premise n fact @ shown (n - length found) rest
      | shown _ [] = [];
    val k = fold (fn (_, (_, found)) => fn n => length found + n) facts 0;
    val more = k - 3;
  in
    cat_lines
     ((if k = 1 then
         "concept extraction stopped a loop of rules after one round: repeated, the round \
         \below would make larger and larger facts without end"
       else
         "concept extraction stopped loops of rules after one round, at " ^ string_of_int k ^
         " places: repeated, each round below would make larger and larger facts without end") ::
      shown 3 facts @
      (if more > 0 then
         ["  and " ^ string_of_int more ^ (if more = 1 then " more place" else " more places")]
       else []))
  end;

(*the loops of each fact said where a command of the user is seen; premise: as for
  loop_lines*)
fun warn_loops ctxt premise loops =
  if Context_Position.is_visible ctxt then
    List.app (fn loop => warning (loop_message premise [(ctxt, loop)])) loops
  else ();

(*said once each time facts are handed over, where a command of the user is seen: for the
  facts that come in together, for the one theorem of an attribute, for the one rule of a
  registration; for each completion that is taken apart; and for a late pass (warn_walks)*)
fun warn_stopped ctxt stopped =
  if stopped andalso Context_Position.is_visible ctxt then
    warning (limit_line (Config.get ctxt extraction_limit))
  else ();

(*What the walks of a late pass (32.5) have to say, said once for all of them, where a command
  of the user is seen (13.4 of CONCEPT_DESIGN_B_REASONING.md): each walk with the context in
  which its facts are read, the loops of each fact, and whether the limit has stopped it*)
fun warn_walks ctxt walks =
  let val loops = maps (fn (ctxt', (found, _)) => map (pair ctxt') found) walks in
    if null loops orelse not (Context_Position.is_visible ctxt) then ()
    else warning (loop_message NONE loops);
    warn_stopped ctxt (exists (#2 o #2) walks)
  end;

(* a traversal *)

(*the size of a proposition: its symbols, premises included*)
fun size_of th = Term.size_of_term (Thm.prop_of th);

(*the nodes whose proposition was taken apart, by class (4A.1): a fact of the first stage; an
  activation result whose head the simplification has changed; one whose head it has left*)
datatype class = First | Changed | Unchanged;

fun class_of ({changed, ...}: 'fact further) = if changed then Changed else Unchanged;

(*the class under which a step marks its proposition as taken apart*)
fun step_class (Further_Work work) = class_of work
  | step_class _ = First;

(*rules that a traversal has applied on the way to a fact, the latest first, each with the name
  of its registration, empty where it had none*)
type way = {thm: thm, name: Thm_Name.T} list;

type node =
 {id: int,
  parent: int option,
    (*the node above it, which a refusal below it caps too (above): the node whose rule or
      instance gave it, the fact of which it is a part, or the node whose step it goes on from*)
  thm: thm, leaf: leaf, key: term,
  chain: term list,      (*the entries of the concept facts on its chain, across activations*)
  path: bool Symtab.table Termtab.table,
    (*by term, the concepts of the facts met on its path before it, with their ancestors that
      the definitions give: what a fetch (fetch_at) skips (31.4 of
      CONCEPT_DESIGN_B_REASONING.md); each with whether the forward-use rules under it count as
      asked (fetch_at)*)
  way: way,
    (*the rules by which its theorem is made from the fact that came in, or from one that the
      context had: extraction rules, forward-use rules among them; and introduction rules about
      an arbitrary structure whose D s holds there without premises (run_extra).  Nothing here
      reads it: it goes out with what is put*)
  inherited: Termset.T,  (*the names of the piece to whose continuation it belongs*)
  table: int,            (*its table of propositions taken apart*)
  derived: bool,         (*by a rule or from an instance*)
  stated: bool,          (*the fact that came in, or a part of it*)
  root: bool,           (*the fact that came in*)
  at_place: bool};      (*not an entry of the first stage*)

(*what waits for the end of a round*)
datatype scheduled =
  (*an activation result that needs more than its list*)
  Result of {node: node, work: Form.fact further}
  (*a node has met an entry: the pieces named under the entry are to be continued*)
| Continue of {pieces: stopped list, at: node, entry: term}
| At_Place of node * Form.fact
  (*a product of a forward-use rule (28), for the first stage of the coming round*)
| Product of node;

(*The path of a node (31.4 of CONCEPT_DESIGN_B_REASONING.md): by the term below the views of
  major parents, the concepts of the facts met, the items before it in its activation among
  them (activate), each with its ancestors that the definitions give.  asked: whether the
  forward-use rules under these names count as asked (fetch_at)*)
fun path_add thy asked (C, t) =
  Termtab.map_default (Concept_Type.below_major_views thy t, Symtab.empty)
    (fold (fn A => Symtab.map_default (A, asked) (fn asked' => asked' orelse asked))
      (C :: Concept_Package.ancestor_names thy C));
fun path_has thy path (C, t) =
  (case Termtab.lookup path (Concept_Type.below_major_views thy t) of
    SOME concepts => Symtab.defined concepts C
  | NONE => false);
fun path_asked thy path (C, t) =
  (case Termtab.lookup path (Concept_Type.below_major_views thy t) of
    SOME concepts => Symtab.lookup concepts C = SOME true
  | NONE => false);

(*For the rules K (V ?x) ==> ... that a concept fact K t gives, A and B the concepts owning the
  types of t and of b, b being t below the views of major parents at its head, V the views from b
  to t: the Free x of the type scheme of B, V x, and the fact K (V x) assumed; and the function
  that discharges the assumption from a rule made of it.  On that scheme, as fill_concept_premise
  fills a premise there*)
fun assume_concept_fact ctxt (K, A, B) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val x = Free ("x", #scheme (Concept_Type.the_info thy B));
    val t = the (Concept_Type.under_views_to thy A x);
    val given = Thm.cterm_of ctxt (HOLogic.mk_Trueprop (Concept_Package.holds K t));
  in ((x, t, Thm.assume given), Thm.implies_intr given #> Drule.export_without_context) end;

(*concept v from a concept fact on the major chain of v*)
fun base_from ctxt v fact =
  let
    val base = Concept_Type.base_name (Proof_Context.theory_of ctxt);
    val rule =
      Thm.trivial (Thm.cterm_of ctxt
        (HOLogic.mk_Trueprop (Concept_Package.holds base (Var (("M", 0), fastype_of v)))));
  in the (Concept_Package.fill_concept_premise ctxt 1 rule fact) end;

(*The fact root, in beta-eta normal form and without outer quantifiers, is taken apart in ctxt0.
  limit: of its count, and by how many symbols a proposition may be larger than the fact; the
  steps at the fact itself (stated), on its own fact, begin whatever the limit (13.2).
  recorder: the key of the fact.  own_variables: the variables of a rule that is registered in
  a theory, fixed for this traversal; a fact on such a variable is put and not activated: where
  the rule is used the variable is schematic, and a proof that has the same theorem makes
  nothing of such a fact.  declaring: the traversal makes an activation list; every item of the
  lists that it uses is put, and strengthening replaces nothing.  record_met: the traversal is
  at the level of a theory (at_theory_level); an entry that it reaches is recorded as put also
  where the table has it already, so that the theory knows all that the fact gives (the sources
  of an entry, 2.3 of the entry plan); inside a proof such an entry is left out.  stored: the
  traversal comes to the work that the limit has stopped at declarations of the theory.  late: a
  late pass (32.5): the root, one entry, is neither visited, counted, put nor taken apart, and
  its own list is a road; new: the rules that the pass is for; known: the propositions that a
  road does not follow; reach: the rules, of new and perhaps others, that a concept on a term
  reaches (reached_rules); memos: its tables of the forward half (forward_memos); both shared by
  the late passes walked together.  It gives the new context, the entries put, each with the way
  to it (node), what rules and instances have given of the fact, whether the limit has left work
  below the fact (4A.4), and the loops that were stopped*)
fun traverse
    {limit, safe_intro, mask, recorder, own_variables, declaring, record_met, stored, late}
    root ctxt0 =
  let
    val thy = Proof_Context.theory_of ctxt0;
    val kept = if stored then theory_work thy else no_work;
    (*whether the theory records a forward-acting rule: there are rules to fetch (31.4), and an
      entry may be there only by the rules of the two kinds (only_by_rules)*)
    val forward = not declaring andalso has_forward_acting_rules thy;
    fun on_own_term t =
      (case Term.head_of t of
        Free (x, _) => member (op =) own_variables x
      | _ => false);
    val on_own_form = on_own_term o Form.structure_term;
    val on_own_variable = on_own_form o Form.conclusion;
    (*the items of the list of the concept of a fact, each with its place in the list*)
    fun items_on fact =
      map_index I (activation_items thy (Form.concept (Form.conclusion fact)));

    (* what the traversal changes *)

    val context = Unsynchronized.ref ctxt0;
    val count = Unsynchronized.ref 0;
    (*The items of the lists of the entries to activate (activates) that are not passed over
      before the activation (will_form), which count only once they are formed (activate):
      to_form, the sum of what waits, by the propositions of the entries.  So to_form is never
      below what the activations will form and count, and above it only by the items that the
      gate passes over at the activation.
      An entry is taken in where its fact appears (count_fact) and where the further work that
      gives it as a supplement begins (further_work).  It is let go at the end of its activation
      (activate), and where an activation result puts it first (store): its whole list is then
      not activated, and as a supplement it is taken in afresh; where it is there only by the
      rules of the two kinds (activates), a fact of the first stage that reaches it later takes
      it in afresh too (visit_entries).  At the end of the activations of a round nothing waits
      any more*)
    val to_form = Unsynchronized.ref 0;
    val to_form_by_entry = Unsynchronized.ref (Termtab.empty: int Termtab.table);
    fun will_form_at prop n =
      (Unsynchronized.change to_form_by_entry (Termtab.map_default (prop, 0) (fn m => m + n));
       to_form := ! to_form + n);
    fun let_go_at prop =
      (case Termtab.lookup (! to_form_by_entry) prop of
        SOME n =>
          (Unsynchronized.change to_form_by_entry (Termtab.delete prop); to_form := ! to_form - n)
      | NONE => ());
    (*the estimate of an activation of the forward half: n items will be formed; they wait in the
      estimate while it runs, and are let go after it (31.5)*)
    fun within_estimate n run = (to_form := ! to_form + n; run (); to_form := ! to_form - n);
    fun full () = ! count + ! to_form >= limit;
    (*by table of propositions taken apart, the size of its fact: that of the root, or, for a
      table of its own (new_table), the size it was made with: in a piece's continuation the
      piece's size; where a node's step is that continuation, the larger of the node's size and
      the piece's*)
    val fact_sizes = Unsynchronized.ref (Inttab.make [(0, size_of root)]);
    fun fact_size ({table, ...}: node) = the (Inttab.lookup (! fact_sizes) table);
    (*a step may begin: the count, with what waits (to_form), is below the limit, and the theorem
      that the step is applied to is not more than the limit larger than its fact, whose size is
      given.  A step at the fact itself begins whatever this says (visit_relation,
      visit_entries, fetch_at, continue)*)
    fun fits size n = not (full ()) andalso n <= size + limit;
    fun may_begin size step = fits size (size_of (step_thm Form.thm_of step));

    (*what the records of an activation start from: a term, which is its form, and whether what
      the selector Simpset makes of it may depend on the context*)
    fun of_term u : recorded =
      {form = K u, dependent = once (fn () => Concept_Type.may_depend_on_context ctxt0 u)};
    (*the record of what the rule of a mark gives on the term of its premise: the premise's
      dependent carries over, as the gate has refused every entry of the selector Simpset other
      than the selector simprocs at what over builds*)
    fun above over ({form, dependent}: recorded) : recorded =
      {form = once (fn () => apply_over thy over (form ())), dependent = dependent};
    (*For the activation of fact: the record of its structure term; the fate of each item of the
      list of its concept, by its place; and the record of an item passed over before the
      activation, where its premise has one.  The gate is settled here for an item whose premise
      has its record before the activation: the fact, or an item passed over on such a record,
      the fast step's included; these records are what the activation records, and no item is
      formed for them.  It is left to the activation where the record of the premise is made
      only there: by an item that is formed, or passed over above one.  The one place that
      settles it, made once in a traversal for each form, for the activation (activate) and for
      what waits until it (will_form)*)
    val fates =
      Unsynchronized.ref
        (Termtab.empty:
          (recorded * (int * item -> fate) * (int -> recorded option)) Termtab.table);
    fun fate_of form =
      (case Termtab.lookup (! fates) (Form.prop form) of
        SOME settled => settled
      | NONE =>
          let
            val record = of_term (Form.structure_term form);
            val fast = once (fn () => fast_step ctxt0 (Form.concept form) record);
            val items = activation_items thy (Form.concept form);
            val settled_at =
              Unsynchronized.ref (Inttab.empty: (fate * recorded option) Inttab.table);
            fun settle (i, item as {instance, mark, ...}: item) =
              (case Inttab.lookup (! settled_at) i of
                SOME s => s
              | NONE =>
                  let
                    val s =
                      if declaring orelse not (may_pass_over item) then (Formed, NONE)
                      else
                        let val {over, premise, ...} = the mark in
                          if not instance andalso fast () then
                            (Passed, Option.map (above over) (premise_record premise))
                          else
                            (case premise_record premise of
                              NONE => (By_Gate, NONE)
                            | SOME r =>
                                if gate ctxt0 over r then (Passed_By_Gate, SOME (above over r))
                                else (Formed, NONE))
                        end;
                  in Unsynchronized.change settled_at (Inttab.update (i, s)); s end)
            and premise_record NONE = SOME record
              | premise_record (SOME j) = #2 (settle (j, nth items j));
            val settled = (record, #1 o settle, fn i => #2 (settle (i, nth items i)));
          in Unsynchronized.change fates (Termtab.update (Form.prop form, settled)); settled end);
    (*what waits until an activation on the form of the entry fact' on these items: the items
      that it does not pass over before the activation, those left to it included*)
    fun will_form form items =
      let
        val fate = #2 (fate_of form);
        fun passed place = member (op =) [Passed, Passed_By_Gate] (fate place);
      in length (filter_out passed items) end;

    (* the detection of loops of extraction rules *)

    (*what the detection finds in this traversal; the chain of steps by extraction rules that
      led to a node since the last step of another kind, by the id of the node: a node without
      one begins its chain; the loops stopped, the latest first*)
    val run = Loop.new_run ();
    val chains = Unsynchronized.ref (Inttab.empty: loop_chain Inttab.table);
    val loops = Unsynchronized.ref ([]: found_loop list);
    (*the nodes at whose own facts a rule was withheld, or the forward-use rules were not asked,
      as the table had the entry (visit_entries): none of them goes into the set (complete), so
      that the fact handed over again gives the next round*)
    val withheld_at = Unsynchronized.ref (Inttab.empty: Inttab.set);
    fun chain_of ({id, thm, ...}: node) =
      (case Inttab.lookup (! chains) id of
        SOME chain => chain
      | NONE =>
          let val chain = Loop.start (Thm.prop_of thm)
          in Unsynchronized.change chains (Inttab.update (id, chain)); chain end);

    (*Whether a rule that is about to be applied at a node is withheld there: it would repeat
      a loop (Loop.find_loop), and its step, the first of the round, put a node above what
      grows inside the terms of the fact, unless another step of the round joined what grows
      with other terms and this one did not; or no step of the round put such a node, as in a
      round that grows only in types, in premises or in the implications at the top.  Otherwise
      the rule is applied, and the round is cut at the step that did.  Where the round cannot
      be followed so, the rule is withheld*)
    fun looping_at (nd: node) chain key =
      let
        fun withheld loop =
          (case Loop.round_origins thy loop of
            SOME {writers, joiners} =>
              let
                fun withholdable i =
                  (case #label (nth (#round loop) (i - 1)) of
                    By_Rule _ => true | By_Definition _ => false);
                val writers' = filter withholdable writers;
                val joiners' = filter withholdable joiners;
              in
                (member (op =) writers' 1 andalso
                  (null joiners' orelse member (op =) joiners' 1)) orelse null writers'
              end
          | NONE => true);
        (*a larger proposition is one that the limit refuses*)
        val bound = fact_size nd + limit;
      in
        (case
          Loop.find_loop (! context) run {bound = bound, accept = withheld} chain key
         of
          SOME loop => (Unsynchronized.change loops (cons loop); true)
        | NONE => false)
      end;

    fun looping nd ({key, ...}: extraction) = looping_at nd (chain_of nd) (#2 key);

    val ids = Unsynchronized.ref 0;    (*of nodes and of tables*)

    (*a table of its own, with the size given*)
    fun new_table size =
      let val table = Unsynchronized.inc ids
      in Unsynchronized.change fact_sizes (Inttab.update (table, size)); table end;

    (*by table: the propositions taken apart with the node that took each, and the concept
      facts that have appeared, of which only a first appearance counts (4A.3)*)
    val taken =
      Unsynchronized.ref (Inttab.empty: (class * int) list Termtab.table Inttab.table);
    val appeared = Unsynchronized.ref (Inttab.empty: Termset.T Inttab.table);

    (*for the end: the nodes, the entries of each concept fact, the entries put, what the limit
      refused, the nodes passed over for another one that took their proposition, the entries
      met with the chains that met them*)
    val nodes = Unsynchronized.ref ([]: node list);
    val parents = Unsynchronized.ref (Inttab.empty: int option Inttab.table);
    val entries = Unsynchronized.ref (Inttab.empty: term list Inttab.table);
    val put = Unsynchronized.ref ([]: (source * registration * way) list);
    val refusals = Unsynchronized.ref ([]: (node * stopped_step) list);
    val skips = Unsynchronized.ref ([]: (int * int) list);
    val meetings = Unsynchronized.ref ([]: (term * term list) list);

    (*within a round: the entries of the first stage to activate (activates) and the new base
      facts that store puts; what waits for the end of the round, the supplementary activations
      of the coming round; over the rounds: the pieces that a meeting has scheduled*)
    val entered =
      Unsynchronized.ref ([]: {fact: Form.fact, node: node, chain: term list} list);
    val scheduled = Unsynchronized.ref ([]: scheduled list);
    val supplementary = Unsynchronized.ref ([]: (unit -> unit) list);
    val met = Unsynchronized.ref ([]: stopped list);

    fun taken_by ({table, key, ...}: node) class =
      AList.lookup (op =)
        (Termtab.lookup_list (the_default Termtab.empty (Inttab.lookup (! taken) table)) key) class;
    fun set_taken ({table, key, id, ...}: node) class =
      Unsynchronized.change taken
        (Inttab.map_default (table, Termtab.empty) (Termtab.cons_list (key, (class, id))));
    fun has_appeared ({table, key, ...}: node) =
      (case Inttab.lookup (! appeared) table of
        SOME facts => Termset.member facts key
      | NONE => false);
    fun appear ({table, key, ...}: node) =
      Unsynchronized.change appeared
        (Inttab.map_default (table, Termset.empty) (Termset.insert key));
    fun entries_at ({id, ...}: node) = these (Inttab.lookup (! entries) id);
    (*the fact itself: the propositions of the stated nodes and of their entries*)
    fun stated_props () =
      filter #stated (! nodes) |> maps (fn nd: node => #key nd :: entries_at nd);


    (* nodes *)

    fun make {parent, chain, path, way, inherited, table, derived, stated, root, at_place}
        (th, leaf) =
      let
        val nd: node =
         {id = Unsynchronized.inc ids, parent = parent, thm = th, leaf = leaf,
          key = leaf_key th leaf, chain = chain, path = path, way = way, inherited = inherited,
          table = table, derived = derived, stated = stated, root = root, at_place = at_place};
      in
        Unsynchronized.change nodes (cons nd);
        Unsynchronized.change parents (Inttab.update (#id nd, parent));
        nd
      end;

    (*the node of a place where the forward half walks a fact that is not put (31.2, 31.5), or
      puts a product that is not walked (put_product)*)
    fun place_node (nd: node) chain path fact =
      make
       {parent = SOME (#id nd), chain = chain, path = path, way = #way nd,
        inherited = #inherited nd, table = #table nd, derived = false, stated = false,
        root = false, at_place = true}
       (Form.thm_of fact, Concept_Fact fact);

    (*what a rule or an instance gives of a node; on the path and the way given*)
    fun child path way (nd: node) chain part =
      make
       {parent = SOME (#id nd), chain = chain, path = path, way = way,
        inherited = #inherited nd, table = #table nd, derived = true, stated = false,
        root = false, at_place = false} part;

    (*the node with another way, for what is made at it*)
    fun with_way way
        ({id, parent, thm, leaf, key, chain, path, way = _, inherited, table, derived, stated,
          root, at_place}: node) : node =
      {id = id, parent = parent, thm = thm, leaf = leaf, key = key, chain = chain, path = path,
       way = way, inherited = inherited, table = table, derived = derived, stated = stated,
       root = root, at_place = at_place};

    (*the node read at another concept fact, for the step done there*)
    fun with_fact fact
        ({id, parent, thm = _, leaf = _, key = _, chain, path, way, inherited, table, derived,
          stated, root, at_place}: node) : node =
      let val (thm, leaf) = (Form.thm_of fact, Concept_Fact fact) in
        {id = id, parent = parent, thm = thm, leaf = leaf, key = leaf_key thm leaf, chain = chain,
         path = path, way = way, inherited = inherited, table = table, derived = derived,
         stated = stated, root = root, at_place = at_place}
      end;

    (*The rule at the put (4.0 of block_deletion_plan.md; 25 of CONCEPT_DESIGN_B_REASONING.md):
      an entry of the first stage that is not new is activated all the same where it is there
      only by the rules of the two kinds (only_by_rules), whose activations stored the items of
      its list under those rules, which a deletion takes back with them.  Read on what was there
      before the put: the sources of the static part, and those that the traversal has put, at
      the level of a theory in put_sources, elsewhere beside the contextual part.  Not in a
      proof, under a mask, nor where the theory records no forward-acting rule.  arbitrary: the
      propositions of those rules, read once; add_contextual gets them outside the level of a
      theory (arbitrary_in_context)*)
    val arbitrary = once (fn () => recorded_arbitrary_rules thy);
    val arbitrary_in_context = if record_met then NONE else SOME arbitrary;
    val put_sources = Unsynchronized.ref (Termtab.empty: source list Termtab.table);
    val may_trigger =
      forward andalso is_none mask andalso (record_met orelse not (Variable.is_body ctxt0));
    fun state () = (! context, ! put_sources);
    fun only_by_rules_in (ctxt, sources) fact =
      may_trigger andalso
      let val place as (_, prop) = fact_place fact in
        only_by_rules thy (arbitrary ()) prop
          (theory_sources thy place @
            (if record_met then Termtab.lookup_list sources prop
             else sources_at (contextual_sources ctxt) place))
      end;
    (*whether an entry of the first stage that the step into the table found new or not, in the
      state before the step, is activated*)
    fun activates earlier (fact, new) = new orelse only_by_rules_in earlier fact;

    (*the entries that strengthening gives a concept fact; nothing is replaced in a declaration*)
    fun strengthen_fact fact = strengthen {keep = declaring} (! context) (fact, put_safety fact);

    fun estimate_entry (fact, activated) =
      let val prop = entry_prop fact in
        if not activated orelse on_own_variable fact orelse
          Termtab.defined (! to_form_by_entry) prop
        then ()
        else will_form_at prop (will_form (Form.conclusion fact) (items_on fact))
      end;

    (*A concept fact, stated or given by a rule or an instance, counts 1 where it appears first
      in its table, unless the set lets it pass (4A.3).  The items of its lists count where an
      activation forms them (activate); an item that the activation passes over counts nothing
      (the owner, 2026-12-05).  Until they are formed, the items of the lists of its entries that
      will be activated wait (to_form), less those passed over before the activation: the entries
      new to the table (not in_table) or there only by the rules of the two kinds (activates), a
      list that waits already not taken in again*)
    fun count_fact (nd: node) =
      (case #leaf nd of
        Concept_Fact fact =>
          if has_appeared nd orelse is_some (status_of (! context) mask fact) then ()
          else
            let val earlier = state () in
              appear nd;
              ignore (Unsynchronized.inc count);
              strengthen_fact fact
              |> List.app (fn {fact = fact', ...} =>
                  let val new = not (in_table (! context) mask (fact_place fact'))
                  in estimate_entry (fact', activates earlier (fact', new)) end)
            end
      | _ => ());

    fun skip ({id, ...}: node) first = Unsynchronized.change skips (cons (id, first));
    fun refuse nd step = Unsynchronized.change refusals (cons (nd, step));


    (* the work that the limit has stopped at declarations of the theory *)

    (*The pieces that the theory keeps under an entry that a node meets, that no declaration
      has begun and that the context has not taken in: they come into the work of the context,
      each as a context keeps a piece, and are continued as its own pieces are*)
    fun take_in_kept entry =
      (case Termtab.lookup (#named kept) entry of
        NONE => ()
      | SOME ids =>
          let
            val taken_in = #taken_in (Destruction.get (! context));
            val coming =
              Piece_Ids.fold_rev (fn (id, ()) =>
                  if Piece_Ids.defined (#begun kept) id orelse Piece_Ids.defined taken_in id then I
                  else
                    (case Piece_Ids.lookup (#pieces kept) id of
                      SOME {step, size, names} =>
                        cons (id,
                          {key = #2 id, step = context_step thy (! context) step, size = size,
                           recorder = By_Declaration, names = names}: stopped)
                    | NONE => I))
                ids [];
          in
            if null coming then ()
            else
              context :=
                (! context
                  |> map_stopped (fn pieces => pieces @ map #2 coming)
                  |> map_taken_in (fold (Piece_Ids.insert_set o #1) coming))
          end);

    (*the nodes whose steps were the continuations of pieces of the theory, the latest first*)
    val continued = Unsynchronized.ref ([]: node list);

    (*The step that a node is about to do, where the theory keeps a piece of its identity that no
      declaration has begun and whose step does no more (covers): the step is the continuation of
      the piece.  It counts as the node's own step, and the piece counts nothing.  It goes on as
      the piece's continuation would: from a node of a table of its own, bounded by the larger
      size of the two, with a chain of the loop detection begun there, and with the names of the
      piece; the node's own table has the proposition as taken apart.  The piece is begun: it
      comes into the context's taken_in set, or, taken in already, it leaves the work of the
      context and is dropped where its continuation comes up.  It gives the node that goes on*)
    fun continuing (nd: node) step =
      let val id = (step_kind step, #key nd) in
        (case Piece_Ids.lookup (#pieces kept) id of
          NONE => nd
        | SOME piece =>
            let
              val {stopped, taken_in, ...} = Destruction.get (! context);
              val (here, others) =
                List.partition (fn piece' => of_theory piece' andalso eq_id (piece_id piece', id))
                  stopped;
            in
              if Piece_Ids.defined (#begun kept) id orelse
                (Piece_Ids.defined taken_in id andalso null here) orelse
                not (covers (kept_shape step, #step piece))
              then nd
              else
                let
                  val names = (case here of piece' :: _ => #names piece' | [] => #names piece);
                  val table = new_table (Int.max (fact_size nd, #size piece));
                  val forward_batch = (case step of Forward_Batch _ => true | _ => false);
                  val c =
                    make
                     {parent = SOME (#id nd), chain = #chain nd, path = #path nd, way = #way nd,
                      inherited = Termset.merge (#inherited nd, names), table = table,
                      derived = false, stated = false, root = false, at_place = #at_place nd}
                     (#thm nd, #leaf nd);
                in
                  context :=
                    (! context |> map_stopped (K others) |> map_taken_in (Piece_Ids.insert_set id));
                  if forward_batch then () else set_taken nd (step_class step);
                  Unsynchronized.change entries (Inttab.update (#id c, entries_at nd));
                  if forward_batch then () else appear c;
                  Unsynchronized.change continued (cons c);
                  c
                end
            end)
      end;


    (* the table *)

    (*a node meets an entry (4A.5): the pieces that the theory keeps under the entry come in
      (take_in_kept); the pieces named under the entry are to be continued, a piece once in a
      traversal*)
    fun meet (nd: node) entry =
      let
        val _ = take_in_kept entry;
        val pieces =
          #stopped (Destruction.get (! context)) |> filter (fn piece =>
            Termset.member (#names piece) entry andalso not (member same_stopped (! met) piece));
      in
        Unsynchronized.change meetings (cons (entry, entry :: #chain nd));
        if null pieces then ()
        else
          (Unsynchronized.change met (append pieces);
           Unsynchronized.change scheduled
             (cons (Continue {pieces = pieces, at = nd, entry = entry})))
      end;

    (*the step of a fact into the table; each entry with whether it is new.  At the level of a
      theory every entry is recorded, also one that is not new: the table of the theory keeps
      it as given by this fact too, and for an activation list a fact that went in as a base
      fact and is then stated is recorded again, as an item.  Nothing is activated below an
      entry that is not new, here as in a proof, but for an entry of the first stage there only
      by the rules of the two kinds (visit_entries).  At the level of a theory, whose context is
      dropped, the sources go out with put alone, and put_sources has them for the trigger;
      elsewhere the context keeps the source of each entry beside its contextual part, and put
      has the entries added (add_contextual), also where the static part has them but does not
      cover them, so that again merges them (4.2 of block_deletion_plan.md).  strengthened: the
      entries that strengthening gives the fact (strengthen_fact), those to put*)
    fun put_entries (nd: node) source strengthened =
      let
        val (results, ctxt) =
          put_strengthened arbitrary_in_context (if record_met then NONE else SOME source) mask
            strengthened (! context)
      in
        context := ctxt;
        results |> List.app (fn (registration, {added, ...}) =>
          if added orelse record_met
          then Unsynchronized.change put (cons (source, registration, #way nd)) else ());
        if record_met andalso may_trigger then
          Unsynchronized.change put_sources
            (fold (fn ({fact = fact', ...}: registration, _) =>
                Termtab.map_default (entry_prop fact', []) (Library.insert eq_source source))
              results)
        else ();
        map (fn ({fact = fact', ...}: registration, {new, ...}) => (fact', new)) results
      end;

    fun set_entry_props ({id, ...}: node) props =
      Unsynchronized.change entries (Inttab.update (id, props));
    fun set_entries nd facts = set_entry_props nd (map entry_prop facts);


    (* the first stage *)

    (*the conditions of an instance on a concept fact: the parts of the node*)
    fun parts (nd: node) fact chain =
      let
        val ctxt = ! context;
        val base = Form.thm_of (Form.base_fact ctxt fact);
        val children =
          instance_destructions thy (Form.inner (Form.conclusion fact))
          |> maps (fn condition => open_fact (elim_first ctxt condition base))
          |> map (fn th => child (#path nd) (#way nd) nd chain (th, step_leaf ctxt th));
      in List.app count_fact children; children end;

    (*the instance term of a fact of the first stage is taken apart, as the continuation of a
      piece of the theory where it is one (continuing)*)
    fun take_apart (nd0: node) fact =
      let val nd = continuing nd0 (Take_Apart fact)
      in set_taken nd First; parts nd fact (entries_at nd @ #chain nd) end;

    (*the rules but for those whose keys are withheld*)
    fun without held =
      filter_out (fn {key, ...}: extraction => member (op =) held key);

    (*the parts that an extraction rule takes out of th, as children of the node on the path and
      the chain given, the rule on their way; steps: the chain of the loop detection at th*)
    fun apply_rule path (nd: node) chain steps th ({rule, key, name, ...}: extraction) =
      let
        val ctxt = ! context;
        val way = {thm = rule, name = name} :: #way nd;
      in
        open_moves (elim_first ctxt rule th) |> map (fn (moves, part) =>
          let val c = child path way nd chain (part, step_leaf ctxt part) in
            Unsynchronized.change chains (Inttab.update (#id c,
              Loop.extend run
                {key = #2 key, label = By_Rule (name, Thm.prop_of rule), rule = rule,
                 moves = moves, prop = Thm.prop_of part}
                steps));
            c
          end)
      end;

    (*the extraction rules on a relation fact, all of them in one step but for the rules whose
      keys are withheld; as the continuation of a piece of the theory where it is one
      (continuing)*)
    fun apply_rules (nd0: node) held (rules: extraction list) =
      let
        val nd = continuing nd0 (Apply_Rules (#thm nd0, held, chain_of nd0));
        val _ = set_taken nd First;
        val children =
          rules |> maps (apply_rule (#path nd) nd (#chain nd) (chain_of nd) (#thm nd));
      in List.app count_fact children; children end;

    (* activation *)

    (*a result of an activation goes into the table, and what it needs beyond the list waits;
      what waited under a new entry of it is let go (to_form).  strengthened: its entries
      (strengthen_fact); at: the one that the table holds in its place, at which its node rn is;
      s: its structure term as the list gives it, before the selector Simpset*)
    fun store source rn result strengthened at s =
      let
        val results = put_entries rn source strengthened;
        val _ = set_entries rn (map #1 results);
        val _ =
          strengthened ~~ results |> List.app (fn ({base, ...}: strengthened, (fact', new)) =>
            if not new then meet rn (entry_prop fact')
            else
              (let_go_at (entry_prop fact');
               if base andalso not (on_own_variable fact') then
                 Unsynchronized.change entered
                   (cons {fact = fact', node = rn, chain = entries_at rn @ #chain rn})
               else ()));
        val new = map #1 (filter #2 results);
        val form = Form.conclusion result;
        val changed =
          not (same_head
            (Term.head_of (Concept_Type.below_major_views thy s),
             Term.head_of (Form.inner form)));
        (*the list of the predicate concept, that of every base fact, is empty: a new base fact
          is entered above for its rules alone, as at a fact of the first stage*)
        fun supplementary fact' =
          let val C = Form.concept (Form.conclusion fact')
          in C <> Form.concept form andalso C <> Concept_Type.base_name thy end;
        val work: Form.fact further =
         {fact = result, at = at, changed = changed,
          apart = changed andalso not (null (instance_destructions thy (Form.inner form))),
          supplements = filter supplementary new};
      in
        if not (null new) andalso (#apart work orelse not (null (#supplements work)))
        then Unsynchronized.change scheduled (cons (Result {node = rn, work = work}))
        else ()
      end;

    (* the forward half (31 of CONCEPT_DESIGN_B_REASONING.md) *)

    (*A late pass (32.5): the rules it is for, and what reaches them.  A road looks at an item,
      or at the D s of a row, whose concept reaches one of them on some term: wider than the
      heads say, which only costs time*)
    val new_rules = (case late of SOME {new, ...} => new | NONE => []);
    fun is_new L = member (op aconv) new_rules L;
    val reached = (case late of SOME {reach, ...} => reach | NONE => K []);
    fun reaches_new (C, t) = exists is_new (reached (C, head_name t));
    fun looks_at C = exists is_new (reached (C, NONE));
    val known = (case late of SOME {known, ...} => known | NONE => K false);
    val {rows_of, fetches, base_steps, extra_by_row} =
      (case late of SOME {memos, ...} => memos | NONE => forward_memos ctxt0);
    fun may_fetch K = let val (rows, uses) = fetches K in rows orelse uses end;
    fun may_use K = #2 (fetches K);
    (*The rules used on a proposition, and the propositions walked to: each once in a traversal
      (31.4).  What a path refuses is not recorded: it is judged again on another path.  A
      proposition is that of the theorem at the place, its premises with its form (standing_key
      for a row's D s), so that a use under premises does not shadow one without them; one
      without them covers one with them on the same form*)
    val used = Unsynchronized.ref (Termtab.empty: unit Termtab.table Termtab.table);
    fun covering P =
      P :: (if Logic.count_prems P = 0 then [] else [canonical (Logic.strip_imp_concl P)]);
    fun was_used (L, P) =
      covering P |> exists (fn P' =>
        exists (fn Ls => Termtab.defined Ls L) (the_list (Termtab.lookup (! used) P')));
    fun first_use (L, P) =
      not (was_used (L, P)) andalso
        (Unsynchronized.change used (Termtab.map_default (P, Termtab.empty) (Termtab.insert_set L));
         true);
    (*the proposition of the theorem at a place whose form is D s, a row's, a batch's or a stated
      key's: the stand-in D s ==> D s, or D s*)
    fun standing_key premised Ds =
      canonical (if premised then Logic.mk_implies (Ds, Ds) else Ds);
    val walked = Unsynchronized.ref (Termtab.empty: unit Termtab.table);
    (*The step along the definitions from K t to the predicate concept on the term v that a row
      of it faces, another than t (31.5): K (V ?x) ==> concept (W ?x), ?x of the type of the
      concept owning the type of b, the term below the views of major parents at the head of t;
      V and W the views of major parents from there to t and to v.  K and the concepts owning
      the types of t, b and v determine the rule and name its key.  Made on the type scheme of
      that concept, as fill_concept_premise fills such a premise*)
    fun base_step K t v =
      let
        val base = Concept_Type.base_name thy;
        fun owner u = #1 (the (Concept_Type.owner_of_type thy (fastype_of u)));
        val (A, B, D) = (owner t, owner (Concept_Type.below_major_views thy t), owner v);
        val name = space_implode " " ["?entailment", K, base, A, B, D];
        fun make () =
          let
            val ((x, _, fact), close) = assume_concept_fact ctxt0 (K, A, B);
            val th = close (base_from ctxt0 (the (Concept_Type.under_views_to thy D x)) fact);
          in Unsynchronized.change base_steps (Symtab.update (name, th)); th end;
      in
        ((name, 0),
         (case Symtab.lookup (! base_steps) name of SOME th => th | NONE => make ()))
      end;
    fun first_walk P =
      not (exists (Termtab.defined (! walked)) (covering P)) andalso
        (Unsynchronized.change walked (Termtab.insert_set P); true);
    val read_row = read_row thy;

    val fact_of = the o dest_fact thy;
    (*the row of a rule under the name A as read, with the form of its conclusion D s (31.3: a
      fact is known by its form); with the rule's proposition L and the key of its step*)
    fun read_rule A read {rule, source = L, key = step_key} =
      read rule |> Option.map (fn row =>
        (A, rule, L, step_key,
         (row, the (Form.of_goal (! context) (Logic.strip_imp_concl row)))));
    val facing_term = facing_term thy;

    (*the proposition of an item on the structure term u: its rule without the premise on the
      structure, its other premises kept; none where u does not fit*)
    fun item_prop u ({rule, ...}: item) =
      read_row facing_term u rule
      |> Option.map (fn prop =>
        Logic.list_implies (tl (Logic.strip_imp_prems prop), Logic.strip_imp_concl prop));

    (*the same, canonical, where u fits*)
    fun at u item = canonical (the (item_prop u item));

    fun items_not_given prop given items =
      let val known = Termtab.make_set given in
        filter_out (Termtab.defined known o prop o #2) items
      end;

    (*The extra items (31.2): the items of the list of D on s, the conclusion of the rule row'
      that a walked fact K t has filled, that neither K t nor the other concept premises of row'
      give.  A premise gives itself and the items of its list.  Propositions are compared with
      the schematic variables of the place fixed, so that canonical renames those of the items
      alone*)
    fun extra_items ctxt (giver, row) items =
      let
        val (rp :: givers, _) = Variable.import_terms true (row :: the_list giver) ctxt;
        fun gives prop =
          let val (C, _, u) = fact_of prop
          in canonical prop :: map (at u) (activation_items thy C) end;
        val given = maps gives
          (givers @ filter (is_some o dest_fact thy) (tl (Logic.strip_imp_prems rp)));
        val s' = #3 (fact_of (Logic.strip_imp_concl rp));
      in items_not_given (at s') given items end;

    (*the extra items of the row of L read under the concept facing, at a fact of the concept K
      walked, with the bridge from K to the row's premise 1 (fetch_at), none where that is K's
      own fact; no walked fact on the relation route: made on the registered row with its
      variables fixed, so that what is extra does not depend on the structure met first; kept by
      the row's proposition, which gives facing and L's D, and by the bridge's key, or K where
      there is none*)
    fun extra_at facing walked rule items =
      let
        val row = Thm.prop_of rule;
        val name =
          (case walked of
            NONE => ""
          | SOME (K, NONE) => K
          | SOME (_, SOME ((key, _), _)) => key);
        val by_walked = the_default Symtab.empty (Termtab.lookup (! extra_by_row) row);
      in
        (case Symtab.lookup by_walked name of
          SOME extra => extra
        | NONE =>
            let
              val (giver, row') =
                (case walked of
                  NONE => (NONE, row)
                | SOME (_, NONE) => (SOME (Logic.nth_prem (1, row)), row)
                | SOME (_, SOME (_, bridge)) =>
                    let
                      val prop = Logic.incr_indexes ([], Term.maxidx_of_term row + 1)
                        (Thm.prop_of bridge);
                      val s = facing_term row;
                      val u =
                        if facing = Concept_Type.base_name thy then
                          the (Concept_Package.base_premise_term thy s (facing_term prop))
                        else #3 (fact_of (Logic.strip_imp_concl prop));
                      val env = Pattern.unify (Context.Proof (Loop.quiet ctxt0))
                        (apply2 Logic.mk_term (u, s)) (Envir.empty (Term.maxidx_of_term prop));
                    in
                      (SOME (Envir.norm_term env (Logic.nth_prem (1, prop))),
                       Envir.norm_term env row)
                    end);
              val extra = extra_items ctxt0 (giver, row') items;
              val _ =
                Unsynchronized.change extra_by_row
                  (Termtab.update (row, Symtab.update (name, extra) by_walked));
            in extra end)
      end;

    (*The keys of the entries that a piece is named under, of the context or of the theory; and
      whether one of them is the key of this structure term, or of that term below the views of
      major parents: only then may its fact meet an entry with a piece*)
    fun name_keys () =
      fold (Termset.fold (Symtab.insert_set o name_key) o #names)
        (#stopped (Destruction.get (! context))) (Lazy.force (#keys kept));
    fun named_at keys structure_term =
      (case (#stopped (Destruction.get (! context)), Termtab.is_empty (#named kept)) of
        ([], true) => false
      | _ =>
          let val s = structure_term () in
            Symtab.defined (keys ()) (key_of s) orelse
            Symtab.defined (keys ()) (key_of (Concept_Type.below_major_views thy s))
          end);

    (*Whether forward-use rules are asked at an item, or at a row's D s (28).  Where the theorem
      there has no premises: not if the table has the fact, whose entry has had them.  One with
      premises serves every route that reaches it, so the table is not read, and the record of
      uses decides*)
    fun asked form premised () =
      premised orelse
        not (in_table (! context) mask
          (key_of (Form.structure_term form), canonical (Form.prop form)));

    (*An activation (2.2): items of a list on a fact, each with its place in the list.  An item
      with a mark is passed over, and not formed, where the fast step or the gate says so
      (fate_of, gate).  An item that is formed is put only where the selector Simpset has moved
      it: where its form is not what the rule of its mark concludes on the form recorded for the
      term that the premise of the rule speaks about.  Nothing is put on an arbitrary
      structure, nor what its own premises give.  A result that is put carries the chain given
      and appears in its table (4A.3); a new one that needs more than the list waits for the end
      of the round.  at: the fact, by its form, whether it has premises, and its theorem, made
      where it is needed: an entry of the table (activate_entry), or a D s that a row gives
      (run_extra, 31.2).  path: that of the fact (31.4); source: that of what is stored, none
      on a road of a late pass, where nothing is counted or stored, the entries are met as by
      an item not stored, and only an item that the pass looks at fetches (32.5); fetch:
      whether rules are fetched at that fact, forward_use: whether the forward-use rules are,
      as in fetch_at; steps: the chain of the detection*)
    fun activate items
        {at = {form, premised, thm}, node = nd, chain, path, source, fetch, forward_use, steps} =
      let
        (*the items formed: counted when the activation ends, so that a check of the limit
          inside it finds them in the estimate alone (13.2)*)
        val formed = Unsynchronized.ref 0;
        (*the path of the next item (31.4): the fact is on it, and the items before that
          fetch_item has put there*)
        val item_path =
          Unsynchronized.ref (once (fn () =>
            path_add thy true (Form.concept form, Form.structure_term form) path));
        (*What is recorded.  For the fact: its structure term, which is in its form but in the
          two cases of a companion that gate names.  For an item, by its place: where it is
          formed, the form of its structure term; where it is passed over, the over of its mark
          on the form recorded for the term of its premise, where that has one.  The list is
          activated in its order, so the record of a premise is there when an item asks for it.
          An item of the predicate concept, whose form is below views, has no record; nor has an
          item that supplement_items has left out*)
        val (of_fact, fate, passed_record) = fate_of form;
        val records = Unsynchronized.ref (Inttab.empty: recorded Inttab.table);
        val proofs =
          Unsynchronized.ref (Inttab.empty: ((unit -> bool) * (unit -> thm)) Inttab.table);
        fun premise_proof NONE = SOME (K premised, thm)
          | premise_proof (SOME j) = Inttab.lookup (! proofs) j;
        fun put_proof i proof = Unsynchronized.change proofs (Inttab.update (i, proof));
        fun recorded NONE = SOME of_fact
          | recorded (SOME j) = Inttab.lookup (! records) j;
        fun put_record i record = Unsynchronized.change records (Inttab.update (i, record));
        (*Whether the item at place i is passed over, not formed; the one place of this
          condition.  Its fate decides, and where that is left to the gate, the gate says so on
          the record of its premise; an item passed over is recorded.  One that the fast step
          passes over has a record from its fate where its premise had one before the
          activation, else from the record of its premise now*)
        fun passed_over (place as (i, {mark, ...}: item)) =
          (case fate place of
            Passed =>
              let val {over, premise, ...} = the mark in
                (case passed_record i of
                  SOME record => put_record i record
                | NONE => Option.app (put_record i o above over) (recorded premise));
                true
              end
          | Passed_By_Gate => (put_record i (the (passed_record i)); true)
          | Formed => false
          | By_Gate =>
              let val {over, premise, ...} = the mark in
                (case recorded premise of
                  SOME record =>
                    gate ctxt0 over record andalso (put_record i (above over record); true)
                | NONE => false)
              end);
        (*s: the structure term as the list gives it.  Where the item that gives the premise has
          no record, the item stands for itself: that can only put more.  The names of schematic
          variables do not count*)
        fun reached form s ({over, premise, ...}: mark) =
          canonical
            (case recorded premise of
              SOME {form = u, ...} => apply_over thy over (u ())
            | NONE => s) aconv canonical (Form.structure_term form);
        (*The node of an item, with its theorem th and its result: on the chain of the
          activation and on the path before the item (31.4), before_item, the value of item_path
          then.  A stored item is put there*)
        fun item_node before_item th result =
          make
           {parent = NONE, chain = chain, path = if forward then before_item () else path,
            way = #way nd, inherited = #inherited nd, table = #table nd, derived = false,
            stated = false, root = false, at_place = false}
           (th, Concept_Fact result);
        (*An item that is not stored still reaches its entries, the own one and what
          strengthening adds: the activation meets them (4A.5) at the item's node, as a stored
          item does, so that the work named under them goes on, and what the limit stops in it
          is named under the chain of the activation too.  Only where the key of its structure
          term, or of that term below the views of major parents, is the key of an entry that a
          piece is named under, of the context or of the theory: the usual case does nothing.
          There an item passed over is formed for it, which neither counts nor puts anything;
          the key of its structure term is what the activation has recorded for it, or the item
          on the structure of the fact*)
        val named_at = named_at (once name_keys);
        fun meet_unstored before_item th result =
          List.app (meet (item_node before_item th result)) (entries_of (! context) result);
        (*the rule of an item on the fact*)
        fun item_on_fact ctxt ({rule, ...}: item) =
          elim_first ctxt (Thm.transfer thy rule) (thm ()) |> Drule.zero_var_indexes;
        (*The theorem of an item.  Outside a declaration, whose items keep C S, on a fact with
          premises an item with a mark is the rule of its mark on the term recorded for its
          premise, where there is one: E w ==> R ==> D (over w), with the item's further
          premises R and without the fact's premises (26, 27 of CONCEPT_DESIGN_B_REASONING.md).
          Else the item on the fact*)
        fun item_thm ctxt (item as {mark, ...}: item) =
          let
            val on_premise =
              (case mark of
                SOME {rule = r, premise, ...} =>
                  if declaring orelse not premised then NONE
                  else
                    recorded premise |> Option.map (fn {form, ...} =>
                      mark_rule_at ctxt (Thm.transfer thy r) (form ()) |> Drule.zero_var_indexes)
              | _ => NONE);
          in (case on_premise of SOME th => th | NONE => item_on_fact ctxt item) end;
        (*where th, the theorem of an item, is not the item on the fact (what the activation
          reaches under the fact's premises), the activation meets that too: meeting does not
          follow how the item is stored (4A.5)*)
        fun meet_on_fact before_item ctxt item th =
          let val on_fact = item_on_fact ctxt item in
            if Thm.eq_thm_prop (th, on_fact) then ()
            else meet_unstored before_item on_fact (the (Form.of_thm ctxt on_fact))
          end;
        fun item_steps (i, {rule, parts, ...}: item) item_form () =
          let
            val C = Form.concept form;
            val prop = Form.prop item_form;
          in
            if canonical (rule_on thy parts (Form.structure_term form)) aconv canonical prop then
              Loop.extend run
                {key = ("?item " ^ C, i), label = By_Definition C, rule = Thm.transfer thy rule,
                 moves = [], prop = prop} (steps ())
            else Loop.restart prop (steps ())
          end;
        (*The rules at an item, fetched before the item is stored: store puts it into the table
          that asked reads.  A stored item is strengthened first, as every fact that goes into
          the table is: they are fetched, and its further work is recorded, at the entry that
          the table holds in its place, the companion that replaces it where there is one; an
          item not stored, at its own form.  What they are fetched at is then on the path of the
          later ones (31.4): it holds where the fact does, and what its list gives is in this
          list or, for a companion, is given by the activation of its entry; not so an item with
          other premises*)
        fun fetch_item (place as (_, {rule, ...}: item)) item_form item_premised item_thm =
          if on_own_form item_form then ()
          else
            let
              val later_path =
                fetch_at {form = item_form, premised = item_premised, thm = item_thm,
                  path = (! item_path) (), node = nd, chain = chain,
                  steps = once (item_steps place item_form), resume = NONE,
                  road = is_none source, rows = true, forward_use = asked item_form item_premised};
            in if Thm.nprems_of rule > 1 then () else item_path := later_path end;
        (*on a road, an item of a concept that reaches a rule of the pass is looked at, and
          followed where the theory does not have it (32.5): stated without premises, or, for a
          formed item with premises, as its theorem states it*)
        fun looked C = is_some source orelse looks_at C;
        fun followed item_form premised_prop =
          is_some source orelse
          not (known (Form.prop item_form) orelse
            (case premised_prop of SOME prop => known prop | NONE => false));
        fun one (place as (i, item as {mark, parts, ...}: item)) =
          if passed_over place then
            let
              (*the item on the structure term of the fact*)
              val on_fact =
                once (fn () =>
                  apply_over thy (#3 parts) (Form.structure_term form));
              fun s () =
                (case Inttab.lookup (! records) i of
                  SOME {form, ...} => form ()
                | NONE => on_fact ());
            in
              (if named_at s then
                let
                  val ctxt = ! context;
                  val th = item_thm ctxt item;
                  val before_item = ! item_path;
                in
                  meet_unstored before_item th (the (Form.of_thm ctxt th));
                  meet_on_fact before_item ctxt item th
                end
               else ());
              if forward then
                let
                  val (_, c, _) = parts;
                  val further = Thm.nprems_of (#rule item) > 1;
                  (*the theorem on the record: the rule of the mark filled by the theorem of its
                    premise; where that has premises, which the fill refuses, or the item has
                    further premises, which stay on the theorem, that of the item as item_thm
                    makes it (26, 27)*)
                  val recorded_proof =
                    if Inttab.defined (! records) i then
                      let val {premise, rule, ...} = the mark in
                        premise_proof premise |> Option.map (fn (premise_prems, given) =>
                          let fun with_prems () = further orelse premise_prems () in
                            (with_prems, once (fn () =>
                              if with_prems () then item_thm (! context) item
                              else
                                the (Concept_Package.fill_concept_premise (! context) 1
                                  (Thm.transfer thy rule) (given ()))))
                          end)
                      end
                    else NONE;
                  val _ = Option.app (put_proof i) recorded_proof;
                  val (structure_term, item_premised, proof) =
                    (case recorded_proof of
                      SOME (with_prems, prove) => (s, with_prems (), prove)
                    | NONE =>
                        (on_fact, premised orelse further,
                         once (fn () => item_on_fact (! context) item)));
                in
                  if may_fetch (#1 parts) andalso looked (#1 parts) then
                    let
                      val item_form =
                        Form.of_prop thy
                          (HOLogic.mk_Trueprop (Concept_Package.holds c (structure_term ())));
                    in
                      if followed item_form NONE then
                        fetch_item place item_form item_premised proof
                      else ()
                    end
                  else ()
                end
              else ()
            end
          else if not (looked (#1 parts)) then
            (*on a road, an item that is not looked at keeps its form, made where the gate or the
              theorem of a later item asks for it; else no theorem is made (32.5).  It meets its
              entries as an item that is not stored does*)
            let
              val result =
                once (fn () => the (Form.of_thm (! context) (item_thm (! context) item)));
              val structure_term =
                once (fn () => Form.structure_term (Form.conclusion (result ())));
            in
              if #1 parts = Concept_Type.base_name thy then ()
              else
                (put_record i
                  {form = structure_term,
                   dependent =
                     once (fn () => Concept_Type.may_depend_on_context ctxt0 (structure_term ()))};
                 if forward then
                   put_proof i (fn () => not (Thm.no_prems (Form.thm_of (result ()))),
                     Form.thm_of o result)
                 else ());
              if named_at structure_term then
                let
                  val ctxt = ! context;
                  val th = item_thm ctxt item;
                  val before_item = ! item_path;
                in
                  meet_unstored before_item th (result ());
                  meet_on_fact before_item ctxt item th
                end
              else ()
            end
          else
            let
              val ctxt = ! context;
              val th = item_thm ctxt item;
              (*a formed item counts 1; not on a road*)
              val _ = if is_some source then ignore (Unsynchronized.inc formed) else ();
              val result = the (Form.of_thm ctxt th);   (*an item is a concept fact*)
              val form = Form.conclusion result;
              val (_, _, s) = the (dest_fact thy (Thm.concl_of th));
              val _ =
                if Form.concept form = Concept_Type.base_name thy then ()
                else
                  (put_record i (of_term (Form.structure_term form));
                   if forward then
                     put_proof i
                       (K (not (Thm.no_prems (Form.thm_of result))), K (Form.thm_of result))
                   else ());
              val before_item = ! item_path;   (*the fetch puts the item itself on item_path*)
              val named = named_at (fn () => Form.structure_term form);
              val _ = if named then meet_on_fact before_item ctxt item th else ();
              val item_premised = not (Thm.no_prems (Form.thm_of result));
              val rule_reaches =
                not declaring andalso (case mark of SOME m => reached form s m | NONE => false);
              (*the entries of an item that is stored, and the fact that its rules and its node
                are at (fetch_item)*)
              val strengthened =
                if rule_reaches orelse is_none source orelse is_some (schematic_head form) orelse
                  given_by_premise ctxt result
                then NONE
                else SOME (strengthen_fact result);
              val (at_thm, at) =
                (case Option.mapPartial (replacing result) strengthened of
                  SOME companion => (Form.thm_of companion, companion)
                | NONE => (th, result));
              val _ =
                if forward andalso
                  followed form
                    (if item_premised then SOME (Thm.prop_of (Form.thm_of result)) else NONE)
                then
                  fetch_item place (Form.conclusion at) (not (Thm.no_prems (Form.thm_of at)))
                    (K (Form.thm_of at))
                else ();
            in
              if rule_reaches then
                (if named then meet_unstored before_item th result else ();
                 (*an item rule reaches it: it is not stored, but a goal may instantiate its
                   schematic variables from it (6 of the plan of item rules); filed by its form
                   alone, as a stored item is*)
                 case (mark, source) of
                   (SOME {by_item_rule = true, ...}, SOME Given) =>
                     context := add_context_fact {stated = false} mask result NONE (! context)
                 | _ => ())
              else if is_none source then
                (*on a road nothing is stored; the item meets its entries all the same*)
                (if named then meet_unstored before_item th result else ())
              else
                strengthened |> Option.app (fn strengthened' =>
                  let
                    val rn = item_node before_item at_thm at;
                    val _ = appear rn;
                  in store (the source) rn result strengthened' at s end)
            end;
      in
        (if forward andalso fetch andalso may_fetch (Form.concept form) andalso
            not (on_own_form form)
         then
          ignore
           (fetch_at {form = form, premised = premised, thm = thm, path = path, node = nd,
              chain = chain, steps = steps, resume = NONE, road = is_none source, rows = true,
              forward_use = forward_use})
         else ());
        List.app one items;
        count := ! count + ! formed
      end
    (*At the fact K t of an activation (31.4): the rows of the rules about an arbitrary structure
      under K and its ancestors that no fact on t before it on this path has fetched.  A row is
      read where its premise 1, on the term of t at the type of its concept, matches; it gives
      D s.  Where D s is not given on this path by the definition of a concept met, and the rule
      is not used on D s yet, the detection is asked for the row; the rows left are the batch
      (31.5).  The forward-use rules (28) whose first premise A t matches, for K and its
      ancestors A, are in the same batch.  A batch with a forward-use rule or a repeat counts 1
      and is begun or refused whole, at a node of its place; else it is neither counted nor
      refused.  A counted batch is measured by the theorem at its place, also where it continues
      a kept piece, whose forward-use rules then act on the piece's theorem (continuing).  A batch
      is never refused where it is a step at the fact itself: the theorem at
      the place is that of a stated node or of one of its entries, whichever node has come to
      it.  Where a kept piece is at the batch's place, the batch runs at that piece's
      continuation (continuing).  resume: the batch continues a stopped one; the keys withheld
      then are left out, and neither the detection, the count, the limit nor the kept pieces
      are asked.  road: the fact is on a road of a late pass (32.5): unless a kept piece is at
      its place, a rule of the pass is new work, a row whose D s reaches one of them a road, and
      the others are dropped.  rows: whether the rows are fetched; forward_use: whether the
      forward-use rules are, asked where one matches.  It gives the path of a later item, made
      where it is read*)
    and fetch_at
        {form, premised, thm, path, node = nd, chain, steps, resume, road, rows, forward_use} =
      let
        val ctxt = ! context;
        val K = Form.concept form;
        val t = Form.structure_term form;
        val base_name = Concept_Type.base_name thy;
        val P = Form.prop form;
        (*a kept piece at the place: the batch is its continuation, never a road*)
        val kept_here =
          is_none resume andalso
          Piece_Ids.defined (#pieces kept) (forward_batch_kind, standing_key premised P);
        val on_road = road andalso not kept_here;
        (*the forward-use rules that match, under the names not asked on t on this path; the
          predicate concept is always asked: the path keys by the term below the views of major
          parents*)
        val matching =
          if not (may_use K) then []
          else
            fetch_names thy K
            |> filter (fn A => A = base_name orelse not (path_asked thy path (A, t)))
            |> maps (fn A =>
                extractions_for thy (HOLogic.mk_Trueprop (Concept_Package.holds A t))
                |> map (pair A))
            |> filter (fn (_, {rule, ...}: extraction) =>
                not on_road orelse is_new (canonical (Thm.prop_of rule)));
        val uses_asked = null matching orelse kept_here orelse forward_use ();
        (*the path below the fact, where its names count as asked: where rules are left out, the
          entry of the table has had them (28)*)
        val path' = once (fn () => path_add thy true (K, t) path);
        (*the theorem of a kept piece at the place: the stand-in where the place has premises*)
        fun piece_thm () = if premised then Thm.trivial (Thm.cterm_of ctxt P) else thm ();
        (*a rule withheld here, where the place is the fact of the node (withheld_at)*)
        fun withhold () =
          (case #leaf nd of
            Concept_Fact fact =>
              if Form.prop (Form.conclusion fact) aconv P then
                Unsynchronized.change withheld_at (Inttab.insert_set (#id nd))
              else ()
          | _ => ());
        fun heads_differ u v =
          (case (Term.head_of u, Term.head_of v) of
            (Const (a, _), Const (b, _)) => a <> b
          | _ => false);
        fun reading A rule u =
          if A <> base_name andalso heads_differ (facing_term (Thm.prop_of rule)) u then NONE
          else
            facing_terms thy A u rule
            |> Option.mapPartial (fn (select, v) => read_row select v rule);
        (*the step along the definitions from K t to A t, an ancestor A; none for K itself*)
        fun definitional_step A =
          if K = A then NONE
          else
            SOME (("?entailment " ^ K ^ " " ^ A, 0),
              #entailment (the (Concept_Package.entailment thy K A)));
        (*the step from K t to the row's premise 1, where that is not K t itself: along the
          definitions to an ancestor A on t, or to the predicate concept on the term the row
          faces, read below the views of t (base_step)*)
        fun bridge_at A row =
          if A = base_name andalso not (facing_term row aconv t) then
            SOME (base_step K t (facing_term row))
          else definitional_step A;
        (*the chain at the premise faced, prem: base, extended by the bridge*)
        fun steps_at base bridge prem =
          (case bridge of
            NONE => base ()
          | SOME (key, rule) =>
              Loop.extend run
                {key = key, label = By_Definition K, rule = rule, moves = [], prop = prem}
                (base ()));
        fun candidates A =
          (case fetched_at thy (K, t) A of
            NONE => []
          | SOME u =>
              rows_of A |> map_filter (read_rule A (fn rule => reading A rule u)));
        (*checks 2 and 3 here, before the detection and the count; run_extra makes them again
          for every row that runs, on either route, and only it records the use: a row that the
          path refuses, a held one, or one refused with its batch stays unrecorded, and a second
          row of the rule on the same D s in this batch stops there*)
        fun inspect (A, rule, L, step_key, read as (row, form')) (held, ready) =
          let
            val (D, _, s) = the (dest_fact thy (Logic.strip_imp_concl row));
            val key =
              standing_key (premised orelse Logic.count_prems row > 1) (Form.prop form');
          in
            if was_used (L, key) orelse path_has thy (path' ()) (D, s) orelse
              member (op =) (the_default [] resume) step_key
            then (held, ready)
            else
              let
                val bridge = bridge_at A row;
                val prior = steps_at steps bridge (Logic.nth_prem (1, row));
              in
                if is_none resume andalso looping_at nd prior step_key then
                  (withhold (); (step_key :: held, ready))
                else
                  let
                    val product =
                      if premised then NONE
                      else
                        SOME (fn () =>
                          the (Concept_Package.fill_concept_premise ctxt 1 rule (thm ())));
                    fun apply node reset =
                      run_extra (on_road andalso not (is_new L)) node chain (path' ())
                        (SOME (K, bridge)) product (A, step_key)
                        (case reset of
                          NONE => prior
                        | SOME base => steps_at base bridge (Logic.nth_prem (1, row)))
                        rule L read
                      |> Option.app (fn at =>
                        Unsynchronized.change scheduled (cons (At_Place at)));
                  in (held, (Loop.used prior step_key, apply) :: ready) end
              end
          end;
        (*A forward-use rule found under A, its first premise matching A t (28): checks 2 and 3
          as for a row, 2 on its conclusion, which reads K and not A, 3 on A t with the premises
          of the place's theorem; a refusal by check 2 is not a use, so that each route that
          reaches A t is judged on its own path.  Then the detection, where the rule can make a
          fact deeper.  Its products are made of the place's theorem or, where the batch
          continues a kept piece, of the piece's, so that they serve every entry that the piece
          is named under.  That theorem is carried to A t along the definitions where A is not
          K, with the steps of both on the chain.  Each product is a child of the node of the
          batch, on the path with this fact, for the first stage of the coming round (start)*)
        fun inspect_use (A, extraction as {rule, key = (_, step_key), deepens, ...}: extraction)
            (held, ready) =
          let
            val L = canonical (Thm.prop_of rule);
            val at_A = HOLogic.mk_Trueprop (Concept_Package.holds A t);
            val key =
              if premised then
                let val th = thm () in
                  canonical (Logic.list_implies (Thm.prems_of th,
                    HOLogic.mk_Trueprop (Concept_Package.holds A (#3 (fact_of (Thm.concl_of th))))))
                end
              else canonical at_A;
            val concluded =
              read_row (curry Logic.nth_prem 1) at_A rule
              |> Option.mapPartial (dest_fact thy o Logic.strip_imp_concl);
          in
            if was_used (L, key) orelse
              exists (fn (E, _, s) => path_has thy (path' ()) (E, s)) (the_list concluded) orelse
              member (op =) (the_default [] resume) step_key
            then (held, ready)
            else
              let
                val bridge = definitional_step A;
                val prior = steps_at steps bridge at_A;
              in
                if is_none resume andalso deepens andalso looping_at nd prior step_key then
                  (withhold (); (step_key :: held, ready))
                else
                  let
                    fun apply node reset =
                      if not (first_use (L, key)) then ()
                      else
                        let
                          val (given, chain') =
                            (case reset of
                              NONE => (thm (), prior)
                            | SOME base => (piece_thm (), steps_at base bridge at_A));
                          val th =
                            (case bridge of
                              NONE => given
                            | SOME (_, entailment) => elim_first (! context) entailment given);
                        in
                          apply_rule (path' ()) node chain chain' th extraction
                          |> List.app (fn c =>
                              Unsynchronized.change scheduled (cons (Product c)))
                        end;
                  in (held, (true, apply) :: ready) end
              end
          end;
        fun runs (_, _, L, _, (row, _)) =
          not on_road orelse is_new L orelse
          (case dest_fact thy (Logic.strip_imp_concl row) of
            SOME (D, _, s) => reaches_new (D, s)
          | NONE => false);
        (*a batch that continues a kept piece fetches both kinds, as the piece did*)
        val fetched_rows =
          if not (rows orelse kept_here) then []
          else
            fetch_names thy K
            |> filter_out (fn A => null (rows_of A) orelse path_has thy path (A, t))
            |> maps candidates |> filter runs;
        val (held, ready) =
          ([], []) |> fold inspect fetched_rows
          |> fold inspect_use (if uses_asked then matching else []);
        val counted = is_none resume andalso exists #1 ready;
        (*a step at the fact itself, whichever node has come to it*)
        fun own () = member (op aconv) (stated_props ()) (canonical (Thm.prop_of (thm ())));
        fun batch () =
          let
            val fact = Form.formed ctxt (piece_thm ());
            val place = place_node nd chain path fact;
            (*a stand-in stands for the theorem at the place: the place has the entries of that
              theorem too, so that an item with premises, handed over, meets what the limit
              stops here, as one without premises does (13.3)*)
            val _ =
              set_entry_props place
                (entries_of ctxt fact @
                  (if premised then entries_of ctxt (Form.formed ctxt (thm ())) else []));
          in (place, Forward_Batch (fact, held, steps ())) end;
      in
        if counted andalso not (fits (fact_size nd) (size_of (thm ()))) andalso
          not (own ())
        then
          let val (place, step) = batch () in refuse place step end
        else if null ready then ()
        else
          let
            val _ = if counted then ignore (Unsynchronized.inc count) else ();
            val (node, reset) =
              if kept_here then
                let
                  val (place, step) = batch ();
                  val next = continuing place step;
                in
                  if #id next = #id place then (nd, NONE)
                  else (next, SOME (once (fn () => Loop.start P)))
                end
              else (nd, NONE);
          in List.app (fn (_, apply) => apply node reset) (rev ready) end;
        (*the path of a later item, which is not below the fact: what is left out here is asked
          there*)
        if uses_asked then path' else once (fn () => path_add thy false (K, t) path)
      end
    (*The extra items of D on s that a row of L gives (31.2), activated on the form of D s; the
      record of uses and walks is by that form with the premises of the theorem there
      (standing_key), the path and check 2 by s as it was read.  On the routes where no fact on
      s was walked (31.3), the place where D s is walked: its node and fact.  product: the row
      filled by the walked fact, where that has no premises.  road: on a road of a late pass the
      items are activated as a road, outside the estimate, and no place is returned.  D's whole
      list is taken only where no item of it may fetch a forward-use rule (28): an item that is
      not extra meets such a rule where what gives it is walked, and under D s would add a
      product with premises*)
    and run_extra road nd0 chain path walked product (facing, step_key) steps rule L (row, form) =
      let
        val Ds = Logic.strip_imp_concl row;
        val (D, _, s) = the (dest_fact thy Ds);
        val P = Form.prop form;
        val product' = if Logic.count_prems row > 1 then NONE else product;
        val key = standing_key (is_none product') P;
      in
        if on_own_term s orelse path_has thy path (D, s) orelse not (first_use (L, key)) then NONE
        else
          let
            val ctxt = ! context;
            val thm = once (fn () =>
              (case product' of
                NONE => Thm.trivial (Thm.cterm_of ctxt P)
              | SOME make =>
                  let val th = Conv.fconv_rule Drule.beta_eta_conversion (make ()) in
                    (*by matching: fill_concept_premise renames the variables of the fact*)
                    (case Form.equation form of
                      SOME eq => Conv.fconv_rule (Conv.rewr_conv (Lazy.force eq)) th
                    | NONE => th)
                  end));
            val all = map_index I (activation_items thy D);
            val items =
              if will_form form all = 0 andalso
                not (exists (fn (_, {parts = (C, _, _), ...}: item) => may_use C) all)
              then all
              else extra_at facing walked rule all;
            val fetch = first_walk key;
            val hint = Concept_Package.name_hint rule;
            (*an item without the premise D s holds by L; under that premise it holds by the
              definitions, and a proof that uses it proves D s*)
            val nd =
              with_way
                (if is_none product' then [] else {thm = rule, name = hint} :: #way nd0) nd0;
            (*the detection replays the row on D s as read; where its form differs, the chain
              begins again at the form, as at an item the selector Simpset changed*)
            val steps' = once (fn () =>
              Loop.extend run
                {key = step_key, label = By_Rule (hint, L), rule = rule, moves = [], prop = Ds}
                steps
              |> not (P aconv Ds) ? Loop.restart P);
            val named =
              once (fn () => named_at (once name_keys) (fn () => Form.structure_term form));
            (*the place of D s, a child of nd: it has the entries of D s, which it meets where
              work may be named under them (4A.5); it gives them*)
            fun place_entries () =
              let
                val fact = Form.formed ctxt (thm ());
                val place = place_node nd chain path fact;
                val own = entries_of ctxt fact;
              in
                set_entry_props place own;
                if named () then List.app (meet place) own else ();
                own
              end;
            (*On the relation route (walked = NONE, never a road), where no fact on s was walked,
              the entries of the stand-in D s ==> D s head the chain of the activation, before
              those of the product put, which visit_relation hands in with the chain: what the
              limit stops below it is named under both, and the place, which has the stand-in's,
              links it to the root (refused_below).  Elsewhere a D s without premises meets its
              entry at its first walk, as an item does: what the limit stopped there goes on,
              where asked leaves out the forward-use rules that the entry has had (28, 31.4)*)
            val chain' =
              (case walked of
                NONE => place_entries () @ chain
              | SOME _ =>
                  (if fetch andalso is_some product' andalso named ()
                   then ignore (place_entries ()) else ();
                   chain));
            val activation =
              {at = {form = form, premised = is_none product', thm = thm}, node = nd,
               chain = chain', path = path, source = if road then NONE else SOME (Rule L),
               fetch = fetch, forward_use = asked form (is_none product'), steps = steps'};
          in
            if road then activate items activation
            else within_estimate (will_form form items) (fn () => activate items activation);
            if road orelse not fetch orelse
              Termtab.defined path (Concept_Type.below_major_views thy s)
            then NONE
            else
              let val fact = Form.formed ctxt (thm ())
              in SOME (place_node nd chain (path_add thy true (D, s) path) fact, fact) end
          end
      end;

    (*The entries of a fact put, recorded, met and entered, and its instance term taken apart,
      whatever the limit at one that came in, or a part of it (stated); taken apart at the node
      read at what the table holds in its place, the companion that replaces it where there is
      one, so that the step and its stopped work are at that entry.  At a place (at_place,
      31.2) the fact itself is not put, the estimates of the entries are entered here, where no
      count_fact has entered them, and no safe intro rule is added.  Every entry is met, a new one
      too (25).  A fact whose entry is not new is not activated, unless it is there only by the
      rules of the two kinds (activates), each entry that strengthening adds judged by its own
      sources; the estimate of such an entry is entered again where store has let it go.  At a
      stated fact whose entry is not activated, the forward-use rules are then fetched alone,
      whatever the limit: a fact whose entry the table has is skipped, but for the root (28).
      Another that they could act on stays out of the set (withheld_at).  So either, handed over
      again, gives the next round*)
    fun visit_entries (nd: node) fact =
      let
        val instance =
          not (null (instance_destructions thy (Form.inner (Form.conclusion fact))));
        val earlier = state ();
        val strengthened = strengthen_fact fact;
        val results =
          put_entries nd Given
            (strengthened |> filter (fn {fact = fact', ...} =>
              not (#at_place nd) orelse not (entry_prop fact' aconv entry_prop fact)));
        val activated = map (fn result => (#1 result, activates earlier result)) results;
        val _ = if #at_place nd then List.app estimate_entry activated else ();
        val _ = set_entries nd (map #1 results);
        val chain = entries_at nd @ #chain nd;
        val _ = results ~~ activated |> List.app (fn ((fact', new), (_, activating)) =>
          (meet nd (entry_prop fact');
           if not activating orelse on_own_variable fact' then ()
           else
             (if new then () else estimate_entry (fact', true);
              Unsynchronized.change entered (cons {fact = fact', node = nd, chain = chain}))));
        val form = Form.conclusion fact;
        (*whether the entry of the fact is activated: the first of results, the fact or the
          companion that replaces it (strengthen).  At a place results may be empty; a place
          never goes into the set*)
        val entry_activated = (case activated of (_, a) :: _ => a | [] => true);
        val _ =
          if forward andalso not entry_activated andalso may_use (Form.concept form) andalso
            not (on_own_form form)
          then
            if #stated nd then
              ignore
               (fetch_at {form = form, premised = not (Thm.no_prems (Form.thm_of fact)),
                  thm = K (Form.thm_of fact), path = #path nd, node = nd, chain = chain,
                  steps = once (fn () => chain_of nd), resume = NONE, road = false, rows = false,
                  forward_use = K true})
            else Unsynchronized.change withheld_at (Inttab.insert_set (#id nd))
          else ();
        (*added where the context is not visible, as again adds them: the warnings of Classical
          are for what the user declares*)
        val _ =
          if safe_intro andalso not (#at_place nd) then
            let
              val ctxt = ! context;
              val rules =
                filter Thm.no_prems
                  (distinct Thm.eq_thm_prop
                    (Form.thm_of fact :: map (Form.thm_of o #1) (filter #2 results)));
            in
              context :=
                (ctxt
                  |> Context_Position.set_visible false
                  |> (fn ctxt' => Classical.addSIs (ctxt', rules))
                  |> Context_Position.restore_visible ctxt)
            end
          else ();
      in
        if not instance then []
        else
          let
            val (nd', at) =
              (case replacing fact strengthened of
                SOME companion => (with_fact companion nd, companion)
              | NONE => (nd, fact));
          in
            (case taken_by nd' First of
              SOME first => (skip nd' first; [])
            | NONE =>
                if #stated nd' orelse may_begin (fact_size nd') (Take_Apart at) then
                  take_apart nd' at
                else (refuse nd' (Take_Apart at); []))
          end
      end;

    fun visit_fact (nd: node) fact =
     (context := add_context_fact {stated = #stated nd} mask fact (SOME (#thm nd)) (! context);
      case if #root nd then NONE else status_of (! context) mask fact of
        SOME (Capped _) =>
          (*passed over, but it meets its entries*)
          let val own = entries_of (! context) fact in
            Unsynchronized.change entries (Inttab.update (#id nd, own));
            List.app (meet nd) own;
            []
          end
      | SOME Not_Capped => []
      | NONE =>
          visit_entries nd fact);

    fun relation_rows (nd: node) =
      if not forward then []
      else
        let val prop = Thm.concl_of (#thm nd) in
          (case relation_predicate prop of
            SOME name =>
              rows_of name |> map_filter (read_rule name (read_row (curry Logic.nth_prem 1) prop))
          | NONE => [])
        end;

    (*The rule of a row filled by the relation fact is put, its source the rule (31.2): its first
      premise, a condition where the rule is used backward, would else often have nothing to
      close it, for many relation facts do not reach the lookup table: none in a theory, which
      has none; one with premises; one that simp's handler, the method concept_fact or another
      caller of destruct_assms takes apart.  It is read as the part of a step: one that its own
      premises give is nothing.  Not counted, neither taken apart nor activated: the stand-in of
      run_extra is.  Its place has its entries and meets one that the table had, as a stored
      item does (13.3, 25).  Not on a variable of the rule registered, nor where the path has
      D s.  It gives the entries of its place, none where nothing is put: what the limit stops
      below the stand-in is named under them too (run_extra), so that the product handed over
      meets it*)
    fun put_product (nd: node) (_, rule, L, _, (row, _)) =
      let val (D, _, s) = fact_of (Logic.strip_imp_concl row) in
        if on_own_term s orelse path_has thy (#path nd) (D, s) then []
        else
          (case step_leaf (! context) (elim_first (! context) rule (#thm nd)) of
            Concept_Fact product =>
              let
                val way = {thm = rule, name = Concept_Package.name_hint rule} :: #way nd;
                val place = place_node (with_way way nd) (#chain nd) (#path nd) product;
                val results = put_entries place (Rule L) (strengthen_fact product);
              in
                set_entries place (map #1 results);
                results |> List.app (fn (fact', new) =>
                  if new then () else meet place (entry_prop fact'));
                entries_at place
              end
          | _ => [])
      end;

    (*The detection is asked before the limit: a node all of whose rules are withheld makes no
      batch, is not counted and is not refused; it counts as taken apart.  At the fact itself
      (stated) the extraction rules begin whatever the limit.  The rows of the rules about an
      arbitrary structure read at the relation run whether or not the limit refuses the
      extraction rules, and make no batch: only the items they form count (31.3, 31.5); each
      runs with the entries of its product put at the head of the chain (put_product)*)
    fun visit_relation (nd: node) =
      let
        val rules = extractions_for thy (Thm.concl_of (#thm nd));
        val rows = relation_rows nd;
      in
        if null rules andalso null rows then []
        else
          (case taken_by nd First of
            SOME first => (skip nd first; [])
          | NONE =>
              let
                (*the keys of the rules withheld; asked: the rules that can make a fact deeper*)
                val held =
                  rules |> filter (fn rule => #deepens rule andalso looping nd rule) |> map #key;
                val rules' = without held rules;
                val children =
                  if null rules then (set_taken nd First; [])
                  else if null rules' then apply_rules nd held []
                  else
                    let val step = Apply_Rules (#thm nd, held, chain_of nd) in
                      if #stated nd orelse may_begin (fact_size nd) step then
                        (if #derived nd then ignore (Unsynchronized.inc count) else ();
                         apply_rules nd held rules')
                      else (refuse nd step; [])
                    end;
                val heads = map (put_product nd) rows;
                val more = (rows ~~ heads) |> maps (fn ((name, rule, L, step_key, read), head) =>
                  (case
                    run_extra false nd (head @ #chain nd) (#path nd) NONE NONE (name, step_key)
                      (chain_of nd)
                      rule L read
                   of
                    SOME (place, fact) => visit_entries place fact
                  | NONE => []));
              in children @ more end)
      end;

    fun visit (nd: node) =
      (case #leaf nd of
        Concept_Fact fact => visit_fact nd fact
      | Relation _ => visit_relation nd
      | Nothing => []);

    fun stage queue =
      if Queue.is_empty queue then ()
      else
        let val (nd, queue') = Queue.dequeue queue
        in stage (fold Queue.enqueue (visit nd) queue') end;


    (*The activation of an entry fact on these items, what it waited for let go after it; fetch:
      as activate takes it*)
    fun activate_entry fetch items {fact, node, chain} =
      let
        val prop = entry_prop fact;
        val own = prop aconv #key node;
        (*an entry that strengthening puts beside the node's fact, which went in too, is
          activated on a path that holds that fact (31.4)*)
        val path =
          (case #leaf node of
            Concept_Fact beside =>
              if forward andalso not own andalso
                member (op aconv) (entries_at node) (#key node)
              then
                let val form = Form.conclusion beside
                in path_add thy true (Form.concept form, Form.structure_term form) (#path node) end
              else #path node
          | _ => #path node);
      in
        activate items
          {at =
            {form = Form.conclusion fact, premised = not (Thm.no_prems (Form.thm_of fact)),
             thm = K (Form.thm_of fact)},
           node = node, chain = chain, path = path, source = SOME Given, fetch = fetch,
           forward_use = K true,
           steps = once (fn () =>
             if own then chain_of node else Loop.start (Form.thm_of fact |> Thm.prop_of))};
        let_go_at prop
      end;

    (*The items of the supplementary activation of an entry fact' that strengthening gave the
      result in another concept: the list of that concept on the entry, without the items that
      give there what the list of the result's own concept gives on the result.  The
      propositions are compared: the two need not be on one structure, as D u beside C (V u).
      They are made as extra_items makes them, on the two structure terms: the premises of the
      facts are not part of them*)
    fun supplement_items result fact' =
      (case items_on fact' of
        [] => []
      | items =>
          let
            val term = Form.structure_term o Form.conclusion;
            val ([t, u], _) = Variable.import_terms true [term result, term fact'] (! context);
            val own = map (at t) (activation_items thy (Form.concept (Form.conclusion result)));
          in items_not_given (at u) own items end);

    (*The further work of an activation result is done.  It gives the nodes of its instance
      term, for the first stage of the coming round, and its supplementary activations, still
      to be made, each on the items that supplement_items gives here; those not passed over
      before the activation wait (to_form).  Outside a declaration the entry of a supplementary
      activation is filed first, derived: so every entry without premises that an activation
      runs on is a fact of the context, whose passed items context_facts expands, also where the
      work was stopped in the theory and is continued here*)
    fun further_work (nd0: node) (work as {fact, at, apart, supplements, ...}: Form.fact further) =
      let
        val nd = continuing nd0 (Further_Work work);
        val _ = set_taken nd (class_of work);
        val activations = map (fn fact' => (fact', supplement_items fact fact')) supplements;
        val _ =
          activations |> List.app (fn (fact', items) =>
            will_form_at (entry_prop fact') (will_form (Form.conclusion fact') items));
        val chain = entries_at nd @ #chain nd;
      in
        (if apart then parts nd fact chain else [],
         map (fn (fact', items) => fn () =>
           (if declaring then ()
            else context := add_context_fact {stated = false} mask fact' NONE (! context);
            (*the rules at the companion that replaces the result were fetched where it was
              formed (fetch_item)*)
            activate_entry (not (entry_prop fact' aconv entry_prop at)) items
              {fact = fact', node = nd, chain = chain}))
           activations)
      end;

    (*The further work of an activation result begins (4A.3): where it may not begin it
      becomes stopped work; else it counts, every time it begins, and is done*)
    fun begin_result {node = rn: node, work: Form.fact further} =
      (case taken_by rn (class_of work) of
        SOME taker => (skip rn taker; ([], []))
      | NONE =>
          if may_begin (fact_size rn) (Further_Work work) then
            (ignore (Unsynchronized.inc count); further_work rn work)
          else (refuse rn (Further_Work work); ([], [])));

    (*The pieces named under an entry that a node has met are continued (4A.5): each counts 1
      and redoes its refused step in a table of its own; a piece that may not begin stays, but
      one stopped earlier at the fact itself, which begins whatever the limit.  A step of rules
      or of an instance gives nodes for the first stage of the coming round; a supplementary
      activation is made at once.  Its nodes have the path of the meeting node, which holds the
      facts before it, as every path does (31.4), and no way: the piece is of a fact that the
      context had before*)
    fun continue {pieces, at = nd: node, entry} =
      let
        fun redo ({step, size, names, ...}: stopped) =
          let
            val ctxt = ! context;
            val table = new_table size;
            fun node part =
              make
               {parent = NONE, chain = entry :: #chain nd, path = #path nd, way = [],
                inherited = names, table = table, derived = false, stated = false, root = false,
                at_place = false}
               part;
            (*the node of a concept fact, which has appeared in its table*)
            fun fact_node fact =
              let val c = node (Form.thm_of fact, Concept_Fact fact) in
                Unsynchronized.change entries (Inttab.update (#id c, entries_of ctxt fact));
                appear c;
                c
              end;
          in
            (case step of
              Apply_Rules (th, held, chain) =>
                let val c = node (th, Relation (HOLogic.dest_Trueprop (Thm.concl_of th))) in
                  Unsynchronized.change chains (Inttab.update (#id c, chain));
                  apply_rules c held (without held (extractions_for thy (Thm.concl_of th)))
                end
            | Forward_Batch (fact, held, steps) =>
                let val c = node (Form.thm_of fact, Concept_Fact fact) in
                  ignore
                   (fetch_at
                     {form = Form.conclusion fact, premised = not (Thm.no_prems (Form.thm_of fact)),
                      thm = K (Form.thm_of fact), path = #path c, node = c, chain = #chain c,
                      steps = K steps, resume = SOME held, road = false, rows = true,
                      forward_use = K true});
                  []
                end
            | Take_Apart fact => take_apart (fact_node fact) fact
            | Further_Work work =>
                let val (children, supplements) = further_work (fact_node (#at work)) work
                in List.app (fn run => run ()) supplements; children end)
          end;
        (*the keys of the pieces at the fact itself: the key of a stated node or one of its
          entries, or the stand-in of any of these with premises, whichever node met the piece*)
        val own_keys =
          let val props = stated_props () in
            props @
            map (standing_key true o Logic.strip_imp_concl)
              (filter (fn prop => Logic.count_prems prop > 0) props)
          end;
        (*whether the piece is begun, with the nodes that it gives; nothing where the step of a
          node has been its continuation since it was scheduled (continuing), and the context
          keeps it no more*)
        fun one (piece: stopped) =
          if not (member same_stopped (#stopped (Destruction.get (! context))) piece) then NONE
          else if not (member (op aconv) own_keys (#key piece) orelse
            may_begin (#size piece) (#step piece))
          then SOME (false, [])
          else
            (context := map_stopped (remove same_stopped piece) (! context);
             ignore (Unsynchronized.inc count);
             SOME (true, redo piece));
        val outcomes = map_filter one pieces;
        val begun = length (filter #1 outcomes);
        val left = length outcomes - begun;
        val show = Syntax.string_of_term (! context);
        val _ =
          if begun = 0 then ()
          else
            trace (! context) (fn () =>
              ["concept extraction continued " ^ pieces_of_work begun ^
                " that the limit had stopped",
               "  entry: " ^ show entry, "  counted for: " ^ show (Thm.prop_of root)]);
        val _ =
          if left = 0 then ()
          else
            trace (! context) (fn () =>
              ["concept extraction did not continue " ^ pieces_of_work left ^
                " that the limit had stopped: the fact that reached " ^
                (if left = 1 then "it" else "them") ^ " is at its limit (" ^
                string_of_int limit ^ ")",
               "  entry: " ^ show entry, "  fact: " ^ show (Thm.prop_of root)]);
      in maps #2 outcomes end;


    (* rounds *)

    (*the activations of a round: the new entries of its first stage and the new base facts
      that store has put since the last activations, each with the list of its concept; then
      the supplementary activations that belong to the round.  What waited (to_form) is then
      formed and counted, or passed over by the gate*)
    fun activation () =
      let
        val activating = rev (! entered);
        val _ = entered := [];
        val _ = activating |> List.app (fn a as {fact, ...} =>
          activate_entry true (items_on fact) a);
        val supplements = ! supplementary;
        val _ = supplementary := [];
        val _ = List.app (fn run => run ()) supplements;
      in (to_form := 0; to_form_by_entry := Termtab.empty) end;

    (*Between two rounds what was scheduled begins, in its order, until nothing is scheduled.
      A result whose instance term is to be taken apart begins here, and its supplementary
      activations follow in the coming round; another result begins there, with them.  A
      product of a forward-use rule counts here, after the activations, which let go what
      waited (to_form): what its entries wait for then waits until the coming round.  It
      gives the nodes for the first stage of the coming round*)
    fun start () =
      let
        fun later runs = Unsynchronized.change supplementary (fn waiting => waiting @ runs);
        fun item (Result (result as {work, ...})) =
              if #apart work then
                let val (children, supplements) = begin_result result
                in later supplements; children end
              else (later [fn () => List.app (fn run => run ()) (#2 (begin_result result))]; [])
          | item (Continue meeting) = continue meeting
          | item (At_Place (nd, fact)) = visit_entries nd fact
          | item (Product nd) = (count_fact nd; [nd]);
        fun work children =
          (case rev (! scheduled) of
            [] => children
          | items => (scheduled := []; work (children @ maps item items)));
      in work [] end;

    fun rounds queue =
      (stage queue;
       activation ();
       (case start () of
         [] => if null (! supplementary) andalso null (! entered) then () else rounds Queue.empty
       | children => rounds (fold Queue.enqueue children Queue.empty)));

    (*the fact that came in; where it is a conjunction or a quantification, its parts*)
    fun stated parent is_root part =
      make
       {parent = parent, chain = [], path = Termtab.empty, way = [], inherited = Termset.empty,
        table = 0, derived = false, stated = true, root = is_root, at_place = false} part;
    val opened = open_fact root;
    val single = (case opened of [th] => Thm.eq_thm_prop (th, root) | _ => false);
    (*A late pass starts at its root, a node of a place, which is never visited, counted, put or
      taken apart; its entries are those of the walked entry, and head the chain of its
      activation, as an entered entry's do, so that work stopped below it is named under them;
      its own list is activated as a road (3.1 of the plan of part c)*)
    fun late_start fact =
      let
        val nd =
          make
           {parent = NONE, chain = [], path = Termtab.empty, way = [],
            inherited = Termset.empty, table = 0, derived = false, stated = true, root = true,
            at_place = true}
           (root, Concept_Fact fact);
        val props = entries_of ctxt0 fact;
        val _ = set_entry_props nd props;
        val th = Form.thm_of fact;
      in
        (nd, fn () =>
          activate (items_on fact)
           {at = {form = Form.conclusion fact, premised = not (Thm.no_prems th), thm = K th},
            node = nd, chain = props, path = Termtab.empty, source = NONE, fetch = true,
            forward_use = K true, steps = once (fn () => Loop.start (Thm.prop_of th))})
      end;
    val (root_node, begin) =
      (case late of
        NONE =>
          let
            val nd = stated NONE true (root, if single then leaf_of ctxt0 root else Nothing);
            val initial =
              if single then [nd]
              else map (fn th => stated (SOME (#id nd)) false (th, leaf_of ctxt0 th)) opened;
          in
            (*what is stated appears in the table of the traversal from the start (4A.3)*)
            (nd, fn () => (List.app count_fact initial;
              rounds (fold Queue.enqueue initial Queue.empty)))
          end
      | SOME _ =>
          (*a walked row is a concept fact*)
          (case leaf_of ctxt0 root of
            Concept_Fact fact =>
              let val (nd, activation) = late_start fact
              in (nd, fn () => (activation (); rounds Queue.empty)) end
          | leaf => (stated NONE true (root, leaf), K ())));
    val _ = begin ();


    (* the end of the traversal (4A.4, 4A.5) *)

    val ctxt1 = ! context;
    val all_nodes = rev (! nodes);
    val refused = rev (! refusals);

    (*What the limit refused becomes stopped work, named under the entries of the concept
      facts on its chain, its own among them, and under the names that it has inherited.  A
      node that met an entry and left a piece named under it: the piece is named under the
      entries of the chain of that node too; and so on until nothing changes*)
    fun record_piece (piece: stopped) pieces =
      if member same_stopped pieces piece then
        pieces |> map (fn piece' =>
          if same_stopped (piece', piece) then add_names (#names piece) piece' else piece')
      else pieces @ [piece];
    fun close pieces =
      let
        val pieces' = pieces |> map (fn piece =>
          fold (fn (entry, chain) => fn piece': stopped =>
            if Termset.member (#names piece') entry then add_names (Termset.make chain) piece'
            else piece') (! meetings) piece);
      in
        if eq_list (fn (piece: stopped, piece': stopped) =>
            Termset.subset (#names piece', #names piece)) (pieces, pieces')
        then pieces
        else close pieces'
      end;
    val stopped =
      refused |> map (fn (nd: node, step) =>
        {key = #key nd, step = step, size = fact_size nd, recorder = By_Fact recorder,
         names = Termset.merge (Termset.make (entries_at nd @ #chain nd), #inherited nd)}: stopped)
      |> (fn pieces => fold record_piece pieces (#stopped (Destruction.get ctxt1)))
      |> close;
    val named = Termset.merges (map #names stopped);

    (*The nodes that are not complete (4A.4): a node with something below it, itself included,
      that the limit refused, or with a concept fact below it under whose entry work is named
      (refused); and a node with a node below it that was passed over for a node which is not
      complete (passed)*)
    fun above id =
      id :: (case the (Inttab.lookup (! parents) id) of SOME id' => above id' | NONE => []);
    val refused_below =
      Inttab.make_set
        (maps above
          (map (#id o #1) refused @
           map #id (filter (fn nd => exists (Termset.member named) (entries_at nd)) all_nodes)));
    fun passed incomplete =
      (case
        maps (above o #1) (filter (fn (_, first) => Inttab.defined incomplete first) (! skips))
        |> filter_out (Inttab.defined incomplete)
       of
        [] => incomplete
      | more => passed (fold Inttab.insert_set more incomplete));
    val incomplete = passed refused_below;
    val capped = Inttab.defined refused_below (#id root_node);

    (*The set gets the parts of the fact and the concept facts of its first stage that are
      complete, but for the nodes of withheld_at.  A piece named under no entry is not kept:
      nothing would come to it*)
    val passed_over = Inttab.make_set (map #1 (! skips));
    fun complete (nd: node) =
      not (#root nd orelse #at_place nd) andalso
      member (op =) (above (#id nd)) (#id root_node) andalso
      (#stated nd orelse (case #leaf nd of Concept_Fact _ => true | _ => false)) andalso
      not (Inttab.defined incomplete (#id nd)) andalso
      not (Inttab.defined passed_over (#id nd)) andalso
      not (Inttab.defined (! withheld_at) (#id nd));
    val ctxt2 =
      ctxt1 |> Destruction.map (fn {seen, taken_in, ...} =>
        {seen =
           fold (fn nd: node => fn seen' =>
               if is_some (noted ctxt1 mask seen' (#key nd)) then seen'
               else add_note mask (#key nd, Not_Capped) seen')
             (filter complete all_nodes) seen,
         stopped = filter_out (Termset.is_empty o #names) stopped, taken_in = taken_in});

    (*the trace*)
    val show = Syntax.string_of_term ctxt1;
    fun prop_of ({thm, leaf, ...}: node) =
      (case leaf of Concept_Fact fact => Form.prop (Form.conclusion fact) | _ => Thm.prop_of thm);
    val _ =
      (case refused of
        _ :: _ =>
          trace ctxt1 (fn () =>
            ["concept extraction stopped the work on a fact at its limit (" ^
              string_of_int limit ^ ")",
             "  fact: " ^ show (Thm.prop_of root)] @
            map_filter (fn (nd, Apply_Rules _) =>
                SOME ("  not taken further: " ^ show (prop_of nd))
              | (nd, Forward_Batch _) => SOME ("  not taken further: " ^ show (prop_of nd))
              | _ => NONE) refused @
            map_filter (fn (nd, Further_Work _) =>
                SOME ("  without its further work: " ^ show (prop_of nd))
              | _ => NONE) refused @
            map_filter (fn (nd, Take_Apart _) =>
                SOME ("  instance not taken apart: " ^ show (prop_of nd))
              | _ => NONE) refused)
      | _ => ());
    val _ =
      (case rev (! continued) of
        [] => ()
      | nds =>
          trace ctxt1 (fn () =>
            ("concept extraction continued " ^ pieces_of_work (length nds) ^
              " that the limit had stopped at " ^
              (if length nds = 1 then "a declaration" else "declarations") ^
              ", while taking the fact apart") ::
            map (fn nd => "  at: " ^ show (prop_of nd)) nds @
            ["  counted for: " ^ show (Thm.prop_of root)]));
    (*what a rule or an instance has given*)
    val products = all_nodes |> filter #derived |> map #thm;
  in
    {context = ctxt2, put = rev (! put), products = products, capped = capped,
     loops = rev (! loops)}
  end;


(* a fact that comes in *)

(*A fact enters at a site.  Its key is looked up in the set (4A.4): a new fact is taken
  apart, and recorded with whether the limit has left work below it; a fact that is there
  is passed over.  In a context, a fact capped at a limit below the present one is taken
  apart again on what its context had before, at the present limit, and the outcome is merged
  into the context of now (4A.5).  It gives the entries put, and what rules and instances have
  given*)
fun destruct_fact own_variables late ({safe_intro, masked_entries, ...}: destruct_work) site th0
    ctxt =
  let
    val th = normal ctxt th0;
    val leaf = leaf_of ctxt th;
    val key = leaf_key th leaf;
    val show = Syntax.string_of_term ctxt;
    val limit =
      (case site of
        Host_Premise => 50
      | Internal_Call => Config.get ctxt extraction_limit_in_nested
      | _ => Config.get ctxt extraction_limit);
    val mask = if masked_entries then SOME (mask_of th0) else NONE;
    (*a concept fact is filed as it came in, whether it is taken apart or passed over; the row
      that a late pass walks is filed already*)
    val ctxt =
      (case (late, leaf) of
        (NONE, Concept_Fact fact) => add_context_fact {stated = true} mask fact (SOME th) ctxt
      | _ => ctxt);
    fun traversal safe =
      traverse
       {limit = limit, safe_intro = safe, mask = mask, recorder = key,
        own_variables = own_variables, declaring = (site = Activation_List),
        record_met = at_theory_level site,
        stored = is_none mask andalso member (op =) [In_Context, Theory_Level] site,
        late = late} th;
    fun set_status status = map_seen (add_note mask (key, status));
    val nothing = {put = [], products = [], stopped = false, loops = []};
    (*the fact with the loops stopped in a traversal of it*)
    fun told found = if null found then [] else [(Thm.prop_of th, found)];

    fun first ctxt' =
      let
        val entries = contextual_part ctxt';
        val sources = contextual_sources ctxt';
        val {seen, stopped, taken_in} = Destruction.get ctxt';
        val {context = ctxt'', put, products, capped, loops} = traversal safe_intro ctxt';
        val status =
          if capped then
            Capped
             {limit = limit, entries = entries, sources = sources, seen = seen,
              stopped = stopped, taken_in = taken_in}
          else Not_Capped;
      in
        ({put = put, products = products, stopped = capped, loops = told loops},
         ctxt'' |> is_none late ? set_status status)
      end;

    (*the six points of the merge, 4A.5; the private run starts from the snapshot, the rows of
      sources included; the pieces of the theory that the context has taken in are those taken
      in before and those that the private run took in*)
    fun again {entries, sources, seen, stopped, taken_in} n ctxt' =
      let
        val {context = private, put, products, capped, loops} =
          traversal safe_intro
            (ctxt' |> Context_Position.set_visible false |> put_contextual_part entries
              |> put_contextual_sources sources
              |> Destruction.put {seen = seen, stopped = stopped, taken_in = taken_in});
        val {stopped = stopped', taken_in = taken_in', ...} = Destruction.get private;
        val taken_in_now = #taken_in (Destruction.get ctxt');
        val recorded = filter_out (member same_stopped stopped) stopped';
        (*a piece of the theory that the private run has taken in and begun*)
        fun begun_there piece =
          of_theory piece andalso Piece_Ids.defined taken_in' (piece_id piece) andalso
          not (member same_stopped stopped' piece);
        fun merge pieces =
          pieces
          (*what this fact had recorded and has not recorded again*)
          |> filter_out (fn piece =>
              eq_recorder (#recorder piece, By_Fact key) andalso
              not (member same_stopped recorded piece))
          (*what was there before and has been begun, and a piece of the theory that the
            private run has begun*)
          |> filter_out (fn piece =>
              member same_stopped stopped piece andalso not (member same_stopped stopped' piece)
              orelse begun_there piece)
          |> fold (fn piece => fn pieces' =>
              if member same_stopped pieces' piece then
                pieces' |> map (fn piece' =>
                  if same_stopped (piece', piece) then add_names (#names piece) piece' else piece')
              else if member same_stopped stopped piece then pieces'
              (*a piece of the theory that the context has taken in since, and begun*)
              else if of_theory piece andalso Piece_Ids.defined taken_in_now (piece_id piece)
              then pieces'
              else pieces' @ [piece]) stopped';
      in
        ({put = put, products = products, stopped = capped, loops = told loops},
         ctxt'
         (*the concept facts that the traversal filed, which it had from ctxt' and added to;
           the rows of sources that it wrote on those of the snapshot, joined into those of
           now: among them those of entries that the static part covers or that the context
           served, which put leaves out.  The entries that it added are merged, those that the
           static part does not cover by the rule at the put among them (add_contextual), and
           write no row*)
         |> put_context_facts_part (context_facts_part private)
         |> map_contextual_sources
              (join_source_rows (changed_rows sources (contextual_sources private)))
         |> fold (#2 oo add_contextual
              (SOME (once (fn () => recorded_arbitrary_rules (Proof_Context.theory_of ctxt'))))
              NONE)
            (map #2 put)
         (*the introduction rules of the traversal, which meets again those that are there*)
         |> safe_intro ? Classical.put_claset (Classical.claset_of private)
         |> map_stopped merge
         |> map_taken_in (fn now => Piece_Ids.merge (K true) (now, taken_in'))
         |> set_status
            (if capped then
              Capped
               {limit = n, entries = entries, sources = sources, seen = seen,
                stopped = stopped, taken_in = taken_in}
             else Not_Capped))
      end;
    (*a late pass walks a row of the table, whatever the set says of it (32.5)*)
    val status =
      if is_some late then NONE
      else
        (case leaf of
          Concept_Fact fact => status_of ctxt mask fact
        | _ => noted ctxt mask (#seen (Destruction.get ctxt)) key);
  in
    (case (status, site) of
      (NONE, _) => first ctxt
    | (SOME (Capped {limit = n, entries, sources, seen, stopped, taken_in}), In_Context) =>
        if limit > n then
          (trace ctxt (fn () =>
            ["concept extraction takes a fact apart again: the limit stopped work below it at " ^
              string_of_int n ^ ", and the limit is now " ^ string_of_int limit,
             "  fact: " ^ show (Thm.prop_of th)]);
           again
             {entries = entries, sources = sources, seen = seen, stopped = stopped,
              taken_in = taken_in}
             limit ctxt)
        else
          (trace ctxt (fn () =>
            ["concept extraction did not take a fact apart again: the limit stopped work \
              \below it at " ^ string_of_int n ^ ", and the limit is " ^ string_of_int limit,
             "  fact: " ^ show (Thm.prop_of th)]);
           (nothing, ctxt))
    | _ => (nothing, ctxt))
  end;

(*what several facts have given*)
fun together
    (results:
      {put: (source * registration * way) list, products: thm list, stopped: bool,
       loops: (term * found_loop list) list} list) =
  {put = maps #put results, products = maps #products results,
   stopped = exists #stopped results, loops = maps #loops results};

(*An internal call without masks starts without stopped work (stopped_work); the context that
  it gives back holds what the call recorded and not the outer work, and its caller drops it.  A
  call with masks, that of the handler of simp, takes each theorem apart where its premise is in
  force, starting without stopped work and leaving that of the context as it was: what the limit
  stops under a premise is not continued.  At the theory level the set starts empty, and that of
  the context is the same afterwards.  It gives the entries put and what rules and
  instances have given, of all the facts*)
fun destruct_facts own_variables late (work as {masked_entries, ...}: destruct_work) site ths
    ctxt =
  if masked_entries then
    let
      fun one th ctxt' =
        ctxt'
        |> put_stopped_work no_stopped_work
        |> with_premise th (destruct_fact own_variables late work site th)
        ||> put_stopped_work (stopped_work ctxt');
    in fold_map one ths ctxt |>> together end
  else
    let
      val outer = Destruction.get ctxt;
      val apart = at_theory_level site;
      val start =
        if apart then map_seen (K Termtab.empty)
        else if site = Internal_Call then put_stopped_work no_stopped_work
        else I;
      val finish = if apart then map_seen (K (#seen outer)) else I;
    in
      ctxt |> start |> fold_map (destruct_fact own_variables late work site) ths
      |>> together ||> finish
    end;

(*for the callers that tell the user nothing: the loops are said under the trace only.
  destruct_silently gives the entries put too*)
fun destruct_silently work site ths ctxt =
  let val ({put, loops, ...}, ctxt') = destruct_facts [] NONE work site ths ctxt in
    List.app (fn loop => trace ctxt (fn () => [loop_message NONE [(ctxt, loop)]])) loops;
    (put, ctxt')
  end;
fun destruct_assms work site ths = #2 o destruct_silently work site ths;

(*a call that only takes apart*)
val plain: destruct_work = {safe_intro = false, notation = false, masked_entries = false};


(* a fact taken apart once: the premises that simp assumes *)

(*What the handler of simp does to a premise P is taken to be the same in every run of a proof
  that assumes P under the same theory, nested limit and trace, without premises of the
  simplifier and outside the counted work of the package: the rows, notes and concept facts that
  its masked work writes, per part.  What does not reach it: the simp rules of the run, its other
  options, and the declarations that the proof makes after P has entered.  A fact that enters a
  proof with auto_concept_extraction off leaves a premise registration whose value is that work,
  done lazily, once, in the context where the fact entered.  A run merges the value into its
  contextual part, its notes (Destruction.seen) and its concept facts; the merges are kept with
  the value, by the data they start from*)

(*the contextual part, the notes and the concept facts of a context: what the work on a premise
  changes*)
type premise_data = table * status masked Termtab.table * context_facts;
fun data_of ctxt : premise_data =
  (contextual_part ctxt, #seen (Destruction.get ctxt), context_facts_part ctxt);

(*The memo of the merges of the work on one premise, kept with the work: from the theory of a
  run and the data that the merge starts from, known as the objects that they are, to the merged
  data.  The merge reads no theory, and registered_work hands the work only to runs in the
  theory of the registration; the theory is in the key all the same, as Generation_Cache asks of
  results with theorems, so that a hit rests on neither*)
structure Merges = Generation_Cache
(
  structure Key = Inttab.Key;  (*the theory of the run*)
  type dep = premise_data;  (*the data that the merge starts from*)
  fun eq_dep ((tab, seen, facts), (tab', seen', facts')) =
    pointer_eq (tab, tab') andalso pointer_eq (seen, seen') andalso pointer_eq (facts, facts');
);

type premise_work =
 {rows: ((string * term) * stored) list,
  notes: (term * status masked) list,
  facts: context_rows,
  merges: premise_data Merges.T};

fun stage_of ctxt = Context.theory_identifier (Proof_Context.theory_of ctxt);

(*the settings under which the work on a premise is taken to be the same*)
type premise_settings = {stage: Context.id, limit: int, traced: bool};

fun settings_of ctxt : premise_settings =
 {stage = stage_of ctxt,
  limit = Config.get ctxt extraction_limit_in_nested,
  traced = Config.get ctxt extraction_trace};

(*Done: the data here have what the premise gives, taken in or merged; the handler goes the
  way it goes without a premise registration, and the note of the premise passes it over*)
datatype premise_registration =
  Done
| Registered of {settings: premise_settings, work: premise_work option lazy};

structure Premise_Registrations = Proof_Data
(
  type T = premise_registration Termtab.table;
  fun init _ = Termtab.empty;
);

(*the premise as a run assumes it (Method.insert_tac, Raw_Simplifier.rules_of_prem)*)
fun premise_key th = Thm.prop_of (Thm.forall_intr_vars th);

(*said under the trace where a fact is not taken apart, with what stopped it*)
fun trace_not_taken_apart ctxt shown exn =
  if Config.get ctxt extraction_trace then
    tracing ("concept: the fact " ^ shown ^ " is not taken apart:\n" ^ Runtime.exn_message exn)
  else ();

(*the work of the handler on P in the context where P entered, as a run does it: the parts that
  the handlers of HOL make, each taken apart with the mask of P.  A failure is kept as none: the
  runs then take P apart themselves*)
fun work_of_premise ctxt P () : premise_work option =
  let
    val ctxt0 = ctxt |> Variable.set_body true |> Context_Position.set_visible false;
    val data0 as (tab0, seen0, facts0) = data_of ctxt0;
    fun assumed () =
      let val (asm, ctxt1) = Thm.assume_hyps (Thm.cterm_of ctxt0 P) ctxt0
      in #2 (Simplifier.mksimps_context asm ctxt1) end;
  in
    (case Exn.result assumed () of
      Exn.Res ctxt2 =>
        let
          val data2 as (tab2, seen2, facts2) = data_of ctxt2;
          val merges = Merges.make 16;
        in
          Merges.insert merges [((stage_of ctxt0, data0), data2)];
          SOME
           {rows = changed_rows tab0 tab2, notes = changed_notes seen0 seen2,
            facts = changed_context_facts facts0 facts2, merges = merges}
        end
    | Exn.Exn exn => (trace_not_taken_apart ctxt0 (Syntax.string_of_term ctxt0 P) exn; NONE))
  end;

(*Premise registrations for facts that enter with the option off, outside the counted work.
  One that is there stays, so that "using h" in a step finds that of h.  The key is certified
  only when the work is done*)
fun register_premises ths ctxt =
  if not (Concept_Type.outside_work ctxt) then ctxt
  else
    let
      val settings = settings_of ctxt;
      fun register th =
        let val P = premise_key th in
          Termtab.default (P,
            Registered {settings = settings, work = Lazy.lazy (work_of_premise ctxt P)})
        end;
    in Premise_Registrations.map (fold register ths) ctxt end;

(*the work that a run may merge for the part th that the handler of simp got: th has one
  hypothesis, registered; no counter is open, for a merge would hide work that a counter counts;
  the simplifier has no premises; the settings are those of the entry*)
fun registered_work ctxt th =
  (case Thm.hyps_of th of
    [P] =>
      (case Termtab.lookup (Premise_Registrations.get ctxt) P of
        SOME (Registered {settings, work}) =>
          if Concept_Type.outside_work ctxt andalso null (Simplifier.prems_of ctxt) andalso
            settings = settings_of ctxt
          then Option.map (pair P) (Lazy.force work)
          else NONE
      | _ => NONE)
  | _ => NONE);

(*for tests: each premise with a premise registration, as "done", "worked" (its work is done)
  or "registered"*)
fun premise_registrations ctxt =
  Termtab.fold (fn (P, premise_registration) =>
    cons (P,
      (case premise_registration of
        Done => "done"
      | Registered {work, ...} => if Lazy.is_finished work then "worked" else "registered")))
    (Premise_Registrations.get ctxt) [];

(*the work merged into the contextual part, the notes and the concept facts of the run, from the
  memo where the merge was made before; then P is done in the run*)
fun merge_work (P, {rows, notes, facts, merges}: premise_work) ctxt =
  let
    val stage = stage_of ctxt;
    val data as (tab, seen, facts0) = data_of ctxt;
    val (tab', seen', facts') =
      (case Merges.lookup merges (stage, data) of
        SOME merged => merged
      | NONE =>
          let
            val merged =
              (merge_rows rows tab, fold merge_note notes seen, merge_context_rows facts facts0)
          in Merges.insert merges [((stage, data), merged)]; merged end);
  in
    ctxt
    |> put_contextual_part tab'
    |> map_seen (K seen')
    |> put_context_facts_part facts'
    |> Premise_Registrations.map (Termtab.update (P, Done))
  end;


(* the activation list of a concept *)

(*The list of a concept C is made at its declaration (7 of the plan of the reasoner): what the
  statements of C give when they are taken apart at its limit, each as C S ==> ... for a fixed
  S, with that premise on it as a fact of a proof has its premises.  That is the concept facts
  found, and what the lists of their concepts give, those of views included; a base fact that
  strengthening made of another entry is no item.  Left out, among the facts under the premise
  C S alone: a fact on S itself that C gives by its ancestors; a fact on a structure where the
  list has a fact of a concept below.  The items stand in the order of the sizes of their
  structure terms, so that an item on a term comes before those on views of it*)
fun declare_activation name thy =
  let
    val {components, ...} = Concept_Package.the_concept thy name;
    val {context = ctxt, S, ...} = Concept_Type.header_context thy name;
    val holds =
      Thm.trivial (Thm.cterm_of ctxt (HOLogic.mk_Trueprop (Concept_Package.holds name S)));
    val ({put, stopped, loops, ...}, _) =
      destruct_facts [] NONE plain Activation_List
        (map (fn {rule, ...} => elim_first ctxt rule holds) components) ctxt;
    val _ = (warn_loops ctxt (SOME (Thm.concl_of holds)) loops; warn_stopped ctxt stopped);
    val facts =
      map #fact (filter_out #base (map #2 put)) |> distinct (op aconv o apply2 entry_prop);
    val concept_of = Form.concept o Form.conclusion;
    val structure_of = Form.structure_term o Form.conclusion;
    (*under the premise C S alone*)
    fun direct fact =
      eq_list (op aconv) (Thm.prems_of (Form.thm_of fact), [Thm.concl_of holds]);
    fun given fact = structure_of fact aconv S andalso entails thy name (concept_of fact);
    fun read fact = (concept_of fact, structure_of fact);
    val covered = given_by_another thy (map read (filter direct facts)) o read;
    val kept =
      facts
      |> filter_out (fn fact => direct fact andalso (given fact orelse covered fact))
      |> sort (int_ord o apply2 (size_of_term o structure_of));

    (*of a proposition C ?S ==> ..., what follows its first premise: its tail*)
    val tail = #2 o Logic.dest_implies;
    (*the rule E ?S ==> R ==> D (over ?S) on the term w of its premise: its tail R ==> D (over w),
      the names of schematic variables not counted, and the mark.  None where the type of w is
      no instance of that of E*)
    fun by_rule place w by_item_rule rule =
      let val prop = Logic.unvarify_types_global (Thm.prop_of rule) in
        try (apply_over thy (Term.lambda (facing_term thy prop) (tail prop))) w
        |> Option.map (fn t =>
          (canonical t,
           {over = #3 (rule_parts thy rule), premise = place, rule = rule,
            by_item_rule = by_item_rule}: mark))
      end;
    (*what the rules registered on views, and the item rules of the concepts declared before,
      conclude from C S and from the items under the premise C S alone: the rules of C, of the
      concept of each such item, and of their ancestors, an item rule with further premises only
      from C S (27 of CONCEPT_DESIGN_B_REASONING.md).  Each with its mark, the fewest constants
      on the way up from the hole first*)
    val concluded =
      (NONE, (name, S)) ::
        map_filter (fn (j, fact) =>
          if direct fact then SOME (SOME j, (concept_of fact, structure_of fact)) else NONE)
          (map_index I kept)
      |> maps (fn (place, (C, w)) =>
          let val concepts = C :: Concept_Package.ancestor_names thy C in
            (concepts |> maps (Concept_Package.view_rules thy)
              |> map_filter (by_rule place w false o Thm.trim_context o #rule)) @
            (concepts |> maps (activation_items thy)
              |> filter (fn ({own, rule, ...}: item) =>
                  own andalso (is_none place orelse Thm.nprems_of rule = 1))
              |> map_filter (by_rule place w true o #rule))
          end)
      |> sort (int_ord o apply2 (length o mark_constants o #over o #2));
    (*the mark of the fact, with the fewest constants, where a rule gives its tail and its first
      premise is given: by C S, or by an item.  Compared up to the names of schematic variables:
      a rule with further premises marks only an item with the same ones, a rule without them
      only an item without them (27)*)
    fun mark_of fact =
      let val t = canonical (tail (Thm.prop_of (Form.thm_of fact))) in
        concluded |> get_first (fn (u, mark) => if u aconv t then SOME mark else NONE)
      end;
    (*an item without a mark has an item rule of its own, with its further premises where it has
      any (27), where its concept is not the predicate concept, and the head of its structure
      term is no variable and that term has ?S in it (2 of the plan of item rules); the rule marks
      it, its premise C ?S*)
    fun own_rule rule =
      (case (dest_fact thy (Thm.prem_of rule 1), dest_fact thy (Thm.concl_of rule)) of
        (SOME (_, _, Var (v, _)), SOME (D, _, u)) =>
          D <> Concept_Type.base_name thy andalso not (is_Var (Term.head_of u)) andalso
          member (op =) (Term.add_var_names u []) v
      | _ => false);
    val rules =
      map Form.thm_of kept
      |> Proof_Context.export ctxt (Proof_Context.init_global thy)
      |> map (Thm.trim_context o Drule.zero_var_indexes);
    val items =
      map2 (fn fact => fn rule =>
        let
          val mark = mark_of fact;
          val own = is_none mark andalso own_rule rule;
          val parts = rule_parts thy rule;
        in
          {rule = rule,
           mark =
            if own then SOME {over = #3 parts, premise = NONE, rule = rule, by_item_rule = true}
            else mark,
           instance = mentions_instance thy (Thm.prop_of rule), own = own, parts = parts}
        end)
        kept rules;
    (*the constants of the structure terms of the items, for the fast step (fast_step)*)
    val constants =
      let
        val T = fastype_of S;
        val consts = distinct (op =) (fold (Term.add_consts o structure_of) kept []);
        val closed =
          consts |> forall (fn (_, U) =>
            null (Term.add_tvarsT U []) andalso
            subset (op =) (Term.add_tfreesT U [], Term.add_tfreesT T []));
      in
        if closed then SOME (Logic.varifyT_global T, map (apsnd Logic.varifyT_global) consts)
        else NONE
      end;
    (*an item with further premises is no candidate for a goal with schematic variables (27)*)
    val reach =
      fold_index (fn (i, item as {rule, mark, ...}: item) =>
          (case mark of
            SOME {by_item_rule = true, ...} =>
              (may_pass_over item andalso Thm.nprems_of rule = 1) ?
                fold (fn C => Symtab.cons_list (C, i))
                  (Concept_Package.concepts_given thy (concept_of (nth kept i)))
          | _ => I))
        items Symtab.empty
      |> Symtab.map (K rev);
  in
    Activation.map
      (Symtab.update (name, {items = items, constants = constants, reach = reach})) thy
  end;


(* what a declaration puts into the table *)

(*each premise of th from the first: discharged by the theorem that proof gives for it, or
  moved behind the others, which keep their order*)
fun discharge_prems proof th =
  let
    fun discharge 0 th' = th'
      | discharge n th' =
          discharge (n - 1)
            (case proof (Thm.prem_of th' 1) of
              SOME h => Thm.implies_elim th' h
            | NONE => Thm.permute_prems 0 1 th');
  in discharge (Thm.nprems_of th) th end;

(*the names fixed for the term and the type variables of a theorem*)
type renaming = (indexname * string) list * (indexname * string) list;

(*what the term and the type variables of th are called once Drule.zero_var_indexes renames them*)
fun zero_index_renames th =
  let
    val (renameT, rename) = Term_Subst.zero_var_indexes_inst Name.context [Thm.full_prop_of th];
    fun renamed y =
      Vars.fold (fn ((y', _), u) => fn z => if y' = y then #1 (dest_Var u) else z) rename y;
    fun renamedT y =
      TVars.fold (fn ((y', _), U) => fn z => if y' = y then #1 (dest_TVar U) else z) renameT y;
  in (renamed, renamedT) end;

(*th in a context made from ctxt that fixes its term and type variables.  A premise concept u is
  discharged where the hidden field of u is literally True; every other premise stays on the
  theorem: nothing is assumed.  Beside it, the names fixed for its variables*)
fun fixed_fact ctxt th =
  let
    val thy = Proof_Context.theory_of ctxt;
    val base = Concept_Type.base_name thy;
    val (((instT, inst), [th1]), ctxt1) = Variable.import true [Thm.transfer thy th] ctxt;
    val renaming =
      (Vars.fold (fn ((xi, _), ct) => cons (xi, #1 (dest_Free (Thm.term_of ct)))) inst [],
       TVars.fold (fn ((xi, _), cT) => cons (xi, #1 (dest_TFree (Thm.typ_of cT)))) instT []);
    fun held (\<^Const_>\<open>Trueprop for \<open>Const (c, _) $ u\<close>\<close>) =
          if c = base then Concept_Type.concept_holds ctxt1 u else NONE
      | held _ = NONE;
  in ((discharge_prems held th1, renaming), ctxt1) end;

fun fact_context ctxt th = fixed_fact ctxt th |>> #1;

(*the proposition concept t*)
fun concept_prop thy t =
  HOLogic.mk_Trueprop (Concept_Package.holds (Concept_Type.base_name thy) t);

(*what the rule A ==> P says of the proposition Q: P where A matches Q, in beta-eta normal form*)
fun destructed thy Q rule =
  read_row thy (curry Logic.nth_prem 1) Q rule |> Option.map (#2 o Logic.dest_implies);

(*The judgment at a declaration (2.3 of the search plan): whether every premise of an entry
  ... ==> D w is had from concept w alone.  A structure that is known gives what it presupposes
  and, headed by an instance with premises, what the destruction lemmas of that instance say of
  it; the structures of the concept facts it gets are known in turn.  A concept premise E v is
  had by a fact that gives E on v along parent edges; any other premise by a statement of the
  same shape, the variables of the entry fixed and the others free to be renamed.  It proves
  nothing: the mark it gives only orders solutions*)
fun premises_given thy th =
  let
    val (_, _, w) = the (dest_fact thy (Thm.concl_of th));
    val i = Thm.maxidx_of th + 1;
    (*a statement is a concept fact if it has neither premises nor variables of its own*)
    fun fact_of P =
      if Term.maxidx_of_term P < i then
        Option.map (fn (C, _, u) => (C, u)) (dest_fact thy P)
      else NONE;
    (*it ends: the conditions of an instance are read before its constant is defined, so its
      destruction lemmas bring in only older instances, around the arguments of a known term;
      counting down by the age of instances, only finitely many structures are built*)
    fun close [] _ facts statements = (facts, statements)
      | close (t :: ts) known facts statements =
          let
            (*the own variables of the lemmas stand above those of th*)
            val stated =
              instance_destructions thy t
              |> map_filter (destructed thy (concept_prop thy t) o Thm.incr_indexes i);
            val got = Concept_Package.presupposed thy t @ map_filter fact_of stated;
            val structures = distinct (op aconv) (map #2 got) |> subtract (op aconv) known;
          in
            close (ts @ structures) (known @ structures) (got @ facts) (stated @ statements)
          end;
    val (facts, statements) = close [w] [w] [(Concept_Type.base_name thy, w)] [];
    (*th first, so that only the statement's own variables are renamed*)
    fun shape P = canonical (Logic.mk_implies (Thm.prop_of th, P));
    val shapes = map shape statements;
    (*a premise as a fact comes in: its outer parameters schematic*)
    fun as_fact prem =
      Term.subst_bounds
        (rev (map_index (fn (k, (x, T)) => Var ((x, i + k), T)) (Term.strip_all_vars prem)),
         Term.strip_all_body prem);
    fun had prem =
      (case dest_fact thy prem of
        SOME (E, _, v) => exists (fn fact => gives_along_parent_edges thy fact (E, v)) facts
      | NONE => member (op aconv) shapes (shape (as_fact prem)));
  in forall had (Thm.prems_of th) end;

(*the mark of an entry that a declaration stores: the judgment at a declaration*)
fun stored_safety thy th =
  if Thm.no_prems th orelse premises_given thy th then Safe_By_System else Unsafe;

(*What th gives to the table of the theory of outer, its context: every entry that it reaches
  when it is taken apart in its fact_context, each once, also one that the theory has already;
  with its premises on it as a fact of a proof has them, and with pos, where the declaration
  that gives it stands.
  stored_own: the entries that the theory gets for what th itself puts, where the registration
  puts them in rows of its own (a rule, an instance, a completion); what th itself puts is then
  left out here.  None: it is put here.  Each with what the variables of th are called in it, as
  the export and zero_var_indexes renamed them; beside them, what its traversal leaves of the
  work that the limit has stopped: the pieces that it recorded, as the theory keeps them; the
  pieces of the theory that it took in and did not begin, with the names that they have gained;
  the pieces of the theory that it began.
  A name that is an entry reached here is the entry that the theory has for it, each entry
  keeping its place through the export; one that th itself puts, the stored own entries; another
  name is an entry of the theory, and stays.  Last, the loops and the limit: said here, but for a
  late pass, whose caller says them for all of its walks (warn_walks)*)
fun destruction_entries stored_own late pos outer th =
  let
    val thy = Proof_Context.theory_of outer;
    val ((fact, renaming), ctxt) = fixed_fact outer th;
    (*for a late pass, known reads a proposition of the traversal as the theory writes it*)
    val late' =
      late |> Option.map (fn {new, known, reach, memos} =>
        {new = new, reach = reach, memos = memos,
         known = known o canonical o singleton (Variable.export_terms ctxt outer)});
    (*the root as destruct_fact reads it*)
    val own =
      (case Form.of_thm ctxt (normal ctxt fact) of SOME f => entries_of ctxt f | NONE => []);
    val variables = Thm.fold_terms {hyps = true} Term.add_free_names fact [];
    val ({put, stopped, loops, ...}, ctxt') =
      destruct_facts variables late' plain Theory_Level [fact] ctxt;
    val walk = (ctxt, (loops, stopped));
    val _ =
      if is_none late then (warn_loops ctxt NONE loops; warn_stopped ctxt stopped) else ();

    val export = Proof_Context.export ctxt' outer;
    (*facts of the traversal, as the theory has them*)
    val outside = map (Form.of_thm outer o Drule.zero_var_indexes) o export;
    val given =
      put
      |> map (fn (source, {fact, ...}: registration, _) => ((entry_prop fact, source), fact))
      |> distinct (eq_pair (op aconv) eq_source o apply2 #1)
      |> is_some stored_own ? filter_out (fn ((prop, source), _) =>
          eq_source (source, Given) andalso member (op aconv) own prop);
    (*one export of all, so that they share one generalization index; th's variables in an
      exported fact are those that the fact before the export lacks, named as fixed_fact fixed
      them: what zero_var_indexes calls each*)
    val pre_export = map (Form.thm_of o #2) given;
    val post_export = export pre_export;
    val exported = map (Form.of_thm outer o Drule.zero_var_indexes) post_export;
    fun renames_of (th0, th1) =
      let
        val (prop0, prop1) = (Thm.full_prop_of th0, Thm.full_prop_of th1);
        val (renamed, renamedT) = zero_index_renames th1;
        val vars = subtract (op =) (Term.add_var_names prop0 []) (Term.add_var_names prop1 []);
        val tvars = subtract (op =) (Term.add_tvar_names prop0 []) (Term.add_tvar_names prop1 []);
        fun by_name names fixed rename xi =
          AList.lookup (op =) fixed xi
          |> Option.mapPartial (fn y => find_first (fn (y', _) => y' = y) names)
          |> Option.map rename;
      in (by_name vars (#1 renaming) renamed, by_name tvars (#2 renaming) renamedT) end;
    val registrations =
      (given ~~ (pre_export ~~ post_export) ~~ exported)
      |> map_filter (fn ((((_, source), _), pair), found) =>
        found |> Option.map (fn fact =>
          (source, {fact = fact, user = false, safety = stored_safety thy (Form.thm_of fact),
            mask = NONE, pos = pos, name = Thm_Name.empty, base = false}: registration,
           renames_of pair)));

    val (pieces, taken_in) = stopped_work ctxt';
    val (of_declarations, recorded) = List.partition of_theory pieces;
    val names_out =
      if null pieces then Termtab.empty
      else
        Termtab.empty
        |> fold (fn (((prop, _), _), SOME f) => Termtab.default (prop, [entry_prop f]) | _ => I)
          (given ~~ exported)
        |> (case stored_own of
              SOME props => fold (fn p => Termtab.default (p, props)) own
            | NONE => I);
    fun names_of (piece: stopped) =
      Termset.make (maps (fn name => the_default [name] (Termtab.lookup names_out name))
        (Termset.dest (#names piece)));
    (*a step as the theory keeps it; the export of a concept fact is a concept fact*)
    val as_kept: stopped_step -> kept_step =
      map_step (Thm.trim_context o Drule.zero_var_indexes o singleton export)
        (Thm.trim_context o Form.thm_of o the o singleton outside o Form.thm_of)
        (K (K ())) (K (K ()));
    (*the bodies of the theory before this writing*)
    val kept_body = Piece_Ids.lookup (#pieces (theory_work thy));
    val delta: work_delta =
      {pieces =
         map (fn piece =>
             let val step = as_kept (#step piece)
             in (kept_id step, {step = step, size = #size piece, names = names_of piece}) end)
           recorded @
         map_filter (fn piece =>
             kept_body (piece_id piece) |> Option.map (fn {step, size, ...} =>
               (piece_id piece, {step = step, size = size, names = names_of piece})))
           of_declarations,
       begun =
         Piece_Ids.keys taken_in |> map_filter (fn id =>
           if exists (fn piece => eq_id (piece_id piece, id)) of_declarations then NONE
           else Option.map (pair id) (kept_body id))};
  in {given = registrations, delta = delta, walk = walk} end;

(*what goes into the table of the theory with th beside the entries of th itself, which its
  declaration gives with its own marks*)
fun activation_entries own = destruction_entries (SOME own) NONE;

(*a late pass (32.5) of the entry th of the theory, whose stored entries are own*)
fun late_entries own late = destruction_entries (SOME own) (SOME late);

type marks = {user: bool, safety: safety, pos: Position.T, name: Thm_Name.T};

(*the entries of a rule itself, strengthened, with the marks of its declaration; what
  strengthening has made has no name*)
fun own_entries ctxt ({user, safety, pos, name}: marks) fact =
  let
    fun itself f = Thm.eq_thm_prop (Form.thm_of f, Form.thm_of fact);
  in
    strengthened ctxt (fact, safety)
    |> map (fn {fact = f, safety = s, base} =>
        {fact = f, user = user, safety = s, mask = NONE, pos = pos,
         name = if itself f then name else Thm_Name.empty, base = base}: registration)
  end;

(*a rule in a theory: its own entries, which the rule puts, and what its theorem gives when it is
  taken apart, with what that leaves of the work that the limit has stopped; all computed on the
  theory that does not have the rule.  The theorem is the rule itself, or that of an instance.
  source: that of the own entries, made of the rule*)
fun entries_of_rule source (marks as {pos, ...}: marks) {rule, theorem} thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val own = own_entries ctxt marks (the (Form.of_thm ctxt rule));
    val {given, delta, ...} = activation_entries (map (entry_prop o #fact) own) pos ctxt theorem;
  in
    (rows_of own_note (map (pair (source rule)) own @ map (fn (s, r, _) => (s, r)) given),
     [delta])
  end;

(*a rule that a deletion can take away*)
val rule_entries = entries_of_rule (Rule o rule_prop);



(* completion at the equations of declarations *)

(*An equation turns its left side l into its right side wherever its premises are given, so a
  goal comes written with the right side, and finds no entry written with l.  A completion of
  an entry against the equations of a declaration is the entry instantiated so that its
  structure term has instances of their left sides, with the conditions of the equations in
  front, brought into its form with all its premises held.  It is stored where the equations
  have rewritten its conclusion and it leaves no variable without value (form_to_store, 33.1),
  as a rule of the system is stored; one made by a step that uses a rewrite of an instance is
  also taken apart (32.4 of CONCEPT_DESIGN_B_REASONING.md).  Each occurrence of a left side has
  an instance of its own, as where the simplifier rewrites it; under binders that instance may
  vary with the bound variables: there the variables of the equation are lifted over the
  binders, and the conditions go in front closed over the binders that they mention.  The
  contextual part is not completed (2.5 of the plan of fact entries).

  How completion goes on from an entry (32.3 of CONCEPT_DESIGN_B_REASONING.md): a step takes
  the equations of one declaration, at a set of occurrences; sets that give the variables of the
  entry the same values and put the same conditions in front are one step (33.2).  It gives
  values where it maps a variable of the entry to a term that is no variable, or two variables to
  one; type variables likewise.  An entry without a record, in the table in its own right or
  made only by steps that gave no values, takes every step.  Another takes a step that gives
  values only where it is not closed and each variable given a value is one that its last step
  giving values brought in; it takes every other step, which leaves its record as it was.  A step
  that gives values brings in the variables of the values, and with the declaration of an
  instance it closes.  No entry takes a declaration that made it, nor one that has passed through
  an instance in a concept that of such an instance (33.4); what the step of such an instance
  makes has passed through it*)

(*whether two occurrences are one: the names of binders do not count*)
val same_occurrence = eq_pair (eq_list (op = o apply2 #2)) (op aconv);

(*the subterms of t that an instance of a left side of ls may equal: the constant at the head of
  that left side with as many arguments; each with the binders around it, the outermost first,
  where it has a loose bound variable, and with none where it has not, and with the numbers of
  the left sides that it may equal.  Each once.  In the order in which they stand in t*)
fun occurrences ls t =
  let
    val shapes = map_index (fn (j, l) => (j, apsnd length (Term.strip_comb l))) ls;
    fun meets u =
      (case Term.strip_comb u of
        (Const (c, _), us) =>
          map_filter (fn (j, (Const (c', _), n)) =>
              if c = c' andalso n = length us then SOME j else NONE
            | _ => NONE) shapes
      | _ => []);
    fun walk binders u found =
      let
        val occurrence = (if Term.is_open u then rev binders else [], u);
        val found' =
          (case meets u of
            [] => found
          | js =>
              if exists (fn (o', _) => same_occurrence (occurrence, o')) found then found
              else (occurrence, js) :: found);
      in
        (case u of
          f $ x => found' |> walk binders f |> walk binders x
        | Abs (x, T, b) => walk ((x, T) :: binders) b found'
        | _ => found')
      end;
  in rev (walk [] t []) end;

(*t, under binders given the outermost first, closed over those that it mentions*)
fun close_over binders t =
  fold_rev (fn (x, T) => fn u =>
      if Term.is_dependent u then Logic.all_const T $ Abs (x, T, u)
      else Term.incr_boundvars ~1 u)
    binders t;

(*a unifier as an instantiation*)
fun unifier_instantiation env =
  let val tyenv = Envir.type_env env in
    Concept_Type.instantiation
      (Vartab.map (K (apsnd (Envir.norm_type tyenv))) tyenv,
       Vartab.map (K (apsnd (Envir.norm_term env))) (Envir.term_env env))
  end;


(*The row of a registration r under a source, with the depth note of what r was made from: its
  depth, none for an entry in its own right, and whether it has passed through an instance in a
  concept; the depth moved from the variables of prop onto those of r's proposition, which r
  calls as renames say (moved_depth)*)
fun noted_row prop renames ((depth, through_body): depth option * bool) source r =
  row_at (place r) source
    (moved_depth prop renames (Thm.prop_of (Form.thm_of (#fact r))) depth, through_body) r;

(*whether the theory, or extra, has an entry of the proposition, as the theory writes it*)
fun known_in thy extra prop =
  Termtab.defined extra prop orelse
  (case prop_structure prop of SOME t => in_theory thy (key_of t, prop) | NONE => false);

(*Which of the rules of reach, made by reached_rules, an entry of the theory, ((key, prop),
  stored), reaches; none for a row of these rules themselves*)
fun entry_reach reach ((key, prop), s: stored) =
  if no_structure_key key then []
  else reach (#concept s, head_name (the (prop_structure prop)));

(*The late passes (32.5) of entries that did not meet the recorded rules new when they were put,
  each entry with its new: each entry is one walked row.  What a pass stores carries the row's
  depth note (noted_row) and the source that its traversal gives.  known: the propositions, as
  the theory writes them, that a road does not follow; reach: made by reached_rules for every
  rule of the walks, once.  The passes share one set of forward_memos: all walk one theory.  They
  speak once for all of them*)
fun late_rows thy known reach (walks: (((string * term) * stored) * term list) list) =
  let
    val outer = Proof_Context.init_global thy;
    val memos = forward_memos outer;
    val passes =
      walks |> map_filter (fn (_, []) => NONE | (((_, prop), s: stored), new) =>
        let
          val th = Thm.transfer thy (first_rule s);
          val {given, delta, walk} =
            late_entries [prop] {new = new, known = known, reach = reach, memos = memos} (#pos s)
              outer th;
        in
          SOME
            ((map (fn (source, r, renames) =>
                noted_row (Thm.prop_of th) renames (#depth s, #through_body s) source r)
              given,
              delta), walk)
        end);
    val _ = warn_walks outer (map #2 passes);
  in (maps (#1 o #1) passes, map (#2 o #1) passes) end;

(*the late passes of the entries for those of the rules that each reaches*)
fun late_rows_reaching thy known rules entries =
  let val reach = reached_rules thy rules
  in late_rows thy known reach (map (fn entry => (entry, entry_reach reach entry)) entries) end;

(*what a step of completion makes, before it is stored: its fact and mark; the declarations
  walked, and its record, the variables brought in by their places in the order of canonical on
  the proposition of the fact, so that completions of one proposition have their records alike;
  whether it has passed through an instance in a concept; whether it is taken apart, as one
  made with an equation that says so is (32.4 of CONCEPT_DESIGN_B_REASONING.md)*)
type completion =
 {fact: Form.fact, safety: safety, walked: string list, record: depth_record option,
  through_body: bool, taken_apart: bool};

(*The form of a theorem, made with the selector Simpset as it is now, where completion stores it
  beside the theorem: none where the conclusion stays as it is; none where it comes to be about
  a bare structure variable, for which the table has no key; none where it leaves a variable
  without value (33.1), and so nothing made of it is stored either*)
fun form_to_store ctxt th =
  let val fact = the (Form.of_thm ctxt th) in
    if canonical (Thm.concl_of (Form.thm_of fact)) aconv
        canonical (Envir.beta_eta_contract (Thm.concl_of th)) orelse
      is_some (schematic_head (Form.conclusion fact)) orelse
      leaves_variable_without_value (Proof_Context.theory_of ctxt) (Form.thm_of fact)
    then NONE else SOME fact
  end;

(*The completions of an entry against the equations of one declaration, given with its name;
  the entry given as its theorem th0, with its mark, its depth and whether it has passed
  through an instance in a concept.  Each set of occurrences whose unification succeeds, and
  whose step the depth allows, gives one, and sets of one step the same (33.2): the occurrences
  are taken one after the other, and of the steps so far the distinct ones are kept, so that the
  time follows their number and not that of the sets.
  Each occurrence of a set is unified, as its abstraction over its binders, with an instance
  of its own of its left side: the variables of the equation, lifted over those binders, with
  indexes of their own for the occurrence; so the instances of two occurrences are independent,
  and one under binders may vary with the bound variables.  The conditions of its equation go
  in front for each occurrence, closed over the binders that they mention; equal ones once.
  None where form_to_store gives none, as where the conclusion stays as the instance has it: no
  equation has rewritten it, a premise of an equation being none of those held.  The mark is
  that of the entry; with a condition in front, the judgment at a declaration, but unsafe where
  the entry is (32.4 of CONCEPT_DESIGN_B_REASONING.md).  ctxt: the context of the theory*)
fun completions ctxt (name, {instance, in_body, rewrites}: equations)
    (th0, safety, depth: depth option, through_body) : completion list =
  let
    val thy = Proof_Context.theory_of ctxt;
    val quiet = Context.Proof (Loop.quiet ctxt);
    val th = Thm.transfer thy th0;
    val prop = Thm.prop_of th;
    val (_, _, t) = the (dest_fact thy (Thm.concl_of th));
    val eqs =
      map (fn {equation, conditions, ...} =>
          (Thm.incr_indexes (Thm.maxidx_of th + 1) (Thm.transfer thy equation), conditions))
        rewrites;
    val lefts = map (left_side o #1) eqs;
    (*the occurrences, numbered; the variables of an equation for the occurrence k are those of
      the equation with their indexes moved by k times width*)
    val found = occurrences lefts t;
    val width = fold (Integer.max o Thm.maxidx_of o #1) eqs (Thm.maxidx_of th) + 1;
    (*the conditions in front of a step, given by its unifier and the conditions of its equations,
      each with the binders of its occurrence, in the order of the occurrences*)
    fun conditions (env, conds) =
      conds |> map (fn (binders, cond) =>
        Envir.norm_term env cond
        |> close_over (map (apsnd (Envir.norm_type (Envir.type_env env))) binders))
      |> distinct (op aconv);
    val (names, tnames) = canonical_variables prop;
    val vars = rev (Term.add_vars prop []);
    val tvars = rev (Term.add_tvars prop []);
    (*the variables of th0 that the unifier gives values, with the values; the type variables
      likewise*)
    fun given env =
      let
        val images = map (fn v => (#1 v, Envir.norm_term env (Var v))) vars;
        val timages = map (fn v => (#1 v, Envir.norm_type (Envir.type_env env) (TVar v))) tvars;
        val ys = map_filter (fn (_, Var (y, _)) => SOME y | _ => NONE) images;
        val tys = map_filter (fn (_, TVar (y, _)) => SOME y | _ => NONE) timages;
        fun twice zs z = length (filter (fn z' => z' = z) zs) > 1;
      in
        (filter (fn (_, Var (y, _)) => twice ys y | _ => true) images,
         filter (fn (_, TVar (y, _)) => twice tys y | _ => true) timages)
      end;
    val record = Option.mapPartial #record depth;
    fun allowed ([], []) = true
      | allowed (valued, valuedT) =
          (case record of
            NONE => true
          | SOME {closed, brought = (is, js)} =>
              not closed andalso
              subset (op =) (map #1 valued, map (nth names) is) andalso
              subset (op =) (map #1 valuedT, map (nth tnames) js));
    (*what the step brings in: the variables of the values; where it gives none, those that the
      entry had brought in, as the step renames them*)
    fun brought_in env ([], []) =
          (case record of
            NONE => ([], [])
          | SOME {brought = (is, js), ...} =>
              (map (fn i => #1 (Term.dest_Var (Envir.norm_term env (Var (nth vars i))))) is,
               map (fn i =>
                  #1 (Term.dest_TVar (Envir.norm_type (Envir.type_env env) (TVar (nth tvars i)))))
                js))
      | brought_in _ (valued, valuedT) =
          (fold (Term.add_var_names o #2) valued [],
           fold (Term.add_tvar_names o #2) valued (fold (Term.add_tvar_namesT o #2) valuedT []));
    (*the term that tells a step from the others: the conditions in front, and the proposition of
      the entry with the values of its variables; as in the table, the names of variables do not
      count*)
    fun step_term (step as (env, _)) =
      canonical
        (Logic.list_implies
          (conditions step, Term_Subst.instantiate (unifier_instantiation env) prop));
    (*a step with the occurrence k, at its left side j, too.  None where that does not unify, or
      the depth does not allow it: then it allows none that goes on from it.  The occurrence is
      normalised first: the occurs check of Pattern.unify does not reduce what it looks at, and
      could tell sets of one step apart*)
    fun extended (k, (binders, u), j) ((env, conds), apart) =
      let
        val lifted = Logic.incr_indexes (map #2 binders, k * width);
        val (e, n) = nth eqs j;
        val env' =
          Pattern.unify quiet
            ((u, lifted (nth lefts j)) |> apply2 (fold_rev Term.abs binders)
              |>> Envir.norm_term env) env;
        val conds' = conds @ map (pair binders o lifted) (take n (Thm.prems_of e));
      in
        if allowed (given env')
        then SOME ((env', conds'), apart orelse #taken_apart (nth rewrites j))
        else NONE
      end
        handle Pattern.Unif => NONE | Pattern.Pattern => NONE | ListPair.UnequalLengths => NONE;
    (*the steps so far by their terms; one that comes again is taken apart where either is*)
    fun add_step (step, apart) =
      Termtab.map_default (step_term step, (step, apart))
        (apsnd (fn apart' => apart' orelse apart));
    val no_step = ((Envir.empty (length found * width - 1), []), false);
    (*the steps, and each of them, or none, with the occurrence k too*)
    fun with_occurrence (k, (occurrence, js)) steps =
      fold add_step
        (maps (fn step => map_filter (fn j => extended (k, occurrence, j) step) js)
          (no_step :: map #2 (Termtab.dest steps)))
        steps;
    fun completion (step as (env, _), taken_apart) =
      let
        val valued = given env;
        val conds = conditions step;
        val inst = Concept_Type.certify ctxt (unifier_instantiation env);
        val instantiated =
          Thm.instantiate inst th
          |> fold_rev (Thm.implies_intr o Thm.cterm_of ctxt) conds;
        (*indexes zero before the form, which keeps them, so that the names of the variables
          brought in are those of the fact*)
        val (renamed, renamedT) = zero_index_renames instantiated;
        val (bs, bTs) = brought_in env valued;
        val gives = not (null (#1 valued) andalso null (#2 valued));
      in
        form_to_store ctxt (Drule.zero_var_indexes instantiated) |> Option.map (fn fact =>
          let
            val rule = Form.thm_of fact;
            val (names', tnames') = canonical_variables (Thm.prop_of rule);
            val brought =
              (places_in names' (map renamed bs), places_in tnames' (map renamedT bTs));
          in
            {fact = fact,
             safety =
               if not (null conds) andalso safety <> Unsafe then stored_safety thy rule
               else safety,
             walked = name :: walked_by depth,
             record =
               if gives then
                 SOME
                  {closed = (case record of SOME r => #closed r | NONE => false) orelse instance,
                   brought = brought}
               else
                 Option.map (fn {closed, ...} => {closed = closed, brought = brought}) record,
             through_body = through_body orelse in_body, taken_apart = taken_apart}
          end)
      end;
  in
    fold with_occurrence (map_index I found) Termtab.empty
    |> Termtab.dest |> map_filter (completion o #2)
  end;

(*The completions of a stored entry against the declarations that it takes, of those given for
  it: not one that made it, nor that of an instance in a concept where it has passed through
  one.  Each with the proposition of the entry and its position*)
fun entry_completions ctxt declarations ((_, prop), s: stored) =
  let
    fun takes (name, {in_body, ...}: equations) =
      not (member (op =) (walked_by (#depth s)) name) andalso
      not (#through_body s andalso in_body);
  in
    declarations s |> filter takes |> maps (fn declaration =>
      completions ctxt declaration (first_rule s, #safety s, #depth s, #through_body s)
      |> map (fn completion => (prop, completion, #pos s)))
  end;

(*whether one of the left sides ls matches in t, whose variables are given no values; a bound
  variable around the place is a fixed variable there, as the simplifier has it*)
fun matches_within thy ls t =
  occurrences ls t |> exists (fn ((binders, u), js) =>
    let
      val bounds = map_index (fn (i, (_, T)) => Free (Name.bound i, T)) (rev binders);
      val u' = Term.subst_bounds (bounds, u);
    in exists (fn j => Pattern.matches thy (nth ls j, u')) js end);

(*The completion of a stored entry for rules that the user has added to the selector Simpset, given
  by the left sides of their rewrite rules (33.6).  An added rule changes how entries are formed,
  so where one of the left sides matches in the structure term of the entry as it stands, the
  entry is formed again: once, whichever of them match, and with no value given to its
  variables.  Its record and its mark stay, for nothing goes in front; the premises of a rule
  are those of the user (32.4), so a conditional rule rewrites where the premises of the entry
  give its own*)
fun selector_completion ctxt lefts ((_, prop), s: stored) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val th = Thm.transfer thy (first_rule s);
    val (_, _, t) = the (dest_fact thy (Thm.concl_of th));
  in
    if not (matches_within thy lefts t) then NONE
    else
      form_to_store ctxt th |> Option.map (fn fact =>
        (prop,
         {fact = fact, safety = #safety s, walked = walked_by (#depth s),
          record =
            Option.mapPartial #record (#depth s)
            |> Option.map
              (moved_record (Thm.prop_of th) (SOME, SOME) (Thm.prop_of (Form.thm_of fact))),
          through_body = #through_body s, taken_apart = false}: completion,
         #pos s))
  end;

(*the entries of the theory that rules of the selector Simpset with these left sides can meet*)
fun entries_with_left_sides thy lefts = entries_with thy (map head_constant lefts);

(*The rows that completions put, each given with the proposition of the entry completed and
  the position of that entry, as a rule of the system is stored: the own entries of each,
  strengthened, under the source Completion of that proposition; and of one that is taken apart,
  what that gives, under the source Given, once for those of one proposition, a row for each of
  them.  Each row has the depth of its completion, on the row's own proposition, and passes
  through an instance in a concept where it does.  Beside the rows, what the traversals leave of
  the work that the limit has stopped.  seen: the propositions put in the rounds before, which,
  with the table and the own rows, a road of a late pass does not follow*)
fun completion_entries ctxt seen (made: (term * completion * Position.T) list) =
  let
    val thy = Proof_Context.theory_of ctxt;
    (*the row of a registration r under a source, for a completion of the proposition of th*)
    fun completion_row source th renames
        ({walked, record, through_body, ...}: completion) r =
      noted_row (Thm.prop_of th) renames
        (SOME {walked = walked, record = record}, through_body) source r;
    val own_by_made =
      made |> map (fn (completed, c as {fact, safety, taken_apart, ...}, pos) =>
        (taken_apart,
         own_entries ctxt {user = false, safety = safety, pos = pos, name = Thm_Name.empty} fact
         |> map (completion_row (Completion completed) (Form.thm_of fact) (SOME, SOME) c)));
    val own = maps #2 own_by_made;
    val own_props = Termtab.make_set (map (#2 o #1) own);
    (*the own rows of a completion stored alone meet the recorded rules by a late pass (4.2 of
      the plan of part c), each entry once, as the table will have it: two declarations may give
      one completion; those of one taken apart meet them in its traversal*)
    val alone = maps #2 (filter_out #1 own_by_made);
    val (late, late_deltas) =
      if null alone then ([], [])
      else
        late_rows_reaching thy
          (fn prop => known_in thy seen prop orelse Termtab.defined own_props prop)
          (recorded_rules thy)
          (table_entries (put_rows alone Symtab.empty));
    val given =
      fold (fn (made1 as (_, {fact, taken_apart, ...}, _)) =>
          taken_apart ? Termtab.map_default (entry_prop fact, (made1, [])) (apsnd (cons made1)))
        made Termtab.empty
      |> Termtab.dest |> map (fn (_, ((_, {fact, ...}, pos), group)) =>
        let
          val th = Form.thm_of fact;
          val {given = rs, delta, ...} = activation_entries (entries_of ctxt fact) pos ctxt th;
        in
          (maps (fn (_, c, _) =>
              map (fn (source, r, renames) => completion_row source th renames c r) rs)
            group,
           delta)
        end);
  in (own @ late @ maps #1 given, late_deltas @ map #2 given) end;

(*What a pass stores, given the completions that begin it: these, the completions of what they
  store against the recorded declarations that it takes, and so on; beside it, what the
  traversals leave of the work that the limit has stopped.  What a round stores is read as the
  table will have it: the entries of one proposition joined.  An entry that the theory has, or
  that the pass has completed, is completed again only where the round joins it into an entry
  that completion takes further (completion_covers).  Each step walks a declaration more, and an
  entry is joined into a more open one a bounded number of times, so the pass ends, also where
  the right side of an equation has an instance of its own left side or of that of another.
  seen: the entries of the pass so far, each as it was completed*)
fun pass_entries ctxt seen first =
  let
    val thy = Proof_Context.theory_of ctxt;
    val meeting = declarations_meeting thy o entry_constants thy;
    fun had seen (place as (_, prop)) =
      (case (theory_entry thy place, Termtab.lookup seen prop) of
        (SOME s, SOME s') => SOME (join_entries (s, s'))
      | (s, NONE) => s
      | (NONE, s') => s');
    fun rounds _ [] = ([], [])
      | rounds seen made =
          let
            val (rows, deltas) =
              completion_entries ctxt seen made;
            val stored =
              table_entries (put_rows rows Symtab.empty)
              |> map_filter (fn (place, s) =>
                  (case had seen place of
                    NONE => SOME (place, s)
                  | SOME s0 =>
                      let val s' = join_entries (s0, s)
                      in if completion_covers (s0, s') then NONE else SOME (place, s') end));
            val seen' = fold (fn ((_, prop), s) => Termtab.update (prop, s)) stored seen;
            val (rows', deltas') = rounds seen' (maps (entry_completions ctxt meeting) stored);
          in (rows @ rows', deltas @ deltas') end;
  in rounds seen first end;

(*The completion of a theory against the declaration of this name, which it has just recorded:
  the entries that its equations can meet, and the pass that they begin*)
fun complete_declaration name =
  write_theory (fn thy =>
    let
      val ctxt = Proof_Context.init_global thy;
      val declaration = (name, the (equations_of thy name));
      val met = entries_with thy (declaration_heads (#2 declaration));
    in
      pass_entries ctxt Termtab.empty (maps (entry_completions ctxt (K [declaration])) met)
    end);

(*the declaration recorded with these equations, which are all of its equations; then the
  entries of the theory completed against it.  Nothing where there are no equations*)
fun complete_against _ [] = I
  | complete_against declaration equations =
      record_declaration declaration equations #>
      complete_declaration (declaration_name declaration);

(*The equations of an instance that the type layer gives (33.1 of
  CONCEPT_DESIGN_B_REASONING.md): its source equations, the equations of its views with their
  sources; and the values of its fields.  Every premise of these is a condition.  A member
  without a constant has none*)
fun type_layer_equations thy (Instance c) =
      map (fn e => {equation = e, conditions = Thm.nprems_of e, taken_apart = false})
        (Concept_Type.instance_equations thy c @ Concept_Type.instance_field_equations thy c)
  | type_layer_equations _ (Concept_Definition _) = [];

(*The equations of the concept of this name, which the type layer gives: the projection equations
  and the values of the fields that its headers map or give, as one declaration.  They are in its
  selector Simpset already*)
fun add_concept_equations name thy =
  complete_against (Concept_Definition name)
    (map (fn e => {equation = e, conditions = 0, taken_apart = false})
      (Concept_Type.concept_equations thy name)) thy;

(*What a writing stores of rows registered first: these, and what the completion pass stores,
  beginning with the completions of those rows that the theory does not have as they are, and
  with more; beside it, the work that the limit has stopped*)
fun completing thy (registered, deltas) more =
  let
    val ctxt = Proof_Context.init_global thy;
    val begun =
      table_entries (put_rows registered Symtab.empty)
      |> map_filter (fn (place, s) =>
          (case theory_entry thy place of
            NONE => SOME (place, s)
          | SOME s0 =>
              let val s' = join_entries (s0, s)
              in if completion_covers (s0, s') then NONE else SOME (place, s') end));
    val (completed, deltas') =
      pass_entries ctxt (Termtab.make (map (fn ((_, prop), s) => (prop, s)) begun))
        (maps (entry_completions ctxt (declarations_meeting thy o entry_constants thy)) begun @
         more ctxt);
  in (registered @ completed, deltas @ deltas') end;

(*Every registration in a theory: the rows that made gives are completed against the recorded
  declarations, in the same writing (not their simplified shapes, which write_theory adds
  after).  The entries are completed as the rows give them, joined.  One that is new to the
  theory is completed; one that the theory has only where the registration joins it into an
  entry that completion takes further (completion_covers): a more open depth, a stronger mark,
  or one that has not passed through an instance in a concept*)
fun register_theory (made: theory -> row list * work_delta list) =
  write_theory (fn thy => completing thy (made thy) (K []));

(*The forward-acting rule, which the theory already fetches, recorded (32.2); the entries of the
  theory that reach it are walked for it, as if it had been there when they were put (32.5).  A
  rule that the theory has completed already is not walked for again: stored again, the rows of
  a rule about an arbitrary structure can only be strengthened, and a forward-use rule is used
  once under its least key (extractions_for)*)
fun complete_rule rule thy =
  if completed_in thy (rule_declaration_name rule) then thy
  else
    thy
    |> record_forward_acting rule
    |> register_theory (fn thy' =>
        late_rows_reaching thy' (known_in thy' Termtab.empty) [rule] (theory_entries thy'));

(*The beginning of a theory with several parents (32.6 of CONCEPT_DESIGN_B_REASONING.md).  The merge
  has the entries of every parent and their declarations.  An entry is completed against a
  declaration unless some parent has completed against the declaration and has an entry there
  that covers the merged one: against a pending declaration, the entries that its equations can
  meet; against every declaration that they can meet, the entries that the merge joined from
  two that are not one object.  A forward-acting rule is due at an entry that reaches it where it
  is pending: at a joined place a parent that has recorded it has walked the entry, and the
  products' notes join as the entries' do; the entry is walked once for the rules due there,
  unless one parent has done them all (32.5, 32.6).  So is a rule added to the selector Simpset
  (33.6), at the entries that it rewrites; one that a parent has deleted comes back from another
  as an addition, for the record of the first has it no more.  Where every parent has completed
  against everything, nothing is done.  One writing; Theory.at_begin applies its functions until
  none has anything to do; after this one nothing is pending*)
fun complete_merge thy =
  let
    val {pending, joined} = merge_state thy;
    val parents = Theory.parents_of thy;
    fun done_in name (place, s) parent =
      completed_in parent name andalso
      (case theory_entry parent place of SOME s0 => completion_covers (s0, s) | NONE => false);
    fun due name entry = not (exists (done_in name entry) parents);
    val at_pending =
      Symtab.keys pending |> maps (fn name =>
        (case equations_of thy name of
          SOME equations =>
            entries_with thy (declaration_heads equations)
            |> filter (due name) |> map (rpair (name, equations))
        | NONE => []));
    val at_joined =
      joined |> maps (fn place =>
        (case theory_entry thy place of
          SOME s =>
            declarations_meeting thy (entry_constants thy s)
            |> filter (fn (name, _) =>
                not (Symtab.defined pending name) andalso due name (place, s))
            |> map (pair (place, s))
        | NONE => []));
    val pending_rules =
      recorded_rules thy |> map (fn rule => (rule_declaration_name rule, rule))
      |> filter (fn (name, _) => Symtab.defined pending name);
    val pending_selector_rules =
      recorded_selector_rules thy |> filter (fn (name, _) => Symtab.defined pending name);
    val reach = reached_rules thy (map #2 pending_rules);
    fun rules_due entry =
      let
        val reached = entry_reach reach entry;
        val due =
          pending_rules
          |> filter (fn (_, rule) => member (op aconv) reached (forward_acting_prop rule));
      in
        if exists (fn p => forall (fn (name, _) => done_in name entry p) due) parents then []
        else map (forward_acting_prop o #2) due
      end;
    val walks =
      if null pending_rules then []
      else map (fn entry => (entry, rules_due entry)) (theory_entries thy);
  in
    thy
    |> write_theory (fn thy' =>
        completing thy' (late_rows thy' (known_in thy' Termtab.empty) reach walks)
          (fn ctxt =>
            maps (fn (entry, declaration) => entry_completions ctxt (K [declaration]) entry)
              (at_pending @ at_joined) @
            map_filter (fn entry =>
                selector_completion ctxt
                  (pending_selector_rules |> filter (fn (name, _) => due name entry) |> maps #2)
                  entry)
              (entries_with_left_sides thy' (maps #2 pending_selector_rules))))
    |> merge_done
  end;

val _ =
  Theory.setup (Theory.at_begin (fn thy =>
    let val {pending, joined} = merge_state thy in
      if Symtab.is_empty pending andalso null joined then NONE else SOME (complete_merge thy)
    end));

(*The rule that states prop leaves the data of Concept_Package where it is an entailment that the
  user registered (30), then the part of the theory (unregister_theory), with its record where it
  is an introduction rule about an arbitrary structure or such an entailment; what the sources
  that stay put there is registered again, and so completed again as every registration is,
  without the entailment: both deletions so (31.6).  It may have been there before a rule was
  added to the selector Simpset, whose completion of it has left with it: it is completed for
  these rules too.  Whether the rule was there*)
fun unregister_and_complete prop thy =
  (case unregister_theory prop (Concept_Package.delete_entailment prop thy) of
    SOME (put_back, thy') =>
      (true,
       thy' |> write_theory (fn thy'' =>
        completing thy'' (put_back, []) (fn ctxt =>
          map_filter (selector_completion ctxt (maps #2 (recorded_selector_rules thy'')))
            (table_entries (put_rows put_back Symtab.empty)))))
  | NONE => (false, thy));


(* declarations *)

(*rules of the system, each with its mark and whether what it puts has passed through an
  instance in a concept (through_body): one writing for all of them, at the position pos, each
  with the name that name_of gives it.  source: as for entries_of_rule*)
fun system_entries source name_of pos rules =
  register_theory (fn thy =>
    rules
    |> map (fn {rule, safety, through_body} =>
        entries_of_rule source
          {user = false, pos = pos, safety = safety, name = name_of rule}
          {rule = rule, theorem = rule} thy
        |>> through_body ? map row_through_body)
    |> split_list |>> flat ||> flat);

(*rules of the system without names: those of an import, whose copies have none, and the rule
  that a rewrite proves*)
val add_system_entries = system_entries (Rule o rule_prop) (K Thm_Name.empty);

(*Of a left side l = V u, V a nonempty chain of views of major parents: u, where it is a
  variable or has one at its head.  An equation with such a left side would rewrite V of every
  structure of that type, or of every application of the variable.  Schematic in a stored
  rewrite, where no rule can stand for it, as its key would be schematic; fixed where zone C
  reads the equation before it is stored (Concept_Instance.check_variable_left_side)*)
fun variable_below_views thy l =
  (case Concept_Type.strip_major_views thy l of
    (_ :: _, u) => (case Term.head_of u of Var _ => SOME u | Free _ => SOME u | _ => NONE)
  | ([], _) => NONE);

(*The rule about concept that a rewrite A ==> V u = r proves, V a chain of views of major
  parents: A ==> concept r ==> concept (V u), whose entry is A ==> concept r' ==> concept u.
  So a fact that the rewrite takes from the form V u still gives concept u, as strengthening
  gives it on that form.  A rewrite l == r is read as l = r.  None where strengthening gives
  nothing on u either: V empty, u a variable or under one at its head (variable_below_views),
  a view of a field at the head of u, the hidden field of u literally True.  None where it adds
  nothing: a concept premise is about u below views, and gives concept u by itself.  None that
  leaves a variable without value or has a premise that is no formula of HOL*)
fun rewrite_concept_rule thy e =
  let
    val ctxt = Proof_Context.init_global thy;
    val l = left_side e;
    val (views, u) = Concept_Type.strip_major_views thy l;
    val nothing_on_u =
      is_some (variable_below_views thy l) orelse
      (case Term.head_of u of
        Const (c, _) => is_some (Concept_Type.view_concept thy c)
      | _ => false);
  in
    if null views orelse nothing_on_u orelse is_some (Concept_Type.concept_holds ctxt u)
    then NONE
    else
      let
        (*an equation between propositions, which has no such form, does not come here: its left
          side is under no view*)
        val e' =
          (case Logic.strip_imp_concl (Thm.prop_of e) of
            \<^Const_>\<open>Pure.eq _ for _ _\<close> => e RS @{thm meta_eq_to_obj_eq}
          | _ => e);
        val P = Term.head_of (Concept_Package.holds (Concept_Type.base_name thy) l);
        val i = Thm.maxidx_of e' + 1;
        val rule =
          e' RS infer_instantiate ctxt [(("P", i), Thm.cterm_of ctxt P)]
            (Thm.incr_indexes i @{thm ssubst});
        (*u as the rule has it, its variables renamed by the resolution*)
        val u' = Concept_Type.below_major_views thy (#3 (the (dest_fact thy (Thm.concl_of rule))));
        fun on_u prem =
          is_concept_premise thy prem andalso
          (case dest_fact thy (Logic.strip_assums_concl prem) of
            SOME (_, _, w) => Concept_Type.below_major_views thy w aconv u'
          | NONE => false);
      in
        if exists on_u (Thm.prems_of rule) orelse leaves_variable_without_value thy rule orelse
          is_some (meta_premise ctxt rule)
        then NONE else SOME rule
      end
  end;

(*the rules about concept that equations of the selector Simpset prove (rewrite_concept_rule),
  registered in the theory: unsafe, without names, at pos, in the form that the equations give*)
fun add_rewrite_concept_rules pos through_body equations thy =
  (case map_filter (rewrite_concept_rule thy) equations of
    [] => thy
  | rules =>
      add_system_entries pos
        (map (fn rule => {rule = rule, safety = Unsafe, through_body = through_body}) rules) thy);

(*an instance: its rule goes in as it is, safe, and is not taken apart as a rule; its theorem
  from concept t to the declared concept is taken apart.  pos: where the instance is declared*)
fun add_instance_entries pos (instance as {rule, ...}) =
  register_theory
    (rule_entries
      {user = false, safety = Safe_By_System, pos = pos, name = Concept_Package.name_hint rule}
      instance);

(*The way of an instance declaration to put its rewrites into a selector Simpset and all of its
  equations to completion; those that the type layer gives are not put in, as the selector
  simproc applies them already.  declaration: what declares them, which gives all of its
  equations in one call; conditioned: each rewrite has one condition in front, concept (c ?xs),
  which the command rewrites left there.  On a theory the rewrites are put into its selector
  Simpset, prepare is applied to it, and then it is completed against them and those the type
  layer gives, as the one declaration: a completion is taken apart where a rewrite of an instance
  is among the equations of its step, and stored alone where only the others are (32.4).  On a
  context, as at a level of a block, the rewrites are put into its selector Simpset and nothing
  more: the application to the theory has recorded the declaration and completed the entries,
  which every context reads, and the contextual part is not completed.  A Concept_Definition, as
  tests feed one, has its equations completed as those of a concept are: not taken apart, and with
  none of the type layer.  Last, on a theory, the rule about concept that each rewrite proves is
  registered (add_rewrite_concept_rules)*)
fun add_equations_after prepare {declaration, conditioned, rewrites, pos} =
  let
    val taken_apart = (case declaration of Instance _ => true | Concept_Definition _ => false);
    fun rewrite e =
      {equation = e, conditions = if conditioned then 1 else 0, taken_apart = taken_apart};
  in
    (*without rewrites the selector Simpset stays the same value*)
    not (null rewrites) ? Concept_Type.map_selector_simpset (Simplifier.add_simps rewrites)
    #> Context.mapping (fn thy =>
      thy
      |> prepare
      |> complete_against declaration
        (map rewrite rewrites @ type_layer_equations thy declaration)
      |> add_rewrite_concept_rules pos (in_body thy declaration) rewrites) I
  end;

val add_instance_equations = add_equations_after I;

(*An instance, its entries and then its equations: the entries are formed with its rewrites, and
  the completion, which searches for concept facts about the instance, finds them*)
fun add_instance entries (equations as {pos, ...}) =
  add_equations_after (add_instance_entries pos entries) equations;

(*A rule that the user adds to the selector Simpset (33.6 of CONCEPT_DESIGN_B_REASONING.md, 6.6 of
  CONCEPT_DESIGN_E_IMPORT.md): the rule put in and recorded, and the entries that it rewrites as
  they stand completed (selector_completion); what that stores is stored as every completion is,
  alone.  An entry registered from now on is formed with the rule.  A rule that the selector
  Simpset has already is followed too: so a fixed rule or an equation of an instance that a
  merge has brought back, which the merge does not follow.  Last the rule about concept that it
  proves, as for a rewrite of an instance: each equation of the selector Simpset under views of
  major parents needs it (5.1).  pos: where the attribute stands*)
fun add_selector_rule pos th thy =
  let
    val thy' =
      Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.add_simp th)) thy;
    val rewrite_rules = Concept_Type.selector_rewrite_rules (Proof_Context.init_global thy') th;
    val lefts = map #1 rewrite_rules;
  in
    thy'
    |> record_selector_rule (selector_rule_name (rule_prop th), lefts)
    |> write_theory (fn thy'' =>
        let val ctxt = Proof_Context.init_global thy'' in
          pass_entries ctxt Termtab.empty
            (map_filter (selector_completion ctxt lefts) (entries_with_left_sides thy'' lefts))
        end)
    (*a rewrite rule of another relation than == proves none*)
    |> add_rewrite_concept_rules pos false
        (filter (can Logic.dest_equals o Thm.concl_of) (map #2 rewrite_rules))
  end;

(*The rule taken out of the selector Simpset, and out of the record where the user has added it.
  Nothing is formed again: every entry stays, those that the rule has completed and the rule
  about concept among them (33.6); a merge with a theory that still has the rule brings it back*)
fun delete_selector_rule th =
  Context.theory_map (Concept_Type.map_selector_simpset (Simplifier.del_simp th)) #>
  forget_declaration (selector_rule_name (rule_prop th));

(*What the declaration of a concept C registers on views (5 of the plan of the reasoner): the rules
  of its views and of its assumptions under views of major parents, and the fact
  concept (C.q ?S) of each view with a qualifier, as the type layer has proved it*)

(*The mark of a rule C ?S ==> D (V ?S).  E: the concept that declares the first view of V, so that
  the term V ?S presupposes E ?S.  Safe by the system where E ?S gives C ?S, as for every view.
  Safe like a rule of the user where E ?S and the conclusion together give C ?S: where they give
  every conjunct of the concepts from C up to E, and none is an assumption of another kind.
  Else unsafe.  It reads the rows of the definitions*)
fun safety_on_views thy C {rule, concept = D, views} =
  let
    val (_, _, S) = the (dest_fact thy (Thm.prem_of rule 1));
    val E = the (Concept_Type.view_concept thy (hd views));
    val presupposed = (E, S);
    fun given fact = exists (fn fact' => gives_along_parent_edges thy fact' fact)
      [presupposed, (D, Concept_Type.apply_views thy views S)];
    fun up_to_E A =
      A = E orelse
      (#components (Concept_Package.the_concept thy A) |> forall (fn {kind, ...} =>
          (case kind of
            Concept_Package.Major P => up_to_E P
          | Concept_Package.Edge (P, []) => given (P, S)
          | Concept_Package.Plain => false
          | _ => true)) andalso
        Concept_Package.view_rules thy A |> forall (fn {concept = P, views = views', ...} =>
          given (P, Concept_Type.apply_views thy views' S)));
  in
    if gives_along_parent_edges thy presupposed (C, S) then Safe_By_System
    else if up_to_E C then Safe_By_User
    else Unsafe
  end;

(*the facts that the declaration of a concept stores of its parents, fields and assumptions, each
  by what it states, after the attributes of an assumption, with its name; the predicate concept
  has no declaration, and none*)
fun component_facts thy name =
  these (Option.map #components (Concept_Package.get_concept thy name))
  |> map_filter (fn {name = a, ...} =>
    a |> Option.map (fn a' =>
      (rule_prop (Global_Theory.get_thm_name thy (a', Position.none)), a')));

(*Every concept intro rule that the system makes is a named fact (the owner, 2026-12-09).  An
  item rule that states what the stored fact of a header assumption states, after its
  attributes, has that name; the others are the fact C.item_rules, in the order of the list,
  where there are any.  Named before their entries are registered, which record the names*)
fun name_item_rules name thy =
  let
    val stated = map #1 (component_facts thy name);
    val unnamed =
      item_rules_of thy name |> filter_out (fn rule => member (op aconv) stated (rule_prop rule));
  in
    if null unnamed then thy
    else Concept_Package.note_fact name (Binding.name Concept_Package.item_rules) unnamed thy
  end;

(*The name of the fact of the declaration of the concept C that states th, the names of
  schematic variables not counted: of a parent, a field or an assumption (component_facts), a
  fact concept (C.q ?S), or C.item_rules; empty where none does, as for the rule of an
  assumption under views whose fact an attribute has changed.  The one source of the names that
  the entries registered by the declaration record and that the items of its list have
  (named_items)*)
fun declared_name thy C =
  let
    fun stated a =
      (case Facts.lookup (Context.Theory thy) (Global_Theory.facts_of thy) a of
        SOME {thms, ...} =>
          map (fn (name, th) => (rule_prop th, name)) (Thm_Name.make_list (a, thms))
      | NONE => []);
    val facts =
      if is_none (Concept_Package.get_concept thy C) then []
      else
        component_facts thy C @
        maps (stated o Long_Name.append C)
          (map (Binding.long_name_of o #1) (Concept_Package.view_facts thy C) @
            [Concept_Package.item_rules]);
  in the_default Thm_Name.empty o AList.lookup (op aconv) facts o rule_prop end;

(*The entries of the views of a concept, from the source Given, so that no deletion takes one
  away (14.4 of the plan of item rules): the marks of activation lists rest on the rules of the
  views; the facts concept (C.q ?S), which the declaration stores as C.q.concept, go with them,
  so that nothing that the declaration of a concept registers is deleted.  Each with the name of
  the fact that states it (declared_name)*)
fun add_view_entries name thy =
  let
    val rules =
      Concept_Package.view_rules thy name |> map (fn r =>
        {rule = #rule r, safety = safety_on_views thy name r, through_body = false});
    val facts =
      Concept_Package.view_facts thy name
      |> map (fn (_, th) => {rule = th, safety = Safe_By_System, through_body = false});
    (*where the concept is declared: the name of its predicate*)
    val pos = Name_Space.the_entry_pos (Sign.const_space thy) name;
  in system_entries (K Given) (declared_name thy name) pos (facts @ rules) thy end;

(*The item rules of a concept, the items of its list with their own (3 of the plan of item
  rules): each rule itself, strengthened, with its base fact (own_entries), not taken apart; from
  the source Given, at the position of the declaration of the concept.  Safe by the system where
  each premise, C ?S and the further ones, is a concept fact that a fact presupposed by the
  structure term, down its views, gives along parent edges (27 of CONCEPT_DESIGN_B_REASONING.md);
  else unsafe.  The form of the rule is the rule itself, its premises in order and its conclusion
  D (over ?S), the names of schematic variables not counted; strengthening keeps it, or puts in
  its place the companion that gives it back along parent edges: the gate rests on that.  The
  entry of the rule itself records the name of its fact (declared_name); what strengthening
  makes, none*)
fun register_item_rules name thy =
  (case filter #own (activation_items thy name) of
    [] => thy
  | items =>
      let
        val pos = Name_Space.the_entry_pos (Sign.const_space thy) name;
        val name_of = declared_name thy name;
        fun rows thy' ({rule, ...}: item) =
          let
            val ctxt = Proof_Context.init_global thy';
            val rule' = Thm.transfer thy' rule;
            val (_, _, w) = the (dest_fact thy' (Thm.concl_of rule'));
            val presupposed = Concept_Package.presupposed thy' w;
            fun given prem =
              (case dest_fact thy' prem of
                SOME (E, _, t) =>
                  exists (fn fact => gives_along_parent_edges thy' fact (E, t)) presupposed
              | NONE => false);
            val safety = if forall given (Thm.prems_of rule') then Safe_By_System else Unsafe;
            val fact = the (Form.of_thm ctxt rule');
            val _ = \<^assert> (entry_prop fact aconv canonical (Thm.prop_of rule'));
            val own =
              own_entries ctxt
                {user = false, safety = safety, pos = pos, name = name_of rule'} fact;
          in rows_of own_note (map (pair Given) own) end;
      in
        register_theory (fn thy' =>
          let
            val registered = maps (rows thy') items;
            (*the rows meet the recorded forward-acting rules (26), each entry once: two items
              may have one base fact*)
            val (late, deltas) =
              late_rows_reaching thy' (known_in thy' Termtab.empty) (recorded_rules thy')
                (table_entries (put_rows registered Symtab.empty));
          in (registered @ late, deltas) end) thy
      end);

(*what the declaration of a concept gives: its equations, completed against; the entries of its
  views; then its activation list, whose marks are read off the same rules and the item rules of
  the concepts declared before; then the names of its own item rules, and the rules*)
val _ =
  Theory.setup (Context.theory_map (Concept_Package.Declared.add 0 (fn name =>
    add_concept_equations name #> add_view_entries name #> declare_activation name #>
    name_item_rules name #> register_item_rules name)));

(*a fact that comes into a context: it is taken apart there, and each concept fact of its first
  stage that has no premises is a safe introduction rule of the context.  It gives what rules
  and instances have given, for the lookup table, the loops stopped in its traversal, and
  whether the limit has stopped it.  A run of simp passes the fact over then*)
fun take_in th =
  destruct_facts [] NONE {safe_intro = true, notation = false, masked_entries = false} In_Context
    [th]
  #> (fn ({products, stopped, loops, ...}, ctxt) =>
    ((products, (loops, stopped)),
     Premise_Registrations.map (Termtab.update (premise_key th, Done)) ctxt));

(*What the attributes concept_intro and extract_concepts have taken in a proof and what waits
  for the lookup table.  An attribute runs on one theorem, before the function on the indexed
  facts gets the fact with all its theorems; that function puts what waits into the lookup
  table, so that it is simplified with the concept facts of the whole fact known*)
structure Taken_Out = Proof_Data
(
  type T = thm list;
  fun init _ = [];
);

(*The declaration of th, which the attribute kind makes, into the table.  An entailment C ?S ==>
  D ?S that the definitions give, C = D or C entails D there, the predicate concept included, is
  ignored with a warning, in both modes (30 of CONCEPT_DESIGN_B_REASONING.md).  The warning of
  7.2 of CONCEPT_ENTAILMENT_WITH_CONDITIONS_PLAN.md where the only concept premise is concept ?S.
  Both are printed on each application to the visible theory, not at an activation; written in
  a locale, once for each interpretation that it has there.  i numbers the premises of th too,
  for the form keeps them in their order; the texts quote th as the user wrote it.  An
  entailment that is not ignored goes into the data of Concept_Package first, so that what
  searches in this registration reads it (30).  The rule is recorded, and the entries of the
  theory that reach it are walked for it (complete_rule)*)
fun register_arbitrary_structure_rule kind safety pos th {fact, concept_only, entailment, rows}
    thy =
  let
    fun warn text = if Context_Position.is_visible_global thy then warning text else ();
    val print = quote o Syntax.string_of_term_global thy;
    val form_th = Form.thm_of fact;
    val concept_of = #1 o the o dest_fact thy;
    val prop = rule_prop th;
  in
    if entailment andalso
      entails thy (concept_of (Thm.prem_of form_th 1)) (concept_of (Thm.concl_of form_th))
    then
      (warn ("The " ^ kind ^ " rule " ^ print (Thm.prop_of th) ^ Position.here pos ^
         " is redundant and thus ignored");
       thy)
    else
      let
        val _ =
          (case concept_only of
            SOME i =>
              warn ("A " ^ kind ^ " rule whose only concept premise is " ^
                print (nth (Thm.prems_of th) i) ^ " performs poorly" ^ Position.here pos)
          | NONE => ());
      in
        thy
        |> entailment ?
            Concept_Package.register_entailment prop (Concept_Package.save_hint th form_th)
        |> add_arbitrary_structure_rule entailment safety pos th fact rows
        |> complete_rule (Arbitrary_Rule prop)
      end
  end;

(*The layer ctxt of a block, a level whose bottom target is no locale or class, when the rule L
  about an arbitrary structure is registered inside the block (32.7; D 11.4): the concept facts
  of its contextual part that reach L are walked for L at the context level, as a fact that
  comes in is taken in (take_in), and the walk puts what it stores into the layer
  (add_contextual).  A masked entry holds under its premise alone, and is not walked.  A road
  does not follow what the theory or the layer has.  What the parts of the products give enters
  the lookup table, as for a fact that comes in (extract_concepts); the loops and the limit are
  said once for all of them (warn_walks)*)
fun complete_layer L ctxt =
  let
    val entries = table_entries (contextual_part ctxt);
    val unmasked =
      entries |> map_filter (fn entry as (_, s: stored) =>
        (case #rules s of Unmasked th => SOME (entry, th) | Masked _ => NONE));
  in
    if null unmasked then ctxt
    else
      let
        val thy = Proof_Context.theory_of ctxt;
        val reach = reached_rules thy [Arbitrary_Rule L];
        val walked =
          map_filter (fn (entry, th) => if null (entry_reach reach entry) then NONE else SOME th)
            unmasked;
        val known = known_in thy (Termtab.make_set (map (#2 o #1 o #1) unmasked)) o canonical;
        val ({products, stopped, loops, ...}, ctxt') =
          destruct_facts []
            (SOME {new = [L], known = known, reach = reach, memos = forward_memos ctxt})
            {safe_intro = true, notation = false, masked_entries = false} In_Context walked ctxt;
      in
        (warn_walks ctxt [(ctxt, (loops, stopped))]; fold enter_lookup products ctxt')
      end
  end;

(*The rule th applied to the level ctxt, where the level is a layer of a block (D 11.4): the
  propositions by which the theory may know it, and the one of them that the theory records as a
  rule about an arbitrary structure, where it records one.  A concept's block and an instance
  context give each level the theorem of the theory; another block gives the level its own, which
  the theory has exported, with the assumptions of the block as premises (32.7): th's own
  proposition, then, where the theory does not record that, the exported one.  None in an
  evaluation, which leaves nothing (D 11.5), and where the bottom target is a locale or a class*)
fun layer_rule ctxt th =
  if Context_Position.application_of ctxt = Context_Position.Evaluation orelse
    is_some (Named_Target.bottom_locale_of ctxt)
  then NONE
  else
    let
      val thy = Proof_Context.theory_of ctxt;
      fun recorded L = is_some (declaration_of thy (rule_declaration_name (Arbitrary_Rule L)));
      val L = rule_prop th;
    in
      if recorded L then SOME ([L], SOME L)
      else
        let
          val L' =
            rule_prop (singleton (Proof_Context.export ctxt (Proof_Context.init_global thy)) th);
        in SOME ([L, L'], if recorded L' then SOME L' else NONE) end
    end;

(*The application of the registration of th to a level that does not speak: where the level is a
  layer of a block, it is completed for the rule that the theory has recorded from this
  registration (layer_rule).  Where the theory has recorded no rule about an arbitrary structure,
  it does nothing: for a forward-use rule no layer is completed (32.7)*)
fun level_registration th context =
  (case context of
    Context.Proof ctxt =>
      (case layer_rule ctxt th of
        SOME (_, SOME L) => Context.Proof (complete_layer L ctxt)
      | _ => context)
  | Context.Theory _ => context);

(*At a deletion on a level, after unregister_contextual where the level had rows of the rules
  whose propositions are rules (a snapshot has no row that the level has not): those rows leave
  the snapshots of the facts capped there too, and each snapshot's contextual part follows its
  own rows, as the level's does (drop_rule_rows, drop_rule_entries).  Where the theory has no
  entry there either, the propositions of the places that left the level's contextual part
  (places) leave the names of the stopped pieces of the context and of the snapshots, as the
  theory forgets them (forget_names), and a piece left without a name is not kept.  So a fact
  taken in again does not see them*)
fun forget_entries rules places ctxt =
  let
    val names = map #2 (filter_out (in_theory (Proof_Context.theory_of ctxt)) places);
    fun forget_piece ({key, step, size, recorder, names = names'}: stopped) : stopped =
      {key = key, step = step, size = size, recorder = recorder,
       names = fold Termset.remove names names'};
    val forget_stopped = filter_out (Termset.is_empty o #names) o map forget_piece;
    (*the snapshots in the seen of a snapshot stay as they are: while a fact is taken apart
      again, no other is, so nothing reads them*)
    fun forget_status (Capped {limit, entries, sources, seen, stopped, taken_in}) =
          let val (left, kept, sources') = drop_rule_rows rules sources in
            Capped
             {limit = limit, entries = drop_rule_entries (left, kept) entries, sources = sources',
              seen = seen, stopped = forget_stopped stopped, taken_in = taken_in}
          end
      | forget_status Not_Capped = Not_Capped;
  in
    ctxt |> Destruction.map (fn {seen, stopped, taken_in} =>
      {seen = Termtab.map (K (map_masked forget_status)) seen,
       stopped = forget_stopped stopped, taken_in = taken_in})
  end;

(*The application of the deletion of th to a level that does not speak, after the one to the
  theory: where the level is a layer of a block and the theory records the rule by neither of
  the propositions of layer_rule, their rows go (unregister_contextual, 32.7), from the
  snapshots of capped facts too, whose contextual parts follow their rows, and what left the
  contextual part leaves the names of the stopped work (forget_entries).  In a block with
  assumptions a rule declared before the block is deleted by its exported proposition, which
  the theory has not: the theory keeps the rule, and so does the level.  A rule that the theory
  never records, as a rule of the table, has no row on a level, and nothing goes*)
fun level_deletion th context =
  (case context of
    Context.Proof ctxt =>
      (case layer_rule ctxt th of
        SOME (props, NONE) =>
          (case unregister_contextual props ctxt of
            SOME (left, ctxt') => Context.Proof (forget_entries props left ctxt')
          | NONE => context)
      | _ => context)
  | Context.Theory _ => context);

(*What concept_intro makes of th in its context (check_rule).  In a theory, where check_rule
  refuses th for its conclusion about an arbitrary structure and the check of
  concept_extraction accepts th without a word, the refusal points to that attribute (28 of
  CONCEPT_DESIGN_B_REASONING.md)*)
fun check_rule_in context th =
  let val ctxt = Context.proof_of context in
    check_rule ctxt th
    handle ERROR msg =>
      (case (context, Form.of_thm ctxt th) of
        (Context.Theory _, SOME fact) =>
          if is_some (schematic_head (Form.conclusion fact)) andalso
            (case extraction_verdict ctxt th of Accepted => true | _ => false)
          then
            error (arbitrary_conclusion ctxt (Form.concept (Form.conclusion fact)) ^ " " ^
              declare_instead "concept_extraction")
          else error msg
      | _ => error msg)
  end;

(*pos: where the attribute stands.  In a proof, and on an assumption of a statement, the
  attribute runs before the function on the indexed facts: it takes the table of the concept
  cache out (take_table_out), takes the rule in itself, and then puts the entries of the rule
  with the marks of the declaration, under Given as what taking it in put: so the rows that a
  deletion on a level keeps have those marks (unregister_contextual), also where the theory has
  the entries only by the rules of the two kinds (add_contextual).  Put first, they would
  hide the rule from what takes it apart.  What it takes out waits in Taken_Out.  On a level
  of a local theory it does nothing but warn where speaks holds.  An introduction rule about an
  arbitrary structure goes into the table, in the theory alone*)
fun register_rule {safe} pos th context =
  let
    val arbitrary = "concept_intro rule about an arbitrary structure";
    val safety = if safe then Safe_By_User else Unsafe;
  in
    if on_level context then
      if speaks context then
        (if is_some (as_arbitrary_structure_rule (Context.proof_of context) th) then
           warn_local_context {deleted = false, in_proofs = false} ("A " ^ arbitrary) pos
         else warn_local_context {deleted = false, in_proofs = true} "A concept_intro rule" pos;
         context)
      else level_registration th context
    else
      (case check_rule_in context th of
        Arbitrary_Structure_Rule rule =>
          on_theory_as arbitrary {deleted = false} pos
            (register_arbitrary_structure_rule "concept_intro" safety pos th rule) context
      | Table_Rule fact =>
          let
            val marks =
              {user = true, safety = safety, pos = pos, name = Concept_Package.name_hint th};
          in
            (case context of
              Context.Theory thy =>
                Context.Theory
                  (register_theory (rule_entries marks {rule = th, theorem = th}) thy)
            | Context.Proof ctxt =>
                let
                  val ctxt' =
                    ctxt |> take_table_out |> take_in th |-> (fn (products, (loops, stopped)) =>
                      (warn_loops ctxt NONE loops; warn_stopped ctxt stopped;
                       Taken_Out.map (fn ths => ths @ products)));
                in
                  Context.Proof
                    (fold (#2 oo add_contextual
                        (SOME (once (fn () =>
                          recorded_arbitrary_rules (Proof_Context.theory_of ctxt'))))
                        (SOME Given))
                      (own_entries ctxt' marks fact) ctxt')
                end)
          end)
  end;

(*The deletion, in the theory (on_theory); on a layer of a block it takes back what an
  introduction rule about an arbitrary structure or an entailment put there, by the sources kept
  beside the contextual part (level_deletion).  A proof, which keeps no sources, would need a set
  of deleted propositions that every lookup reads.  The rule is known by the proposition that th
  states, as the declaration of it is, by the user or by the package; th counts as declared
  where an entry of the theory has that rule among its sources.  Then the candidates leave the
  part of the theory (unregister_theory), and what the sources that stay put there is
  registered again, and so completed again as every registration is.  So an entry stays while
  something that stays puts it (the declaration of a rule, what an activation gave, the
  completion of an entry that stays), and it is then what those put, joined, except where the
  entry plan lists otherwise.  What th gave when it was taken apart stays (2.3 of the entry
  plan).  That registration speaks as every registration does: where the limit stops what a
  completion gives when it is taken apart, it says so at the deletion.  An introduction rule
  about an arbitrary structure leaves the table so too, and an entailment that the user
  registered leaves Concept_Package as well (unregister_and_complete)*)
fun delete_rule pos th context =
  if on_level context andalso not (speaks context) then level_deletion th context
  else
    on_theory {kind = "concept_intro", deleted = true} pos (fn thy =>
      let
        val prop = rule_prop th;
        val (in_table, thy') = unregister_and_complete prop thy;
      in thy' |> note_deletion "concept_intro" pos (prop, th) {found = in_table} end)
      context;

(*"add" and "del" as the attribute iff of HOL has them*)
val _ =
  setup_attribute \<^binding>\<open>concept_intro\<close>
    (fn pos =>
      Scan.lift
        (Args.del >> K (Thm.declaration_attribute (delete_rule pos)) ||
         Scan.option Args.add |-- Scan.optional (Args.bang >> K true) false >> (fn safe =>
           Thm.declaration_attribute (register_rule {safe = safe} pos))))
    "declaring an introduction rule, used to prove that a structure is a concept";

(*A rule of concept_extraction, no introduction rule about an arbitrary structure and no
  entailment, enters the store.  It gives the rule where that is a forward-use rule, whose first
  premise is a concept fact (28)*)
fun store_extraction th thy =
  let
    val rule = Conv.fconv_rule Drule.beta_eta_conversion th;
    val theory_name = Context.theory_long_name thy;
  in
    thy
    |> Extractions.map (fn (rules, declared) =>
      let val number = the_default 0 (Symtab.lookup declared theory_name) in
        (Item_Net.update
          {rule = Thm.trim_context rule,
           key = (length (Context.ancestors_of thy), (theory_name, number)),
           name = Concept_Package.name_hint th, deepens = Loop.can_deepen rule}
          rules,
         Symtab.update (theory_name, number + 1) declared)
      end)
    |> pair
        (if is_some (dest_fact thy (hd (Thm.prems_of rule)))
         then [Forward_Use_Rule (rule_prop th)] else [])
  end;

(*an extraction rule declared in the theory; where it is a forward-use rule it is recorded, and
  the entries of the theory that reach it are walked for it (complete_rule); an introduction rule
  about an arbitrary structure, or an entailment, is registered as concept_intro registers it.
  pos: where the attribute stands*)
fun extraction_in_theory pos th thy =
  let val ctxt = Proof_Context.init_global thy in
    (case as_arbitrary_structure_rule ctxt th of
      SOME arbitrary =>
        register_arbitrary_structure_rule "concept_extraction" Unsafe pos th arbitrary thy
    | NONE =>
        let
          val _ =
            (case extraction_verdict ctxt th of
              Accepted => ()
            | Refused msg => error msg
            | Not_Accepted {text, ...} =>
                (if Config.get ctxt extraction_strict then error else warning) text);
        in thy |> store_extraction th |-> fold complete_rule end)
  end;

(*the rules live in the theory (on_theory), as introduction rules about an arbitrary structure
  do; such a rule completes a layer of a block as concept_intro does (level_registration)*)
fun register_extraction pos th context =
  if on_level context andalso not (speaks context) then level_registration th context
  else
    on_theory {kind = "concept_extraction", deleted = false} pos (extraction_in_theory pos th)
      context;

(*The rules of the theory that state the proposition of th, whatever the names of its
  variables, leave it, as a rule leaves the simpset by "simp del": a merge with a theory that
  still has such a rule brings it back, and what the rule has stored stays (2.3 of the entry
  plan), also what completion made for a forward-use rule, which leaves the record too (32.8).
  So does such an introduction rule about an arbitrary structure or entailment, whichever
  attribute declared it, which the theory has recorded (31.6), as concept_intro del deletes it,
  also on a layer of a block (level_deletion); a rule of the table declared by concept_intro
  stays*)
fun delete_extraction pos th context =
  if on_level context andalso not (speaks context) then level_deletion th context
  else
    on_theory {kind = "concept_extraction", deleted = true} pos (fn thy =>
      let
        val prop = rule_prop th;
        val stated =
          Item_Net.content (extraction_rules thy)
          |> filter (fn {rule, ...} => canonical (Thm.prop_of rule) aconv prop);
        val (in_record, thy') =
          if is_some (declaration_of thy (rule_declaration_name (Arbitrary_Rule prop)))
          then unregister_and_complete prop thy
          else (false, thy);
      in
        thy'
        |> Extractions.map (apfst (fold Item_Net.remove stated))
        |> forget_forward_acting (Forward_Use_Rule prop)
        |> note_deletion "concept_extraction" pos (prop, th)
            {found = not (null stated) orelse in_record}
      end)
      context;

val _ =
  setup_attribute \<^binding>\<open>concept_extraction\<close>
    (fn pos =>
      Attrib.add_del
        (Thm.declaration_attribute (register_extraction pos))
        (Thm.declaration_attribute (delete_extraction pos)))
    "declaring a so-called extraction rule, used to extract concept facts from the applicable \
    \propositions";



(** the rules read off the definitions of predicates **)

(*A predicate is a constant other than the predicate of a concept, of a declared type
  T1 => ... => Tn => bool, with one definition, at that type.  Where a local theory target
  defines one, p, its definition is read: for each concept fact C x about a parameter x of p that
  stands there as a conjunct, also under quantifiers, the predicates in it unfolded and the
  conditions of instances taken, p ?x1 ... ?xn ==> C ?x is declared as an extraction rule.  The
  rules of the theory play no part in it*)

(*the head of a formula under its quantifiers*)
fun head_under (\<^Const_>\<open>Ex _ for A\<close>) = head_under (Term.strip_abs_body A)
  | head_under (\<^Const_>\<open>All _ for A\<close>) = head_under (Term.strip_abs_body A)
  | head_under t = Term.head_of t;

(*the definition of the predicate c: the name of its axiom and the head of its right side
  (head_under); none for another constant*)
fun predicate_definition thy c =
  (case Defs.specifications_of (Theory.defs_of thy) (Defs.Const, c) of
    [{def = SOME a, lhs, ...}] =>
      if body_type (Sign.the_const_type thy c) = HOLogic.boolT andalso Defs.plain_args lhs andalso
        is_none (Concept.concept_of_predicate thy c)
      then
        Name_Space.lookup (Theory.axiom_table thy) a
        |> Option.map (fn prop =>
          (a, head_under (Term.strip_abs_body (#2 (Logic.dest_equals prop)))))
      else NONE
  | _ => NONE);

(*whether a proposition with this head may state a concept fact, by the heads of the definitions
  alone: none under a bounded universal quantifier, whose definition has an implication, nor of
  what inductive defines*)
fun may_state thy (Const (c, _)) =
      member (op =) [\<^const_name>\<open>conj\<close>, \<^const_name>\<open>Ex\<close>, \<^const_name>\<open>All\<close>] c orelse
      is_some (Concept.concept_of_predicate thy c) orelse
      (case predicate_definition thy c of SOME (_, h) => may_state thy h | NONE => false)
  | may_state _ _ = true;

(*The definition of the predicate c as the rule c ?x1 ... ?xn ==> B, in beta-eta normal form; none
  for another constant, nor where the head of B tells that B states no concept fact (may_state).
  The theory has a definition without the sorts of its type variables: they come from the declared
  type of c.  The left side may have fewer arguments than that type*)
fun definition_rule thy c =
  (case predicate_definition thy c of
    NONE => NONE
  | SOME (a, h) =>
      if may_state thy h then
        let
          val T = Sign.the_const_type thy c;
          val cert = Thm.global_cterm_of thy;
          val axm = Thm.axiom thy a;
          val (head, args) = Drule.strip_comb (Thm.lhs_of axm);
          val def = Thm.instantiate (Thm.match (head, cert (Const (c, T)))) axm;
          val (xs, _) =
            Term.strip_abs_eta (length (binder_types T) - length args)
              (Thm.term_of (Thm.rhs_of def));
          fun apply_to (x, U) eq =
            Drule.fun_cong_rule eq (cert (Var ((x, Thm.maxidx_of def + 1), U)));
        in
          fold apply_to xs def
          |> Drule.arg_cong_rule \<^cterm>\<open>Trueprop\<close>
          |> Conv.fconv_rule Drule.beta_eta_conversion
          |> (fn eq => SOME (eq RS Drule.equal_elim_rule1))
        end
      else NONE);

(*for a theorem P ==> EX y. A y a variable y, which stands for the witness, and A y ==> A y*)
fun at_witness ctxt th =
  let
    val A = Thm.dest_arg (HOLogic.dest_judgment (Thm.cconcl_of th));
    val y = Thm.cterm_of ctxt (Free (hd (#1 (Term.strip_abs_eta 1 (Thm.term_of A)))));
    val A_y = Thm.rhs_of (Drule.beta_eta_conversion (Thm.apply A y));
  in (y, Thm.trivial (HOLogic.mk_judgment A_y)) end;

(*the rule (EX y. A y) ==> C from A y ==> C, y not in C*)
fun from_witness y th = Thm.forall_intr y th COMP_INCR Drule.rotate_prems 1 @{thm exE};

(*The concept facts C x about the variables x of the first premise A of a definition rule that
  the rule gives: each C and x, with the theorem A ==> C x, made where it is asked for.  A
  proposition is read on its text: of a concept fact about an instance, or about views of major
  parents of it, what the destruction lemmas of the instance say; a conjunction; what stands under
  a quantifier, at a variable of its own, none of the parameters; a predicate by its definition, so
  a bounded quantifier too.  One that has premises gives nothing, nor does any other; one met again
  is not read again.  It ends: definitions are acyclic, and an instance mentions older constants
  only*)
fun definition_facts thy rule =
  let
    val ctxt = Proof_Context.init_global thy;
    val params = Term.add_vars (Thm.prem_of rule 1) [];
    val rule_of = Symtab.apply_unsynchronized_cache (definition_rule thy);
    (*a destruction lemma with its variables above the parameters, which none of them is*)
    val above_params = Thm.incr_indexes (Thm.maxidx_of rule + 1);
    (*the rule of a step may be made for the theorem; no step renames the variables of the
      theorem, those of its types included, so a witness stays the same*)
    fun step_by rule_for th =
      once (fn () => let val th1 = th () in elim_first ctxt (rule_for th1) th1 end);
    val step = step_by o K;
    val step_below = step_by (Concept_Package.concept_below ctxt o Thm.trivial o Thm.cconcl_of);
    fun by_rules rules (P, th) =
      rules |> map_filter (fn r => destructed thy P r |> Option.map (rpair (step r th)));
    (*the body of a quantifier at a fixed variable, which no parameter is*)
    fun body A = HOLogic.mk_Trueprop (#2 (Term.strip_abs_eta 1 A));
    fun read (P, th) (met, facts) =
      if Termset.member met P then (met, facts)
      else
        let
          val met' = Termset.insert P met;
          fun read_all parts = fold read parts (met', facts);
        in
          (case dest_fact thy P of
            SOME (C, _, x as Var v) =>
              (met', if member (op =) params v then ((C, x), th) :: facts else facts)
          | SOME (_, _, t) =>
              let val u = Concept_Type.below_major_views thy t in
                (concept_prop thy u, step_below th)
                |> by_rules (map above_params (instance_destructions thy u)) |> read_all
              end
          | NONE =>
              (case P of
                \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>conj for A B\<close>\<close>\<close> =>
                  read_all
                    [(HOLogic.mk_Trueprop A, step @{thm conjunct1} th),
                     (HOLogic.mk_Trueprop B, step @{thm conjunct2} th)]
              | \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>All _ for A\<close>\<close>\<close> =>
                  read_all [(body A, step @{thm spec} th)]
              | \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>Ex _ for A\<close>\<close>\<close> =>
                  let
                    val witness = once (fn () => at_witness ctxt (th ()));
                    fun close th' =
                      step_by (fn _ => from_witness (#1 (witness ())) (th' ())) th;
                    val (met'', found) = read (body A, #2 o witness) (met', []);
                  in (met'', map (apsnd close) found @ facts) end
              | \<^Const_>\<open>Trueprop for B\<close> =>
                  (case Term.head_of B of
                    Const (c, _) => read_all (by_rules (the_list (rule_of c)) (P, th))
                  | _ => (met', facts))
              | _ => (met', facts)))
        end;
  in read (Thm.concl_of rule, K rule) (Termset.empty, []) |> #2 |> rev end;

(*The rules of the predicate c, in the store without the check of a declaration, since their shape
  is that of an extraction rule; none of a fact that another one gives (given_by_another), for the
  search reads the entailments of the definitions itself.  The definition is read only where a
  parameter of c has a concept type, for a rule is about such a one*)
fun declare_definition_rules c thy =
  if not (exists (concept_typed thy) (binder_types (Sign.the_const_type thy c))) then thy
  else
    (case definition_rule thy c of
      NONE => thy
    | SOME rule =>
        let val facts = definition_facts thy rule in
          facts
          |> filter_out (given_by_another thy (map #1 facts) o #1)
          |> map (fn (_, th) => Drule.zero_var_indexes (th ()))
          |> (fn rules => fold (#2 oo store_extraction) rules thy)
        end);

val _ =
  Theory.setup (Generic_Target.add_foundation_interpretation (fn (_, (c, _)) =>
    Context.mapping (declare_definition_rules (dest_Const_name c)) I));



(** facts handed over: extract_concepts, and the facts that a context indexes **)

(*whether assumption destruction may take something from a proposition, read without
  inference: it may say yes in vain, never no where there is work.  It reads the conclusion as
  the traversal does: through the conjunctions and universal quantifications that open_fact
  opens, a concept fact, or a proposition that an extraction rule takes.  Where the conclusion
  of that rule has a variable at its head, as in the rules that open an implication or a
  bounded quantification, what the rule takes out is read in turn, to a depth*)
fun has_work thy prop =
  let
    val rules = extraction_rules thy;
    fun has_activation A =
      (case Term.head_of A of
        Const (name, _) => has_activation_rules thy name
      | _ => false);
    (*the conclusion below the parameters and premises, the parameters as free variables*)
    fun hhf_concl t =
      Term.subst_bounds (rev (map Free (Logic.strip_params t)), Logic.strip_assums_concl t);
    (*what a rule takes out of P, with whether the head of its conclusion is a variable*)
    fun taken_out P ({rule, ...}: extraction) =
      let
        val (prem, rest) =
          Logic.dest_implies
            (Logic.incr_indexes ([], Term.maxidx_of_term P + 1) (Thm.prop_of rule));
      in
        (case (hhf_concl rest, try (Pattern.match thy (prem, P)) (Vartab.empty, Vartab.empty)) of
          (concl as \<^Const_>\<open>Trueprop for B\<close>, SOME env) =>
            SOME (is_Var (Term.head_of B), Envir.beta_norm (Envir.subst_term env concl))
        | _ => NONE)
      end;
    fun part depth \<^Const_>\<open>conj for A B\<close> = part depth A orelse part depth B
      | part depth \<^Const_>\<open>All T for P\<close> = part depth (Term.betapply (P, Free ("x", T)))
      | part depth A =
          let val P = HOLogic.mk_Trueprop (Envir.beta_eta_contract A) in
            is_some (dest_fact thy P) orelse has_activation A orelse
            Item_Net.retrieve_matching rules P |> exists (fn rule =>
              (case taken_out P rule of
                NONE => false
              | SOME (true, \<^Const_>\<open>Trueprop for B\<close>) => depth = 0 orelse part (depth - 1) B
              | SOME _ => true))
          end;
  in
    (case hhf_concl (Envir.beta_eta_contract prop) of
      \<^Const_>\<open>Trueprop for A\<close> => part 10 A
    | _ => false)
  end;

(*each theorem on its own; one that assumption destruction cannot take is passed over, so
  that no error of it reaches the proof of the user*)
fun take_facts ths ctxt =
  fold_map (fn th => fn ctxt' =>
      (case Exn.result (take_in th) ctxt' of
        Exn.Res result => result
      | Exn.Exn exn =>
          (trace_not_taken_apart ctxt' (Thm.string_of_thm ctxt' th) exn;
           (([], ([], false)), ctxt'))))
    ths ctxt
  |> (fn (results, ctxt') =>
      (warn_loops ctxt NONE (maps (#1 o #2) results);
       warn_stopped ctxt (exists (#2 o #2) results);
       (maps #1 results, ctxt')));

(*the facts that are not marked as handled and have work*)
fun with_work thy = filter (fn th => not (is_handled th) andalso has_work thy (Thm.prop_of th));

(*assumption destruction on those of the facts that have work; what was taken before is not
  taken again*)
fun take_apart ths ctxt = take_facts (with_work (Proof_Context.theory_of ctxt) ths) ctxt;

(*What is done with facts of a context that are handed over: they are taken apart; then what
  that has given, with what the attributes took out before, and all the facts enter the lookup
  table: the selector Simpset rewrites them with the concept facts among them known*)
fun extract_concepts ths ctxt =
  let
    val (products, ctxt') = take_apart ths ctxt;
    val waiting = Taken_Out.get ctxt';
  in
    ctxt'
    |> not (null waiting) ? Taken_Out.put []
    |> fold enter_lookup (waiting @ products @ ths)
  end;

val auto_extraction = Concept_Package.auto_extraction;

(*The template rules package hands over each fact that a context indexes by its proposition
  (its function on Proof_Context.Indexed_Facts calls this one first, as the field indexed_facts
  of Concept.template_rules): the facts of a proof, the assumptions and notes of a statement or
  of an unnamed context, and what a block exports.  Where auto_concept_extraction is on, each is
  taken as it comes; where it is off, none is taken here, and each that has work is registered
  for the runs of simp that assume it.  What the attributes concept_intro and extract_concepts
  have left in Taken_Out enters the lookup table either way*)
fun take_indexed ths ctxt =
  if Config.get ctxt auto_extraction then extract_concepts ths ctxt
  else
    let val ctxt' = extract_concepts [] ctxt
    in register_premises (with_work (Proof_Context.theory_of ctxt') ths) ctxt' end;

(*The warning where an extract_concepts that the user wrote does nothing (3.5): th, normal as
  assumption destruction reads it, has a premise falling out of HOL, or the form of its
  conclusion is a concept fact about an arbitrary structure (schematic_head, as check_rule reads
  it).  th is read before it is fixed: in a theory the conclusion is passed over only where its
  entry is put.  A form that cannot be made says nothing, as take_facts passes it over.  In a
  theory the line goes on to the attribute that rule_attribute names, if any*)
fun warn_nothing_extracted context th0 =
  let
    val ctxt = Context.proof_of context;
    val th = normal ctxt th0;
    val print = quote o Syntax.string_of_term ctxt;
    fun nothing text = warning ("extract_concepts does nothing with a theorem " ^ text);
    fun instead () =
      (case context of
        Context.Theory _ =>
          (case rule_attribute ctxt th of
            SOME Concept_Intro => ". " ^ declare_instead "concept_intro"
          | SOME Concept_Extraction => ". " ^ declare_instead "concept_extraction"
          | NONE => "")
      | Context.Proof _ => "");
    val concl = Thm.concl_of th;
  in
    (case meta_premise ctxt th of
      SOME prem => nothing ("that has a meta premise falling out of HOL: " ^ print prem)
    | NONE =>
        (*without a schematic variable no form has one at its head*)
        if not (Term.exists_subterm is_Var concl) then ()
        else
          (case try (Form.of_thm ctxt) th of
            SOME (SOME fact) =>
              let val form = Form.conclusion fact in
                if is_some (schematic_head form) then
                  nothing ("whose conclusion is about " ^
                    arbitrary_structure ctxt (Form.concept form) ^ ": " ^
                    print (HOLogic.dest_Trueprop concl) ^ instead ())
                else ()
              end
          | _ => ()))
  end;

(*Whether an application of extract_concepts says where it is written what it does: on a
  visible theory; on a level where speaks holds; elsewhere in a proof as a visible command, but
  not while an assumption of a declaration is read (as on_theory_as), and at an inclusion, not
  at an activation or an evaluation*)
fun said_here (Context.Theory thy) = Context_Position.is_visible_global thy
  | said_here (context as Context.Proof ctxt) =
      if on_level context then speaks context
      else
        (case Context_Position.application_of ctxt of
          Context_Position.Command =>
            Context_Position.is_visible ctxt andalso
              (Variable.is_body ctxt orelse Local_Theory.level ctxt > 0)
        | Context_Position.Inclusion => true
        | Context_Position.Activation => false
        | Context_Position.Evaluation => false);

(*The attribute extract_concepts.  On a fact of a proof, and on an assumption of a statement,
  the table of the concept cache is taken out (take_table_out), the theorem is taken apart as
  extract_concepts takes it, and it waits in Taken_Out with what it has given.  On a theorem of
  a theory, what the theorem puts when it is taken apart there goes into the table of the
  theory; its parts that are no concept facts are not recorded, for a theory has no lookup
  table.  The application to a level of a local theory does nothing.  Where the user wrote the
  attribute and said_here holds, it warns that it takes no effect there, on a level, and that
  it does nothing with th, where it does nothing; pos: where it stands*)
fun extract_declaration {user} pos th context =
  let
    val said = user andalso said_here context;
    val _ =
      if said andalso on_level context then
        warn_local_context {deleted = false, in_proofs = true} "An extract_concepts fact" pos
      else ();
    val _ = if said then warn_nothing_extracted context th else ();
  in
    (case context of
      Context.Theory thy =>
        Context.Theory
          (register_theory
            (fn thy' =>
              destruction_entries NONE NONE pos (Proof_Context.init_global thy') th
              |> (fn {given, delta, ...} =>
                  (rows_of own_note (map (fn (s, r, _) => (s, r)) given), [delta]))) thy)
    | Context.Proof ctxt =>
        if on_level context then context
        else
          Context.Proof
            (ctxt |> take_table_out |> take_apart [th] |-> (fn products =>
              Taken_Out.map (fn ths => ths @ products @ [th]))))
  end;

val _ =
  setup_attribute \<^binding>\<open>extract_concepts\<close>
    (fn pos => Scan.succeed (Thm.declaration_attribute (extract_declaration {user = true} pos)))
    "extracting the concept facts that follow from a theorem or lemma";

(*the attribute extract_concepts that Minilang's notes apply (INDEX 5.5), not written by the user;
  none where auto_concept_extraction hands the facts over*)
fun extract_concepts_for_minilang ctxt =
  if Config.get ctxt auto_extraction then NONE
  else SOME (Thm.declaration_attribute (extract_declaration {user = false} Position.none));



(** the rules by which a concept fact fits the trigger premises of template rules **)

(*The rules of the field fitting of Concept.template_rules at a concept fact C t, for the key
  (C, A, B), A and B the concepts owning the types of t and of b, b being t below the views of
  major parents at its head; the levels are b and the terms above it on the major chain.  First,
  from the bottom up, those to the predicate concept at the levels below t, or at every level but
  t where C is the base; then, in the walk's order, one to each concept fact on the levels that
  along_parent_edges_in_search reaches, but C t itself.  No two have one conclusion*)
fun make_fitting_rules ctxt (C, A, B) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val base = Concept_Type.base_name thy;
    val ((x, t, fact), close) = assume_concept_fact ctxt (C, A, B);
    val levels = x :: Concept_Type.up_major_chain thy x;
    val to_base =
      if C = base then remove (op aconv) t levels
      else take_prefix (fn v => not (v aconv t)) levels;
    val reached =
      Concept_Package.along_parent_edges_in_search (member (op aconv) levels) thy (C, t)
      |> map_filter (fn (_, _, []) => NONE
          | (_, _, steps) => SOME (Concept_Package.by_steps thy steps fact));
  in map close (map (fn v => base_from ctxt v fact) to_base @ reached) end;

(*The rules of make_fitting_rules by their key, while the closure of the registered entailments
  is the same object and the asking theory contains the one that kept them: the rules read only
  what the declarations of concepts write and that closure, and a rule is transferred only to a
  theory that contains its own*)
structure Fitting_Rules = Generation_Cache
(
  structure Key =
  struct
    type key = string * string * string;
    fun ord ((C, A, B), (C', A', B')) =
      prod_ord fast_string_ord (prod_ord fast_string_ord fast_string_ord)
        ((C, (A, B)), (C', (A', B')));
  end;
  type dep =
   {closure: {distance: int, path: term list} Symtab.table Symtab.table,
    theory: Context.theory_id};
  (*asked, kept*)
  fun eq_dep ({closure, theory}: dep, {closure = closure', theory = theory'}: dep) =
    pointer_eq (closure, closure') andalso Context.subthy_id (theory', theory);
);

val fitting_rules: Concept_Type.stored list Fitting_Rules.T = Fitting_Rules.make 256;

(*The field fitting: for a part whose conclusion is a concept fact, its premises and schematic
  variables included, the rules whose first premise it fits, those of make_fitting_rules; none
  for a part that is no concept fact or whose structure has no concept type*)
fun fitting ctxt =
  let
    val thy = Proof_Context.theory_of ctxt;
    val dep = {closure = Concept_Package.registered_closure thy, theory = Context.theory_id thy};
    fun owner u = Option.map #1 (Concept_Type.owner_of_type thy (fastype_of u));
    fun rules key =
      (case Fitting_Rules.lookup fitting_rules (key, dep) of
        SOME stored => map (Concept_Type.stored_in thy) stored
      | NONE =>
          let val made = make_fitting_rules ctxt key in
            Fitting_Rules.insert fitting_rules [((key, dep), map Concept_Type.store made)];
            made
          end);
  in
    fn part =>
      (case dest_fact thy (Thm.concl_of part) of
        NONE => []
      | SOME (C, _, t) =>
          (case (owner t, owner (Concept_Type.below_major_views thy t)) of
            (SOME A, SOME B) => rules (C, A, B)
          | _ => []))
  end;



(** the premises that the simplifier assumes **)

val simp_handler_name = "concept";

(*The handler of simp.  It gets a theorem with hypotheses: a part of a premise that the
  simplifier assumes, as the handlers of HOL have split it, or a rule that the user gives in a
  proof and that depends on an assumption.  It is taken apart with the mask of its hypotheses
  (where the package makes a form it is only put: Concept_Type.making_form), and the rules the
  handlers after it give are kept; for a rule of the user the simplifier drops what the handler
  did to the context, and the fact is mostly known already.  Where the premise is registered,
  the work done on it once is merged instead.
  A theorem without hypotheses, and one without work, is passed over: the simplifier goes on as
  without the handler*)
fun simp_handler ctxt th =
  if null (Thm.hyps_of th) orelse not (has_work (Proof_Context.theory_of ctxt) (Thm.prop_of th))
  then NONE
  else
    let
      val ctxt' =
        if Concept_Type.making_form ctxt then put_premise th ctxt
        else
          (case registered_work ctxt th of
            SOME work => deal_with Merged th (merge_work work) ctxt
          | NONE =>
              deal_with Taken_Apart th
                (destruct_assms {safe_intro = false, notation = false, masked_entries = true}
                  Internal_Call [th])
                ctxt);
      val without_handler = Simplifier.del_mksimps_handler simp_handler_name ctxt';
    in SOME (#1 (Simplifier.mksimps_context th without_handler), ctxt') end;

(*It must come before concept_normalize of the type layer, whose priority is lower: it keeps
  what it did to the context only by giving the rules, so it gives those of the handlers after
  it, concept_normalize among them*)
val _ =
  Theory.setup (fn thy =>
    let
      val handler =
        (simp_handler_name,
          Simplifier.make_mksimps_handler
           {patterns = [HOLogic.mk_Trueprop (Free ("P", HOLogic.boolT))], priority = ~1,
            kept_by_clear_simpset = true, handler = simp_handler});
    in
      thy
      |> Context.theory_map
        (Simplifier.map_simpset (Simplifier.add_mksimps_handler handler) #>
          Concept_Type.map_selector_simpset (Simplifier.add_mksimps_handler handler))
    end);



(** for the rules that cover a lemma (Concept_Fact.covering) **)

(*The premises of a lemma, each assumed as it stands (A |- A), taken apart as a condition of a
  host is (Concept_Fact.host_premise).  Beside the context, for an entry that this has put, or
  that is the simplified shape of one (add_contextual), the rules on the way to it (node), the
  latest first; none for another entry, as one of the theory or one that the context had before*)
fun take_premises_apart prems ctxt =
  let
    val (put, ctxt') = destruct_silently plain Host_Premise prems ctxt;
    fun put_by (_, {fact, ...}: registration, way) =
      let
        val prop = entry_prop fact;
        val shape =
          the_list (simplified_shape ctxt' prop)
          |> filter_out (fn p => in_table ctxt NONE (name_key p, p));
      in fold (fn p => Termtab.default (p, way)) (prop :: shape) end;
    val ways = fold put_by put Termtab.empty;
    fun way_to ({rule, ...}: entry) = Termtab.lookup_list ways (canonical (Thm.prop_of rule));
  in (way_to, ctxt') end;

(*The premises of a lemma, each assumed as it stands (A |- A), as they are only given to a
  search and to the simplifier that closes its conditions: they are held (hold_premises), so
  nothing is taken apart and no rule acts on them forwards.  A closing assumes them again, as
  hypotheses of its subgoal, and makes its rewrite rules of them.  Its simpset is the
  contextual simpset of this context (Concept_Search.call_simpset), kept after the handler of
  simp, which would take them apart, is deleted and before they are held, so without either;
  were they premises of that simpset, HOL's arithmetic would prove an equation among them True
  from its copy there, and it would make no rule.  It is then without the handler for the
  hypotheses of the conditions of rules too; so where there are no premises the context stays
  as it is*)
fun give_premises [] = I
  | give_premises prems =
      Simplifier.del_mksimps_handler simp_handler_name
      #> Concept_Type.keep_contextual_simpset
      #> hold_premises prems;

(*Whether a step that applies the entry applies a rule: one that a user registered, or one of the
  table of the theory.  A fact of a context, or what was taken out of one, is at hand; and the
  definitions give what the entry concludes where it has no premise and the hidden field of its
  structure is literally True, or where its only premise gives its conclusion along parent
  edges, as that of a view does*)
fun is_rule ctxt ({rule, user, ...}: entry) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val by_definition =
      (case (Thm.prems_of rule, dest_fact thy (Thm.concl_of rule)) of
        ([], SOME (D, _, t)) =>
          D = Concept_Type.base_name thy andalso is_some (Concept_Type.concept_holds ctxt t)
      | ([prem], SOME (D, _, t)) =>
          (case dest_fact thy prem of
            SOME (C, _, s) => gives_along_parent_edges thy (C, s) (D, t)
          | NONE => false)
      | _ => false);
  in
    (user orelse known_in thy Termtab.empty (canonical (Thm.prop_of rule))) andalso
    not by_definition
  end;



(** the rules that act on a fact (Concept_Search.forward_rules) **)

(*The items of the list of C, each with its name (declared_name), which the entry of an item rule
  itself records too: that of the fact of the declaration of C that states it, of a parent, a
  field, an assumption or C.item_rules; none where no fact of C does, as where the rule of
  another concept gives the item (12.1 of CONCEPT_DESIGN_B_REASONING.md)*)
fun named_items thy C =
  let val name_of = declared_name thy C in
    activation_items thy C |> map (fn {rule, ...} =>
      let val th = Thm.transfer thy rule in {thm = th, name = name_of th} end)
  end;

(*The rules of the theory that a traversal would use on an instance of the pattern as a fact
  (instance_meeting), each with its name.  First the extraction rules whose first premise it
  fits, for a concept fact C t the forward-use rules under C and its ancestors (28), in the order
  of their keys.  Then, for C t, the items of the list of C.  Then the introduction rules about
  an arbitrary structure and the entailments whose rows it fetches (31.4), each once: for C t
  under C and its ancestors, for a relation under its predicate.  A concept fact is read in its
  form, as a traversal has it, the variables of the pattern fixed.  The rules are those of the
  fact alone, not of what they make of it; one that the loop detection, the limit or an earlier
  fact can keep from being used is among them*)
fun rules_on_fact ctxt pattern =
  let
    val thy = Proof_Context.theory_of ctxt;
    val prop =
      (case Form.of_goal ctxt pattern of
        SOME form => Form.prop form
      | NONE => Envir.beta_eta_contract pattern);
    fun extracting used props =
      maps (extractions_meeting ctxt) props |> filter (used o #rule) |> sort extraction_ord
      |> map (fn {rule, name, ...} => {thm = rule, name = name});
    (*two rules with one form have one entry*)
    fun fetched used names =
      names |> maps (fn A => filter (used A o #rule) (activation_rules ctxt A))
      |> map (rule_of_row ctxt) |> distinct (Thm.eq_thm_prop o apply2 #thm);
  in
    (case dest_fact thy prop of
      SOME (C, _, t) =>
        let
          val names = fetch_names thy C;
          val instance = instance_meeting ctxt;
          (*Whether the rule is used on an instance of the fact: the term of the rule that select
            gives meets u, the term of the fact, and the path of the fact has not what the rule
            concludes there, as it has all that the definitions give of the fact (fetch_at).  It
            is asked at the most general instance: what the path has there it has at every one*)
          fun used (select, u) rule =
            (case
              instance (select (Thm.prop_of rule), u) u
              |> Option.mapPartial (fn u' =>
                read_row thy select u' rule |> Option.map (pair u'))
             of
              SOME (u', row) =>
                (case dest_fact thy (Logic.strip_imp_concl row) of
                  SOME (D, _, s) =>
                    not (path_has thy (path_add thy true (C, u') Termtab.empty) (D, s))
                | NONE => true)
            | NONE => false);
          (*a structure whose type is open, as only the predicate concept can have one, takes the
            type that the row asks*)
          fun terms A rule =
            if is_TVar (fastype_of t)
            then SOME (Concept_Type.below_major_views thy o facing_term thy, t)
            else
              fetched_at thy (C, t) A
              |> Option.mapPartial (fn u => facing_terms thy A u rule);
        in
          extracting (used (facing_term thy, t))
            (map (fn A => HOLogic.mk_Trueprop (Concept_Package.holds A t)) names) @
          named_items thy C @
          fetched
            (fn A => fn rule => (case terms A rule of SOME tu => used tu rule | NONE => false))
            names
        end
    | NONE =>
        extracting (K true) [prop] @
        (case relation_predicate prop of
          SOME R =>
            fetched
              (fn _ => fn rule => meets ctxt (Logic.nth_prem (1, Thm.prop_of rule), prop)) [R]
        | NONE => []))
  end;

end;
