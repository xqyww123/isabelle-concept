(*  Title:      concept_type.ML

The concept types.  A value of a concept type holds all parameters of a concept.  Every concept but
a refinement owns a type: a typedef over a balanced tuple whose first component is the value of the
major parent, or the hidden field for a concept without one, followed by its fields; with a
constructor and an accessor constant of each component.  The accessor of the first component is the
view of the major parent.  Each such type is an instance of the class concept, whose predicate reads
the hidden field; a view of a major parent keeps it.  A refinement has a major parent and no fields
of its own, and is declared without the option no_type_reuse: its name abbreviates the type of its
major parent.  The constructors, the accessors of anonymous fields and the names that expose the
representation (Abs, Rep, the definitions) cannot be reached by any input.  Only the declaration of
a type uses the representation: it derives what the accessors read of the constructor, and, from the
constructor on what they read of a value being that value, that two values with the same components
are equal; every later proof rests on these theorems.
*)

signature CONCEPT_TYPE =
sig
  type parent = typ list * string
  type stored
  val store: thm -> stored
  val stored_in: theory -> stored -> thm
  type view = {name: string, qualifier: string option, parent: parent, concept_eq: thm}
  type info =
   {name: string, args: (string * sort) list, parent: parent option, owner: string,
    scheme: typ, views: view list}
  datatype source_origin =
    From_Clause of Position.T | From_Major_Clause of Position.T | From_Member | Made of string
  type source =
    {path: string list, term: term, fields: thm, equation: thm, forward: thm option,
     origin: source_origin, in_simp: bool}
  type instance =
   {name: string, const: term, concept: parent, params: term list, premises: term list,
    constraint: term, concept_eq: thm, family: string option, sources: source list,
    unfolds: bool list}
  val base_name: theory -> string
  val get_info: theory -> string -> info option
  val the_info: theory -> string -> info
  val parameters_at: theory -> string -> typ -> (typ * typ) list
  val parent_at: theory -> string -> term -> parent
  val has_dummy: typ -> bool
  val get_instance: theory -> string -> instance option
  val instances: theory -> instance list
  val owner_of_type: theory -> typ -> (string * typ list) option
  val type_constructor: theory -> string -> string
  val major_view: theory -> string -> string option
  val view_concept: theory -> string -> string option
  val is_field: theory -> string -> bool
  val apply_views: theory -> string list -> term -> term
  val has_projection_equation: theory -> string -> bool
  val provided_views: theory -> string -> {views: string list, concept: string} list
  val concept_equations: theory -> string -> thm list
  val instance_equations: theory -> string -> thm list
  val instance_field_equations: theory -> string -> thm list
  val rewritten_by_simp: theory -> string -> bool
  type named_field = {field: int, path: string list, read: term, unfolds: bool, pos: Position.T}
  val named_fields: theory -> string -> named_field list
  val field_equation: theory -> string -> int -> thm
  val under_views_to: theory -> string -> term -> term option
  val up_major_chain: theory -> term -> term list
  val views_to: theory -> typ -> string -> term list option
  val reserved_view_names: theory -> string -> string list
  val is_composite_name: theory -> string -> bool
  val strip_major_views: theory -> term -> term list * term
  val below_major_views: theory -> term -> term
  val concept_below_views_conv: Proof.context -> conv
  val concept_below_views: Proof.context -> term -> thm
  val concept_at: Proof.context -> term -> thm -> thm
  val dest_view: theory -> term -> term option
  val instantiation: Type.tyenv * Envir.tenv -> typ TVars.table * term Vars.table
  val certify: Proof.context -> typ TVars.table * term Vars.table ->
    ctyp TVars.table * cterm Vars.table
  val match_at: theory -> (term -> term) -> term -> thm ->
    ((Type.tyenv * Envir.tenv) * thm) option
  val match_at_cterm: (cterm -> cterm) -> cterm -> thm ->
    ((ctyp TVars.table * cterm Vars.table) * thm) option
  val stating: cterm -> thm -> thm
  type fixing =
   {context: Proof.context, fix: term -> term, freeze: thm -> thm, thaw: term -> term,
    thaw_thm: thm -> thm, thaw_above: int -> (term -> term) * (thm -> thm)}
  val fix_schematics_except: (indexname * sort) list * (indexname * typ) list ->
    Proof.context -> term list -> fixing
  val fix_schematics: Proof.context -> term list -> fixing
  val fixed_types_as: Proof.context -> Proof.context -> Proof.context
  val fixing: Proof.context -> term list ->
    (Proof.context -> (thm -> thm) -> (term -> term) -> thm) -> thm
  val FOCUS_PREMS: (Subgoal.focus -> tactic) -> Proof.context -> int -> tactic
  val concept_holds: Proof.context -> term -> thm option
  val selector_equation: Proof.context -> term -> thm option
  val source_equation: Proof.context -> term -> thm option
  val whole_equation: Proof.context -> term -> thm option
  val assume_implications: term list -> Proof.context -> Proof.context
  val add_implication: string -> thm -> theory -> theory
  val holds: string -> term -> term
  val dest_fact: theory -> term -> (string * string * term) option
  val app: theory -> term -> term -> term
  val making_form: Proof.context -> bool
  val call_simpset: Proof.context -> simpset option
  val note_call_simpset: simpset -> Proof.context -> Proof.context
  val replaced_simpset: Proof.context -> simpset option
  val contextual_simpset: Proof.context -> simpset
  val keep_contextual_simpset: Proof.context -> Proof.context
  datatype value_request = All_Instances | Instances of string list
  val request_values: value_request -> Proof.context -> Proof.context
  val request_all_concept_facts: Proof.context -> Proof.context
  val trace: bool Config.T
  val selector_rewrite: Proof.context -> cterm -> thm option
  val selector_conv: Proof.context -> conv
  val has_concept_equation_redex: theory -> term -> bool
  val concept_equation_conv: Proof.context -> conv
  val has_normalize_redex: theory -> term -> bool
  val has_conditional_view: theory -> term -> bool
  val normalize_handler: (cterm list -> Proof.context -> thm list * Proof.context) ->
    string * Simplifier.mksimps_handler
  val selector_full_conv: Proof.context -> conv
  val selector_simp_tac: Proof.context -> thm list -> int -> tactic
  val meta_true_conv: Proof.context -> conv
  val has_meta_true_redex: term -> bool
  val meta_true_term: theory -> term -> term
  val selector_simplify: Proof.context -> thm -> thm option
  val selector_simplify_fixed: Proof.context -> thm -> thm
  val prune_true_premises: Proof.context -> thm -> thm * int list
  val selector_simplify_terms: Proof.context -> cterm list -> term list -> term list
  val selector_rewrite_rules: Proof.context -> thm -> (term * thm) list
  val is_concept_condition: Proof.context -> term -> bool
  val simp_solvers_tac: Proof.context -> int -> tactic
  val selector_simpset_of: Proof.context -> simpset
  val map_selector_simpset: (Proof.context -> Proof.context) -> Context.generic -> Context.generic
  val rewrite_by_rule: Proof.context -> term -> term option
  val is_UNIV: term -> bool
  val read_values: Proof.context -> term -> term
  type value_read =
   {value: term, bound: term list, const: term, part: term, declared: string,
    from_instance: bool, conditions: bool, unfolds: bool, equations: string list}
  val values_headed_by: theory -> string -> value_read list
  val equal_parts: theory -> string -> (term * term) list
  val value_by_rewrites: Proof.context -> term -> term option
  datatype rewrite_origin =
    Comes_From_Clause of string * Position.T | Comes_From_Instance of string |
    Comes_From_Concept of string
  val rewrite_at_head: Proof.context -> term -> (thm * rewrite_origin) option
  val may_rewrite: Proof.context -> term -> bool
  val selector_form: Proof.context -> term -> term
  val skeleton: theory -> term -> int -> term * int
  val fold_constant_heads: (term -> 'a -> 'a) -> term -> 'a -> 'a
  val may_rewrite_at_head: Proof.context -> term -> bool
  val may_depend_on_context: Proof.context -> term -> bool
  val other_rule_within: Proof.context -> (string * typ) list -> bool
  val skeleton_is_variable: theory -> term -> bool
  val schematic_params: Proof.context -> int -> term -> term
  val fold_goal_subterms: Proof.context -> (term -> bool) -> (term -> 'a -> 'a) ->
    term list -> 'a -> 'a
  type closing_simpset
  val closing_simpset: Proof.context -> simpset -> closing_simpset
  val selector_simp_step_limit: int Config.T
  exception STOP
  structure Goal_Count: BOUNDED_COUNT
  val outside_work: Proof.context -> bool
  exception Search_Needed
  structure Search_Counter: PROOF_DATA where type T = int Unsynchronized.ref option
  val with_search_counter: int Unsynchronized.ref -> Proof.context -> Proof.context
  val note_search: Proof.context -> unit
  val searches_started: (Proof.context -> 'a) -> Proof.context -> 'a * bool
  val noting_searches: (Proof.context -> Proof.context) -> Proof.context ->
    Proof.context * bool
  val outside_searches: Proof.context -> Proof.context
  val searches_noted_as: Proof.context -> Proof.context -> Proof.context
  val unless_prover_called: (Proof.context -> 'a) -> Proof.context -> 'a Exn.result option
  val selector_has_procedure: Proof.context -> bool
  val selector_has_extended_rule: Proof.context -> bool
  val held_if_needed: (bool -> Proof.context -> 'a) -> Proof.context -> 'a
  val premises_in_turn:
    {hold: cterm -> Proof.context -> thm list * Proof.context,
     ready: thm list -> Proof.context -> Proof.context,
     premise: Proof.context -> conv, conclusion: Proof.context -> conv} ->
    (unit -> Proof.context) -> Proof.context -> thm -> thm
  val condition_solver_step_limit: int Config.T
  val put_closing_simpset: closing_simpset -> Proof.context -> Proof.context
  val closing_rewrite: Proof.context -> closing_simpset -> cterm -> thm option
  (*l: t == w and r: u == w joined to t == u, none where the two right sides differ*)
  val join_converted: thm * thm -> thm option
  val equality: theory -> string -> thm option
  val plural: 'a list -> string -> string
  val commas_and: string list -> string
  val text_of: (Proof.context -> term -> (Roundtrip_Syntax.level * string) option) ->
    Proof.context -> term -> string option
  val read_text: (Proof.context -> string -> term option) ->
    (Proof.context -> string -> term) -> Proof.context -> string -> term
  datatype item =
    Field of binding * typ
  | View of
     {qualifier: binding, parent: parent, where_: ((string * Position.T) list * string) list}
  val item_types: item -> typ list
  val extra_type_variables_message: string -> (string * sort) list -> string
  val extra_type_variables: string -> (string * sort) list -> 'a
  val header_context: theory -> string ->
    {context: Proof.context, S: term, substitution: (string * term) list}
  val substitute: (string * term) list -> term -> term
  val major_view_coercions: bool Config.T
  structure Where_Reading: HOOKS
    where type arg =
      {concept: string, assumptions: term list list, views: (string * string) list}
    and type state = Proof.context
  val declare_with_assumptions: (Proof.context -> term list list) ->
    {name: binding, args: (string * sort) list, parent: parent option,
      items: item list, no_type_reuse: bool} -> theory -> info * theory
  val declare: {name: binding, args: (string * sort) list, parent: parent option,
    items: item list, no_type_reuse: bool} -> theory -> info * theory
  (*per view with a qualifier, in header order: its qualifier, its where clauses as stored*)
  val where_clauses: theory -> string -> (string * (string list * term) list) list
  (*the qualifiers, in header order, of the views with a qualifier that hold an anonymous field
    first*)
  val views_with_anonymous_fields: theory -> string -> string list
  type component =
   {name: string, const: string, concept: string, term: term, parent: parent option,
    where_: (string list * term) list}
  val components: theory -> string -> component list
  val no_type_reuse: theory -> string -> bool
  datatype instance_where =
    Where_Whole of term
  | Where_Clauses of (string list * term) list
  val instance_where_clauses: theory -> string -> instance_where
  type wheres = (bool * ((string * Position.T) list * string)) list
  val value_type: theory -> parent -> typ
  val part_type: theory -> string -> parent -> typ option
  val clause_type: theory -> parent -> (string * Position.T) list -> typ
  val walk_path: theory -> parent -> string list ->
    {view: parent option, major: bool list, steps: int} option
  val others_types: theory -> parent -> typ -> (typ * typ) list
  type covering = {layer: string, member: string, exact: bool}
  val layers_of: theory -> parent -> string list
  val own_layer: theory -> {family: string, concept: string} -> string * covering option
  val covered_layer: theory -> {family: string, concept: string} -> covering option
  datatype member_head = Own of string | Continued of string
  type member =
   {family: string, concept: string, head: member_head, pos: Position.T,
    major_clauses: (string list * string) list}
  val member_name: string -> string -> string
  val add_member: member -> theory -> theory
  val get_member: theory -> string -> member option
  val members: theory -> (string * member) list
  val passed_to: theory -> string -> term list -> term list
  type equality =
   {prop: term,
    about:
     {path: string list, stored: {clause: int, route: string list} option,
      given: {clause: int, route: string list}} list}
  val define_instance: Proof.context ->
    {family: string option, name: binding, define: bool, concept: parent, params: term list,
     where_: wheres, premises: term list,
     conditions: {assumed: Proof.context option, given: thm -> thm -> thm list} option} ->
    theory ->
    {equalities: equality list,
     define: thm list -> theory -> {instance: instance, term: term} * theory}
end;

structure Concept_Type: CONCEPT_TYPE =
struct

(** data **)

type parent = typ list * string;

(*a theorem as the data of a theory keep it: without its theory.  It is taken in the theory
  that uses it, where it is used: looking a record up costs nothing for the theorems in it*)
abstype stored = Stored of thm
with
  fun store th = Stored (Thm.trim_context th);
  fun stored_in thy (Stored th) = Thm.transfer thy th;
  fun stored_prop (Stored th) = Thm.prop_of th;
end;

(*acc: the accessor constant, the selector of a named field; conv: acc applied to the constructor
  on its arguments == the field's argument*)
type field = {name: string option, typ: typ, acc: term, conv: stored};

(*What a concept that owns a type has.  The constructor takes the first component, then the
  fields.  first: what reads the first component: the view of the major parent, or the predicate
  concept at this type for a concept without one; first_conv: first applied to the constructor
  on its arguments == the first argument; equality: first and each accessor agree on ?r and ?r'
  ==> ?r = ?r'.  It follows from surjectivity, the constructor on what first and the accessors
  read of a value being that value, which only the declaration of the type states*)
type layer =
 {tyco: string, constructor: term, first: term, first_conv: stored, concept_conv: stored,
  fields: field list, equality: stored};

(*name: the view constant; the view of the major parent has no qualifier, and its concept_eq is
  concept (C.P ?S) = concept ?S; that of a view with a qualifier is concept (C.q ?S) = True*)
type view = {name: string, qualifier: string option, parent: parent, concept_eq: thm};

(*the view of the major parent as it is stored*)
type major = {name: string, parent: parent, concept_eq: stored};

(*a field of a view's parent: the field of the declaring concept that it is, or a value given by
  the declaring concept's where clause that is no field (the declaring concept, the value)*)
datatype slot = Field_Slot of int | Given of string * term;

(*a view with a qualifier.  const: at the declaring concept's own type arguments; parent: at
  the same; slots: one per field of the parent; def: C.q ?S == its canonical term;
  projection_equations: N (C.q ?S) = r: first one for each view below it that the header gives as a
  whole by a term r whose hidden field is True, then those that the projection equations of the
  views below make of them (closed_sources); each by the constants of the views N from the view
  to the view below it, the one applied first at the head, the name that the selector Simpset
  gives that view; written: how many of projection_equations the header gives*)
type view_entry =
 {name: string, qualifier: string, const: term, parent: parent, slots: slot list, def: stored,
  concept_eq: stored, projection_equations: (string list * stored) list, written: int};

(*owner: the concept owning the type (itself if it has a layer); scheme: the type of the
  values; major: the view of the major parent, if the concept owns a type and has one; views:
  the concept's own views with a qualifier, in header order; items: the names of its own fields
  and views with a qualifier, in header order*)
type entry =
 {name: string, args: (string * sort) list, parent: parent option, owner: string,
  layer: layer option, scheme: typ, major: major option, views: view_entry list,
  items: string list};

type info =
 {name: string, args: (string * sort) list, parent: parent option, owner: string,
  scheme: typ, views: view list};

(*where a source s of an instance comes from, and so how the values of its view come from s.
  From_Clause: a clause of the declaration gives the view as s, and they are what the clause read
  of s; From_Major_Clause: so does the clause walking the major chain alone that the definition
  takes, the one with the fewest steps (the command kept it); each with the position of the
  clause.  From_Member: they are taken over from s, the member of the family that the instance
  continues, under views, as that member stores them; Made c: projection equations make s of another
  source, the last one a projection equation of the view c with a qualifier*)
datatype source_origin =
  From_Clause of Position.T | From_Major_Clause of Position.T | From_Member | Made of string;

(*where an instance c xs takes a view from.  path: the view constants from the instance to the
  view, those of major parents included, the one applied first at the head; term: over the
  parameters xs, at the type of the view; fields: concept (N (c ?xs)) ==> concept term ==>
  N (c ?xs) = term, N being the views of path, with concept (c ?xs) first where the source rests
  on a value agreed only under the conditions of the instance; equation: N (c ?xs) = term as
  at_source_fixed gives it on c xs with forward, in a context that assumes no implication; forward:
  concept (c ?xs) ==> concept u, u being term below the views of major parents at its head;
  in_simp: whether the user's simp rewrites the views of path on the instance to term, fixed at
  the declaration; for the empty path, the views of major parents on the instance, the
  instance = term itself being no rewrite rule*)
type 'thm source_of =
  {path: string list, term: term, fields: 'thm, equation: 'thm, forward: 'thm option,
   origin: source_origin, in_simp: bool};
type source = thm source_of;

fun map_source f
    ({path, term, fields, equation, forward, origin, in_simp}: 'a source_of) : 'b source_of =
  {path = path, term = term, fields = f fields, equation = f equation,
   forward = Option.map f forward, origin = origin, in_simp = in_simp};

(*an instance constant applied to its parameters: the value of each field, and the premises of
  the instance, whose conjunction is the hidden field; def: x ?params == its canonical term;
  concept_eq: concept (x params) = that conjunction.  value_positions: for each field, the
  position of the clause that gave its value, as source_origin has it; none for a value taken
  over from the member that the instance continues.  unfolds: for each field, whether the user's
  simp rewrites it on the instance to its value, fixed at the declaration; for a value taken
  over, as the member has it.  named: for each field, whether it has a name (named_fields).
  whole: for others = t recognised beside another source on the major chain, t under views as
  a source of the empty path; no source: it serves the proof obligation of the instance alone*)
type instance_entry =
 {name: string, const: term, concept: parent, params: term list, values: term list,
  value_positions: Position.T option list, unfolds: bool list, named: bool list,
  premises: term list, def: stored, concept_eq: stored, family: string option,
  sources: stored source_of list, whole: stored source_of option};

type instance =
 {name: string, const: term, concept: parent, params: term list, premises: term list,
  constraint: term, concept_eq: thm, family: string option, sources: source list,
  unfolds: bool list};

(*owners: type constructor ~> the concept owning it; equalities: a concept owning a type ~>
  equality as users see it*)
structure Data = Theory_Data
(
  type T =
   {entries: entry Symtab.table, owners: string Symtab.table, equalities: stored Symtab.table};
  val empty = {entries = Symtab.empty, owners = Symtab.empty, equalities = Symtab.empty};
  fun merge
    ({entries, owners, equalities},
     {entries = entries', owners = owners', equalities = equalities'}) =
    {entries = Symtab.merge (K true) (entries, entries'),
     owners = Symtab.merge (K true) (owners, owners'),
     equalities = Symtab.merge (K true) (equalities, equalities')};
);

fun get_entry thy = Symtab.lookup (#entries (Data.get thy));

fun the_entry thy name =
  (case get_entry thy name of
    SOME entry => entry
  | NONE => error ("Unknown concept " ^ quote name));

fun put_entry (entry as {name, layer, ...}: entry) =
  Data.map (fn {entries, owners, equalities} =>
    {entries = Symtab.update (name, entry) entries,
     owners =
      (case layer of
        SOME {tyco, ...} => Symtab.update (tyco, name) owners
      | NONE => owners),
     equalities = equalities});

fun map_views f name thy =
  let val {args, parent, owner, layer, scheme, major, views, items, ...} = the_entry thy name in
    put_entry {name = name, args = args, parent = parent, owner = owner, layer = layer,
      scheme = scheme, major = major, views = f views, items = items} thy
  end;

fun add_view view = map_views (fn views => views @ [view]);

(*the projection equations of the view c of a concept, with how many of them the header gives*)
fun put_projection_equations c (written, projection_equations) =
  map_views (map (fn view as {name, qualifier, const, parent, slots, def, concept_eq, ...} =>
    if name = c then
      {name = name, qualifier = qualifier, const = const, parent = parent, slots = slots,
       def = def, concept_eq = concept_eq, projection_equations = projection_equations,
       written = written}: view_entry
    else view));

fun put_equality name th =
  Data.map (fn {entries, owners, equalities} =>
    {entries = entries, owners = owners,
     equalities = Symtab.update (name, store th) equalities});

(*of a concept that owns a type: concept ?x ==> concept ?y ==> the named fields along the major
  chain agree ==> ?x = ?y*)
fun equality thy =
  Option.map (stored_in thy) o Symtab.lookup (#equalities (Data.get thy));

(*the instances, by their constants*)
structure Instances = Theory_Data
(
  type T = instance_entry Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.merge (K true);
);

fun get_instance_entry thy = Symtab.lookup (Instances.get thy);

fun put_instance (instance as {name, ...}: instance_entry) =
  Instances.map (Symtab.update (name, instance));


(* families *)

(*xs as a list in a text: "a", "a and b", "a, b and c"*)
fun commas_and [x] = x
  | commas_and xs =
      let val (front, last) = split_last xs
      in commas front ^ " and " ^ last end;

(*the member of a family that later members take a view of the major chain from, the view by
  the concept owning its type; shown: its name as declared; theory: where it is defined;
  layers: the concepts owning a type along the major chain of its concept, from its own toward
  the root*)
type provider =
  {member: string, shown: string, theory: string, pos: Position.T, layers: string list};

(*a member of a family by its name as written, a.D, whether or not it provides a view (5.6 of
  the plan of zone C).  head: Own c, its own constant c; Continued c, it defines no constant and
  continues the member whose constant is c.  pos: of its binding.  major_clauses: the clauses of
  its declaration whose path walks the major chain only, each by its path and its term as
  written*)
datatype member_head = Own of string | Continued of string;
type member =
 {family: string, concept: string, head: member_head, pos: Position.T,
  major_clauses: (string list * string) list};

(*the name of the member of a family for a concept, or for a constant: a.D for D the base name*)
fun member_name family c = Long_Name.append family (Long_Name.base_name c);

(*a member as the table keeps it, with the theory where it is declared*)
type kept = {member: member, theory: string};

(*two entries of one name are one member: the same constant, or no constant and declared in
  the same theory*)
fun same_member ({member = m, theory}: kept, {member = m', theory = theory'}: kept) =
  (case (#head m, #head m') of
    (Own c, Own c') => c = c'
  | (Continued _, Continued _) => theory = theory'
  | _ => false);

(*providers: family ~> a concept owning a type ~> the provider of its view; members: by their
  names.  Theories can be merged when they agree on the provider of every view and on the member
  of every name.  A name whose members a disagreement on a view lists in full, at the type of
  those members, is not listed again*)
structure Families = Theory_Data'
(
  type T = {providers: provider Symtab.table Symtab.table, members: kept Symtab.table};
  val empty = {providers = Symtab.empty, members = Symtab.empty};
  fun merge (args: (theory * T) list) =
    let
      val keys =
        fold (fn (_, {providers, ...}) => Symtab.fold (fn (family, layers) =>
          fold (fn layer => insert (op =) (family, layer)) (Symtab.keys layers)) providers) args [];
      (*the theories with a provider of the layer, each with it*)
      fun users (family, layer) =
        args |> map_filter (fn (thy, {providers, ...}) =>
          Symtab.lookup providers family
          |> Option.mapPartial (fn layers => Symtab.lookup layers layer)
          |> Option.map (pair (Context.theory_base_name thy)));
      (*a layer with several providers: the family with the last layer that these have in
        common, how many layers they have in common, and the theories with their providers*)
      fun conflict (key as (family, _)) =
        let
          val used = users key;
          val members = distinct (op = o apply2 #member) (map #2 used);
        in
          (case members of
            {layers, ...} :: _ :: _ =>
              let
                val common =
                  filter (fn l => forall (fn p: provider => member (op =) (#layers p) l) members)
                    layers;
              in SOME ((family, hd common), (length common, used)) end
          | _ => NONE)
        end;
      (*one conflict for each such last layer, the nearer to the base the later*)
      val conflicts =
        fold (fn key =>
          (case conflict key of
            SOME (part, (depth, used)) =>
              AList.map_default (op =) (part, (depth, []))
                (apsnd (union (eq_fst (op =)) used))
          | NONE => I)) keys []
        |> sort (prod_ord string_ord (rev_order o int_ord) o
            apply2 (fn ((family, _), (depth, _)) => (family, depth)));
      (*every name with the theories that have it, in their order, each with its member*)
      val held =
        fold_rev (fn (thy, {members, ...}) =>
          Symtab.fold (fn (name, kept) => Symtab.cons_list (name, (thy, kept))) members)
          args Symtab.empty;
      (*whether a disagreement on a view lists these holders of a name in full, at the type of
        their members*)
      fun listed name holders =
        conflicts |> exists (fn ((_, layer), (_, used)) =>
          holders |> forall (fn (thy, {member = {concept, ...}, ...}: kept) =>
            #owner (the_entry thy concept) = layer andalso
              (case AList.lookup (op =) used (Context.theory_base_name thy) of
                SOME {shown, ...} => shown = name
              | NONE => false)));
      (*the names with several members, with the theories that have each, each with its
        member, except those that a disagreement on a view lists; sorted by name*)
      val clashes =
        Symtab.dest held
        |> map_filter (fn (name, holders) =>
          (case distinct same_member (map #2 holders) of
            _ :: _ :: _ => if listed name holders then NONE else SOME (name, holders)
          | _ => NONE))
        |> sort_by #1;
      val theories = map (Context.theory_base_name o #1) args;
      fun in_order names = filter (member (op =) names) theories;
      fun importing names =
        if length names = 2 then "both " ^ commas_and (map quote names) ^ " import"
        else commas_and (map quote names) ^ " all import";
      fun part ((family, layer), _) =
        "the " ^ Long_Name.base_name layer ^ " part of the family " ^ quote family;
      fun base ((family, layer), _) = quote (member_name family layer);
      fun uses indent (_, (_, used)) =
        in_order (map #1 used) |> map (fn name =>
          let val {shown, pos, theory, ...}: provider = the (AList.lookup (op =) used name) in
            indent ^ quote name ^ " uses " ^ quote shown ^ Position.here pos ^ " defined in " ^
              quote theory
          end);
      fun holds indent (name, holders) =
        holders |> map (fn (thy, {member = {pos, ...}, theory}: kept) =>
          indent ^ quote (Context.theory_base_name thy) ^ " uses " ^ quote name ^
            Position.here pos ^ " defined in " ^ quote theory);
      val names =
        in_order
          (maps (map #1 o #2 o #2) conflicts @
            maps (map (Context.theory_base_name o #1) o #2) clashes);
      fun cannot what =
        "Cannot merge theories " ^ commas_and (map quote names) ^ ": they disagree on " ^ what;
      fun parts_of cs =
        (case cs of
          [_] => "1 part of a family"
        | _ =>
            string_of_int (length cs) ^ " parts of " ^
              (case distinct (op =) (map (#1 o #1) cs) of
                [family] => "the family " ^ quote family
              | _ => "families"));
      fun names_of [_] = "1 name"
        | names_of ns = string_of_int (length ns) ^ " names";
      val sections =
        maps (fn c => ("  " ^ part c ^ " (common base: " ^ base c ^ ")") :: uses "    " c)
          conflicts @
        maps (fn n => ("  " ^ quote (#1 n)) :: holds "    " n) clashes;
    in
      (case (conflicts, clashes) of
        ([], []) =>
          fold (fn (_, {providers, members}) => fn {providers = providers', members = members'} =>
            {providers = Symtab.join (K (Symtab.merge (K true))) (providers', providers),
             members = Symtab.merge (K true) (members', members)}) args empty
      | ([c], []) =>
          error (cat_lines
            ([cannot (part c)] @ uses "  " c @
              ["You must define " ^ base c ^ " in a theory that " ^ importing names ^
                ", to serve as the common base"]))
      | (cs, []) =>
          error (cat_lines
            ([cannot (parts_of cs)] @ sections @
              ["You must define each common base in a theory that " ^ importing names]))
      | ([], [n]) =>
          error (cat_lines
            ([cannot (quote (#1 n))] @ holds "  " n @
              ["You must define " ^ quote (#1 n) ^ " only once, in a theory that " ^
                importing names]))
      | ([], ns) =>
          error (cat_lines
            ([cannot (names_of ns)] @ sections @
              ["You must define each name only once, in a theory that " ^ importing names]))
      | (cs, ns) =>
          error (cat_lines
            ([cannot (parts_of cs ^ " and " ^ names_of ns)] @ sections @
              ["You must define each common base, and each name only once, in a theory that " ^
                importing names])))
    end;
);

fun map_providers f =
  Families.map (fn {providers, members} => {providers = f providers, members = members});
fun map_members f =
  Families.map (fn {providers, members} => {providers = providers, members = f members});

fun providers thy family =
  the_default Symtab.empty (Symtab.lookup (#providers (Families.get thy)) family);


(* what other packages see *)

(*the views of a concept: that of its major parent first, then those with a qualifier*)
fun info_of thy ({name, args, parent, owner, scheme, major, views, ...}: entry) : info =
  {name = name, args = args, parent = parent, owner = owner, scheme = scheme,
   views =
    map (fn {name, parent, concept_eq}: major =>
        {name = name, qualifier = NONE, parent = parent, concept_eq = stored_in thy concept_eq})
      (the_list major) @
    map (fn {name, qualifier, parent, concept_eq, ...}: view_entry =>
        {name = name, qualifier = SOME qualifier, parent = parent,
         concept_eq = stored_in thy concept_eq})
      views};

fun get_info thy = Option.map (info_of thy) o get_entry thy;
fun the_info thy = info_of thy o the_entry thy;

(*the types of the type parameters of concept D at a structure of the type T*)
fun parameters_at thy D T =
  let
    val {args, scheme, ...} = the_entry thy D;
    val tyenv = Sign.typ_match thy (Logic.varifyT_global scheme, T) Vartab.empty;
  in
    args |> map (fn (a, sort) => (TFree (a, sort), Envir.subst_type tyenv (TVar ((a, 0), sort))))
  end;

(*the concept D at the type arguments that its structure has in the term u*)
fun parent_at thy D u : parent = (map #2 (parameters_at thy D (fastype_of u)), D);

(*whether a type still has a part left open by _: the dummy type, or the type variable that the
  reader makes of _::S*)
val has_dummy = Term.exists_subtype (fn TFree ("'_dummy_", _) => true | T => T = dummyT);

(*the hidden field of an instance with these premises: True for none, the one, or their
  conjunction, nested to the right*)
fun mk_constraint [] = \<^Const>\<open>True\<close>
  | mk_constraint premises = foldr1 HOLogic.mk_conj premises;

fun instance_of thy
    ({name, const, concept, params, premises, concept_eq, family, sources, unfolds, ...}:
      instance_entry) : instance =
  {name = name, const = const, concept = concept, params = params, premises = premises,
   constraint = mk_constraint premises, concept_eq = stored_in thy concept_eq, family = family,
   sources = map (map_source (stored_in thy)) sources, unfolds = unfolds};

fun get_instance thy = Option.map (instance_of thy) o get_instance_entry thy;

(*all instances*)
fun instances thy = map (instance_of thy o #2) (Symtab.dest (Instances.get thy));

(*the predicate concept: the operation of the class concept*)
val concept_const = \<^const_name>\<open>concept\<close>;
fun base_name (_: theory) = concept_const;

(*the concept owning the type constructor of a type, with the type arguments*)
fun owner_of_type thy (Type (tyco, Ts)) =
      Option.map (rpair Ts) (Symtab.lookup (#owners (Data.get thy)) tyco)
  | owner_of_type _ _ = NONE;

(*the concept of the type of a structure*)
fun concept_of_structure thy t = swap (the (owner_of_type thy (fastype_of t)));

(*the type constructor of the values of a concept*)
fun type_constructor thy name =
  #tyco (the (#layer (the_entry thy (#owner (the_entry thy name)))));


(* what a constant is to this package *)

datatype const_kind =
  Field_Sel of int  (*a named field: its index among the fields of every concept having it*)
| Anon_Sel of int  (*the accessor of an anonymous field: the same index*)
| Constructor of string  (*the constructor of the layer of this concept*)
| View_Const of {concept: string, major: bool}
    (*a view declared by this concept: that of its major parent, or one with a qualifier*)
| Composite_Name  (*an abbreviation of a chain of two or more views up the major chain*)
| Predicate;  (*the predicate concept*)

structure Kinds = Theory_Data
(
  type T = const_kind Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.merge (K true);
);

fun get_kind thy = Symtab.lookup (Kinds.get thy);

(*the concept that declares a constant as a view, of its major parent or with a qualifier*)
fun view_concept thy c =
  (case get_kind thy c of SOME (View_Const {concept, ...}) => SOME concept | _ => NONE);

(*a constant that selects a field of a structure, named or anonymous*)
fun is_field thy c =
  (case get_kind thy c of SOME (Field_Sel _) => true | SOME (Anon_Sel _) => true | _ => false);

fun is_composite_name thy c =
  (case get_kind thy c of SOME Composite_Name => true | _ => false);

(*the concept that declares a constant as the view of its major parent*)
fun major_view thy c =
  (case get_kind thy c of
    SOME (View_Const {concept, major = true}) => SOME concept
  | _ => NONE);



(** terms and types **)

(*the predicate of the name c applied to t*)
fun holds c t = Const (c, fastype_of t --> HOLogic.boolT) $ t;

val mk_concept = holds concept_const;

(*the concept of a proposition C t, the constant of its predicate, and t*)
fun dest_fact thy (\<^Const_>\<open>Trueprop for \<open>Const (c, _) $ t\<close>\<close>) =
      Concept.concept_of_predicate thy c |> Option.map (fn C => (C, c, t))
  | dest_fact _ _ = NONE;

fun subst_args thy (Ts, name) =
  Term.typ_subst_atomic (map TFree (#args (the_entry thy name)) ~~ Ts);

(*the type of the values of a concept at type arguments Ts*)
fun value_type thy (p as (_, name)) = subst_args thy p (#scheme (the_entry thy name));

(*the concepts along the major chain of a concept at type arguments Ts, the root first*)
fun major_chain thy (p as (_, name)) =
  (case #parent (the_entry thy name) of
    NONE => [p]
  | SOME (Us, q) => major_chain thy (map (subst_args thy p) Us, q) @ [p]);

(*the concept layer with its type arguments where it is on the major chain of the concept p at
  its type arguments*)
fun at_layer thy layer p = find_first (fn (_, c) => c = layer) (major_chain thy p);

(*the type of the structures of that layer: the type of that part of a structure of p*)
fun part_type thy layer p = Option.map (value_type thy) (at_layer thy layer p);

fun mk_prop_eq (t, u) = HOLogic.mk_Trueprop (HOLogic.mk_eq (t, u));

(*instantiate stored terms (type variables as TFree) at the types making each stored type of
  pairs the actual type paired with it*)
fun matcher thy pairs =
  let val tyenv = fold (Sign.typ_match thy o apfst Logic.varifyT_global) pairs Vartab.empty
  in Envir.subst_term_types tyenv o Logic.varify_types_global end;

(*apply a stored term f (type variables as TFree) to x, instantiating the type of f by matching
  its domain against the type of x; the application is beta-normalised, x included*)
fun app thy f x =
  Envir.beta_norm (matcher thy [(domain_type (fastype_of f), fastype_of x)] f $ x);


(** the views along the major chain **)

(*the view of the major parent of the concept owning the type of t, applied to t*)
fun major_step thy t =
  (case owner_of_type thy (fastype_of t) of
    SOME (C, _) =>
      (case the_entry thy C of
        {parent = SOME _, layer = SOME {first, ...}, ...} => SOME (app thy first t)
      | _ => NONE)
  | NONE => NONE);

(*t under one view of a major parent, under two, and so on up to the root*)
fun up_major_chain thy t =
  (case major_step thy t of
    NONE => []
  | SOME u => u :: up_major_chain thy u);

(*the name of the chain of views at the head of t: that of its outermost view*)
val chain_name = Long_Name.base_name o dest_Const_name o Term.head_of;

(*the names that a concept owning its type has along its major chain: that of the view of its
  major parent, then its composite names, one for each chain of views above it, named as its
  outermost view.  No two views on the chain have one name, as no two concepts on it do*)
fun reserved_view_names thy name =
  (case the_entry thy name of
    {owner, scheme, ...} =>
      if owner <> name then []
      else map chain_name (up_major_chain thy (Free ("s", scheme))));

(*t under the views of major parents that lead to the type owned by a concept; none where that
  concept is not on the major chain of the type of t, or t is no value of a concept*)
fun under_views_to thy owner t =
  (case owner_of_type thy (fastype_of t) of
    SOME (C, _) =>
      if C = owner then SOME t
      else Option.mapPartial (under_views_to thy owner) (major_step thy t)
  | NONE => NONE);

(*the same, for a value that has such views*)
fun at_owner thy owner t =
  (case under_views_to thy owner t of
    SOME t' => t'
  | NONE => raise TERM ("at_owner: " ^ owner ^ " is not on the major chain", [t]));

(*the views that take a value of type T to the type of a concept on the major chain of the
  concept owning T, the one applied first at the head; none if it is not on that chain*)
fun views_to thy T D =
  let
    fun views (v $ t) = views t @ [v]
      | views _ = [];
  in Option.map views (under_views_to thy (#owner (the_entry thy D)) (Free ("x", T))) end;

(*the views of major parents at the head of a structure term, as constants with their types,
  the one applied first at the head, with the term below them*)
fun strip_major_views thy t =
  let
    fun strip views (u as (v as Const (c, _)) $ s) =
          if is_some (major_view thy c) then strip (v :: views) s else (views, u)
      | strip views u = (views, u);
  in strip [] t end;

(*a structure term below the views of major parents at its head*)
fun below_major_views thy = #2 o strip_major_views thy;

(*concept (V t) == concept t, V the views of major parents at the head of V t: such a view keeps
  the hidden field.  Any other cterm is left as it is*)
fun concept_below_views_conv ctxt =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun kept c =
      major_view thy c |> Option.mapPartial (#major o the_entry thy)
      |> Option.map (mk_meta_eq o stored_in thy o #concept_eq);
    fun step ct =
      (case Thm.term_of ct of
        _ $ (Const (c, _) $ _) =>
          (case kept c of
            SOME eq => Conv.rewr_conv eq ct
          | NONE => Conv.no_conv ct)
      | _ => Conv.no_conv ct);
  in Conv.repeat_conv step end;

(*concept_below_views_conv at concept t*)
fun concept_below_views ctxt t = concept_below_views_conv ctxt (Thm.cterm_of ctxt (mk_concept t));


(** texts **)

fun pretty_parent thy (Ts, name) = Syntax.string_of_typ_global thy (Type (name, Ts));

(*the noun for the number of xs*)
fun plural [_] noun = noun
  | plural _ noun = noun ^ "s";


val implode_path = Long_Name.implode;


(** the fields of a concept **)

fun the_layer thy name = the (#layer (the_entry thy name));

(*the concepts owning a layer along the major chain, the root first, each at its type
  arguments*)
fun chain thy p =
  filter (fn (_, name) => is_some (#layer (the_entry thy name))) (major_chain thy p);

(*a field of the values of a concept: typ at the actual types; acc as stored, at the owner's own
  types; owner: the concept whose layer has it*)
type flat_field = {name: string option, typ: typ, acc: term, conv: stored, owner: string};

(*the fields of the values of a concept at type arguments Ts, the root's first; a field has the
  same index in every concept whose values have it*)
fun flat_fields thy p : flat_field list =
  chain thy p |> maps (fn p' as (_, owner) =>
    map (fn {name, typ, acc, conv} =>
        {name = name, typ = subst_args thy p' typ, acc = acc, conv = conv, owner = owner})
      (#fields (the_layer thy owner)));

(*a stored constant of the concept owning a type (an accessor, a view) on a value of that type
  or of the type of a descendant along the major chain*)
fun app_at thy owner f t = app thy f (at_owner thy owner t);

(*a stored constant f (type variables as TFree) applied to xs, its type instantiated by matching
  the types of its arguments against those of xs*)
fun apps thy f xs =
  let val Ts = take (length xs) (binder_types (fastype_of f))
  in list_comb (matcher thy (Ts ~~ map fastype_of xs) f, xs) end;

(*the canonical term of a value of concept p: the constructors along the major chain, the root's
  on the hidden field, each on the one before it and on its fields; ts: the fields, the root's
  first*)
fun mk_value thy p hidden ts =
  let
    fun build [] inner _ = inner
      | build ((_, owner) :: rest) inner ts =
          let
            val {constructor, fields, ...} = the_layer thy owner;
            val (own, ts') = chop (length fields) ts;
          in build rest (apps thy constructor (inner :: own)) ts' end;
  in build (chain thy p) hidden ts end;


(** paths in a view **)

fun the_view thy d c =
  the (find_first (fn {name, ...}: view_entry => name = c) (#views (the_entry thy d)));

(*the stored constant of a view*)
fun view_const thy c =
  (case get_kind thy c of
    SOME (View_Const {concept = d, major}) =>
      if major then #first (the_layer thy d) else #const (the_view thy d c)
  | _ => raise Fail ("view_const: " ^ c));

(*the views by their constants, the one applied first at the head, applied to a structure*)
fun apply_views thy views t = fold (app thy o view_const thy) views t;

(*whether the header of a view c with a qualifier gives a view below c as a whole, so that c has
  projection equations*)
fun has_projection_equation thy c =
  (case get_kind thy c of
    SOME (View_Const {concept, major = false}) =>
      not (null (#projection_equations (the_view thy concept c)))
  | _ => false);

(*the major parent of the view of p at its types, with the constant of its view unless the
  concept of the view is a refinement, which shares the type*)
fun super_of thy (p as (_, name)) =
  (case the_entry thy name of
    {parent = SOME (Us, q), major, ...} =>
      SOME ((map (subst_args thy p) Us, q), Option.map #name major)
  | _ => NONE);

(*a child of the view of a concept: a field (index into its fields), or a view with a qualifier
  (the constants of the views that lead from the view of the concept to it, those of major
  parents first, the one applied first at the head; its parent at the types of the view of the
  concept; the slots of the parent's fields).  A view is reached by these constants and in no
  other way: a path through it records them, and a term through it is made of them*)
datatype child =
  Field_Child of int
| View_Child of {views: string list, parent: parent, slots: slot list};

(*the fields and views of the view of p by name, each with the constant and the concept
  declaring it; the views of the root of the major chain first*)
fun children thy p =
  let
    val fields =
      map_index I (flat_fields thy p)
      |> map_filter (fn (i, {name, owner, ...}) =>
          Option.map (fn c => (Long_Name.base_name c, (Field_Child i, (c, owner)))) name);
    (*the views of the concepts along the major chain from p', to whose type the views of
      major parents in passed lead*)
    fun views passed (p' as (_, d)) =
      (case super_of thy p' of
        SOME (p'', v) => views (passed @ the_list v) p''
      | NONE => []) @
      map (fn {name, qualifier, parent = (Vs, r), slots, ...}: view_entry =>
          (qualifier,
            (View_Child {views = passed @ [name], parent = (map (subst_args thy p') Vs, r),
                slots = slots},
              (name, d))))
        (#views (the_entry thy d));
  in fields @ views [] p end;

(*a view of the view of p, by the constants that lead to it, of a structure of that view or of
  the type of a descendant along the major chain*)
fun view_at thy ((_, name): parent) views t =
  apply_views thy views (at_owner thy (#owner (the_entry thy name)) t);

(*the first view of the view of p holding its field k, if any: the first view's qualifier, the
  constants that lead to it, its parent, and the field's index in the parent*)
fun find_holder thy p k =
  get_first (fn (x, (View_Child {views, parent, slots}, _)) =>
      (case find_index (fn s => s = Field_Slot k) slots of
        ~1 => NONE
      | r => SOME (x, views, parent, r))
    | _ => NONE) (children thy p);

(*the same for an anonymous field k, which a view holds*)
fun holder thy p k =
  (case find_holder thy p k of
    SOME h => h
  | NONE => raise Fail "holder: an anonymous field held by no view");

(*field k of a structure t of concept p as users see it: the selector applied to t under the
  views of major parents for a named field; for an anonymous field, the read through its holder*)
fun read_field thy p k t =
  (case nth (flat_fields thy p) k of
    {name = SOME _, acc, owner, ...} => app_at thy owner acc t
  | _ =>
      let val (_, views, parent, r) = holder thy p k
      in read_field thy parent r (view_at thy p views t) end);

(*every read of field k of a structure t of concept p: by its selector where it is named, and
  through each view that holds it, at each place where it holds it, by every read of the field
  there.  A tower of views that each take a part of the one before has one such read for each
  of them.  The first is the read of read_field*)
fun field_reads thy p k t =
  (case nth (flat_fields thy p) k of
    {name = SOME _, acc, owner, ...} => [app_at thy owner acc t]
  | _ => []) @
  maps (fn (_, (View_Child {views, parent, slots}, _)) =>
      flat (map_index (fn (r, s) =>
        if s = Field_Slot k then field_reads thy parent r (view_at thy p views t) else []) slots)
    | _ => []) (children thy p);

(*the path naming field k of concept p*)
fun field_path thy p k =
  (case nth (flat_fields thy p) k of
    {name = SOME c, ...} => [Long_Name.base_name c]
  | _ => let val (x, _, parent, r) = holder thy p k in x :: field_path thy parent r end);

(*the view of the concept named seg above the view of p on its major chain, at the view's
  types, with the constants of the views of major parents on the way, the one applied first at
  the head, and the steps taken, a step to the major parent of a refinement too; none where no
  concept above it has that name*)
fun up_to_named thy p seg =
  let
    fun up p' passed steps =
      (case super_of thy p' of
        SOME (q as (_, name), v) =>
          if Long_Name.base_name name = seg then SOME (q, passed @ the_list v, steps + 1)
          else up q (passed @ the_list v) (steps + 1)
      | NONE => NONE);
  in up p [] 0 end;

(*a view: its concept, its slots, the constants of the views on the path to it, those of major
  parents included*)
datatype target = Slot of slot | View_Target of parent * slot list * string list;

(*how a path walks: for each segment, whether it names a concept on the major chain rather than
  a component; the steps up the major chain in all*)
type walk = {major: bool list, steps: int};

(*the path walked so far, the view, the missing name and its position*)
exception NO_FIELD of string list * parent * string * Position.T;

(*resolve a path in the view of concept p with the given slots, those of its fields, with how
  the path walks.  A segment is a component of the view, or the name of a concept above it on
  its major chain, which reaches the view of that concept; the naming rules keep the two apart*)
fun resolve thy p0 slots0 path =
  let
    fun walk p slots views walked major steps [] =
          (View_Target (p, slots, rev views), {major = rev major, steps = steps})
      | walk p slots views walked major steps ((seg, pos) :: segs) =
          (case AList.lookup (op =) (children thy p) seg of
            SOME (Field_Child i, _) =>
              if null segs then (Slot (nth slots i), {major = rev (false :: major), steps = steps})
              else raise NO_FIELD (walked, p, implode_path (seg :: map #1 segs), pos)
          | SOME (View_Child {views = to_view, parent = p', slots = vslots}, _) =>
              walk p' (map (fn Field_Slot i => nth slots i | g => g) vslots) (rev to_view @ views)
                (walked @ [seg]) (false :: major) steps segs
          | NONE =>
              (case up_to_named thy p seg of
                SOME (p', passed, n) =>
                  walk p' (take (length (flat_fields thy p')) slots) (rev passed @ views)
                    (walked @ [seg]) (true :: major) (steps + n) segs
              | NONE => raise NO_FIELD (walked, p, seg, pos)));
  in walk p0 slots0 [] [] [] 0 path end;

(*the second line of the messages about a missing component of the view of p*)
fun fields_line thy p =
  let
    val fields = map #1 (children thy p);
    val base =
      (case super_of thy p of
        SOME ((_, q), _) => "; its base is named " ^ quote (Long_Name.base_name q)
      | NONE => "");
  in
    (case fields of
      [] => "It has no components"
    | [x] => "Its component is " ^ quote x
    | _ => "Its components are " ^ commas_quote fields) ^ base
  end;

(*the parent named by the path prefix @ walked of concept cname, or cname itself when that path
  is empty, has no component seg*)
fun no_field_error thy cname prefix (walked, p, seg, pos) =
  let
    val path = prefix @ walked;
    val head =
      if null path then "The concept " ^ quote cname
      else
        "The component " ^ implode_path path ^ ": " ^ quote (pretty_parent thy p) ^
          " of concept " ^ quote cname;
  in
    error (head ^ " has no component named " ^ quote seg ^ Position.here pos ^ "\n" ^
      fields_line thy p)
  end;

(*Whose components the where clauses of a parent give, as the user named it.  In a header: the
  qualifier of the parent, which the paths of a complaint follow as one path from the new
  concept.  Of an instance: its name, which a complaint puts after the path, as the name has
  dots of its own*)
datatype owner = In_Header of string | Of_Instance of string;

(*the component at a path of the owner as a complaint names it: quoted, with the position after
  the quote*)
fun component_at owner path pos =
  (case owner of
    In_Header q => quote (implode_path (q :: path)) ^ Position.here pos
  | Of_Instance x => quote (implode_path path) ^ Position.here pos ^ " of " ^ quote x);


(** where clauses **)

(*what a where clause gives: one field of the parent, or a view as a whole, each of whose fields
  (field of the parent, field of the view) is read from the value; with the constants of the views
  on the path to the view, and how the path walks*)
datatype given =
  Given_Field of int
| Given_View of parent * (int * int) list * string list * walk;

(*the fields of the parent that a where clause gives, each with its path below the clause's*)
fun given_fields _ (Given_Field j) = [(j, [])]
  | given_fields thy (Given_View (p', jks, _, _)) = map (fn (j, k) => (j, field_path thy p' k)) jks;

(*no field of p given twice in a header; q: the qualifier of p, which the paths follow*)
fun check_twice thy p q entries =
  let
    (*a field with the clause giving it: its index, its path, the field's path below it*)
    val assigned =
      flat (map_index (fn (i, (path, _, g)) =>
        map (fn (j, sub) => (j, (i, path, sub))) (given_fields thy g)) entries);
  in
    assigned |> List.app (fn (j, _) =>
      (case filter (fn (j', _) => j' = j) assigned of
        (_, (i0, path0, sub0)) :: (_, (i2, path2, sub2)) :: _ =>
          let
            (*two fields of one clause are told apart by their paths below it*)
            fun shown path sub =
              quote (implode_path (q :: map #1 path @ (if i0 = i2 then sub else [])));
            val p0 = shown path0 sub0 and p2 = shown path2 sub2;
            val here = Position.here (#2 (List.last path2));
          in
            error ("The component " ^ quote (implode_path (q :: field_path thy p j)) ^
              (if p0 = p2 then here ^ " is specified twice"
               else " is specified twice: by " ^ p0 ^ " and by " ^ p2 ^ here))
          end
      | _ => ()))
  end;

(*the fields of the view of p, each a slot of its own*)
fun own_slots thy p = map Field_Slot (0 upto length (flat_fields thy p) - 1);

(*how a path walks in the view of concept p, with the view it reaches, none where it reaches a
  field; none where a segment names nothing*)
fun walk_path thy p path =
  (case
    SOME (resolve thy p (own_slots thy p) (map (rpair Position.none) path))
      handle NO_FIELD _ => NONE
   of
    SOME (target, {major, steps}) =>
      SOME
       {view = (case target of View_Target (p', _, _) => SOME p' | Slot _ => NONE),
        major = major, steps = steps}
  | NONE => NONE);

(*the type that the right-hand side of a where clause at this path in the view of p is read
  against: that of the field or of the view that the path names.  dummyT where the path names
  neither, as others does, or a field that is not the view's to give: the definition of an
  instance complains of those*)
fun clause_type thy p path =
  (case SOME (#1 (resolve thy p (own_slots thy p) path)) handle NO_FIELD _ => NONE of
    SOME (Slot (Field_Slot j)) => #typ (nth (flat_fields thy p) j)
  | SOME (View_Target (p', _, _)) => value_type thy p'
  | _ => dummyT);

(*the fields of concept p that a structure t has at the same paths: the index of each in p, with
  what is read of t there; none where t is no structure*)
fun same_paths thy p t =
  (case owner_of_type thy (fastype_of t) of
    SOME (C, Ts) =>
      let
        val p_T = (Ts, C);
        val slots = own_slots thy p_T;
        (*a name on the major chain of t's concept is no component of t*)
        fun at j =
          (case
            SOME (resolve thy p_T slots (map (rpair Position.none) (field_path thy p j)))
              handle NO_FIELD _ => NONE
           of
            SOME (Slot (Field_Slot k), {major, ...}) =>
              if exists I major then NONE else SOME (j, read_field thy p_T k t)
          | _ => NONE);
      in map_filter at (0 upto length (flat_fields thy p) - 1) end
  | NONE => []);

(*for the fields of concept p that a structure of type T has at the same paths: the type of the
  field of p, and the type of what is read of the structure there.  others = t gives a field by
  these paths: where the types of a pair do not agree, the definition of the instance
  complains*)
fun others_types thy p T =
  same_paths thy p (Free ("t", T)) |> map (fn (j, v) =>
    (#typ (nth (flat_fields thy p) j), fastype_of v));

(*resolve the where clauses in the view of p, of this owner; a clause may not reach a field that
  the parent's where clause already gave, directly or through a view*)
fun resolve_entries thy p no_field owner where_ =
  let
    val ident = own_slots thy p;
    fun already_given path pos (d, t) =
      error ("The component " ^ component_at owner path pos ^
        " is already specified by " ^ quote (Long_Name.base_name d) ^ " itself as " ^
        quote (Syntax.string_of_term_global thy t) ^ "; it cannot be specified again");
    fun entry (path, rhs) =
      let
        val pos = #2 (List.last path);
        (*the field of p in a slot; sub: its path below the clause's path*)
        fun field _ (Field_Slot j) = j
          | field sub (Given g) = already_given (map #1 path @ sub ()) pos g;
      in
        (case resolve thy p ident path handle NO_FIELD e => no_field e of
          (Slot s, _) => (path, rhs, Given_Field (field (K []) s))
        | (View_Target (p', slots, views), walk) =>
            (path, rhs,
              Given_View (p',
                map_index (fn (k, s) => (field (fn () => field_path thy p' k) s, k)) slots, views,
                walk)))
      end;
  in map entry where_ end;

(*a value u with its type, as the complaints of a type that does not fit end*)
fun value_with_type ctxt u =
  quote (Syntax.string_of_term ctxt u) ^ " has type " ^
    quote (Syntax.string_of_typ ctxt (fastype_of u));

(*the component at this path, written at this position, of the owner expects what the value u
  assigned to it does not have: a type, or a concept type*)
fun expected ctxt (path, pos) owner what u =
  "The component " ^ component_at owner path pos ^ " expects " ^ what ^
    ", but the assigned value " ^ value_with_type ctxt u;

fun wrong_type ctxt at owner T u =
  error (expected ctxt at owner ("type " ^ quote (Syntax.string_of_typ ctxt T)) u);

(*the right-hand side rhs of the where clause at path, of the owner, does not fit the type T*)
fun misfit ctxt owner path T rhs msg =
  let val u = Syntax.read_term ctxt rhs handle ERROR _ => error msg
  in wrong_type ctxt (map #1 path, #2 (List.last path)) owner T u end;

(*read the right-hand side of a where clause in the view of p against the type of what it
  gives.  A view may be given by a term of the type of a descendant along the major chain: it
  is put under the views to the view's type*)
fun read_given thy ctxt p owner (path, rhs, given) =
  let
    fun read_at T = Syntax.parse_term ctxt rhs |> Type.constraint T |> Syntax.check_term ctxt;
    fun fits T u = can (Sign.typ_unify thy (fastype_of u, T)) (Vartab.empty, 0);
  in
    (case given of
      Given_Field j =>
        let val {typ, ...} = nth (flat_fields thy p) j
        in read_at typ handle ERROR msg => misfit ctxt owner path typ rhs msg end
    | Given_View (p' as (_, q), _, _, _) =>
        let
          val T = value_type thy p';
          (*a value of a descendant: under the views to the type of the view*)
          fun lifted msg =
            (case try (Syntax.read_term ctxt) rhs of
              SOME u =>
                (case under_views_to thy (#owner (the_entry thy q)) u of
                  SOME u' => if fits T u' then u' else misfit ctxt owner path T rhs msg
                | NONE => misfit ctxt owner path T rhs msg)
            | NONE => error msg);
        in read_at T handle ERROR msg => lifted msg end)
  end;

(*how a complaint names the where clause of a component, which is quoted with its position*)
fun assignment_of component = "The assignment of the component " ^ component;

(*the right-hand side of a clause, named as a complaint names it, uses x, which nothing defines*)
fun undefined_constant clause x = error (clause ^ " uses undefined constant " ^ quote x);

(*the types in the right-hand side t of a clause, named as a complaint names it, are
  determined: its type variables are among those of T, the type of the constant being defined*)
fun check_determined ctxt T clause t =
  (case Undetermined_Types.to_annotate (Term.add_tfreesT T []) t of
    [] => ()
  | terms => error (clause ^ " " ^ Undetermined_Types.message ctxt terms));

(*the fields that a where clause gives, with their values*)
fun given_values _ (Given_Field j) t = [(j, t)]
  | given_values thy (Given_View (p', jks, _, _)) t =
      map (fn (j, k) => (j, read_field thy p' k t)) jks;

(*a clause gives a field of the view of p directly: a field by its path; of a view, the fields
  that the view itself stores, whose paths run through it, the segments on the major chain left
  out.  The other fields that a view reaches, it gives through a mapping of a header*)
fun gives_directly _ _ (_, _, Given_Field _) _ = true
  | gives_directly thy p (path, _, Given_View (_, _, _, {major, ...})) j =
      is_prefix (op =) (map_filter (fn ((seg, _), m) => if m then NONE else SOME seg)
        (path ~~ major)) (field_path thy p j);

(*a value that a where clause of an instance gives a field: the clause by its number in read
  and its path; sub: the path of the field below the clause's; directly: as gives_directly says*)
type given_value =
 {value: term, clause: int, path: (string * Position.T) list, sub: string list, directly: bool};

(*the value stored for a field of an instance: that of the member of the family that the
  instance continues, or one that a clause gives*)
datatype stored_field = Inherited of term | Written of given_value;


(** reading a structure **)

(*what a stored instance applied to args makes of a term over its parameters, m instantiating
  what is stored*)
fun instance_subst m ({params, ...}: instance_entry) args = subst_free (map m params ~~ args) o m;

(*the same at the actual type T of the constant of the instance*)
fun instance_term thy (inst as {const, ...}: instance_entry) T =
  instance_subst (matcher thy [(fastype_of const, T)]) inst;

(*what a constant at the head of a structure is: an instance, a view with a qualifier, or the
  view of the major parent of a concept; nothing is instantiated*)
datatype head =
  Instance_Head of instance_entry | View_Head of view_entry | Major_Head of string;

fun head_of thy c =
  (case get_instance_entry thy c of
    SOME inst => SOME (Instance_Head inst)
  | NONE =>
      (case get_kind thy c of
        SOME (View_Const {concept = d, major}) =>
          SOME (if major then Major_Head d else View_Head (the_view thy d c))
      | _ => NONE));

(*what a term is by its head, with the type of the constant and the arguments: an instance
  applied to all its parameters; a view applied to one structure*)
fun dest_head thy w =
  (case strip_comb w of
    (Const (c, T), args) =>
      (case (head_of thy c, args) of
        (SOME (head as Instance_Head {params, ...}), _) =>
          if length args = length params then SOME (head, T, args) else NONE
      | (SOME head, [_]) => SOME (head, T, args)
      | _ => NONE)
  | _ => NONE);

(*s of v s for a view v, that of a major parent too*)
fun dest_view thy w =
  (case dest_head thy w of
    SOME (View_Head _, _, [s]) => SOME s
  | SOME (Major_Head _, _, [s]) => SOME s
  | _ => NONE);

(*the head of t is a constructor*)
fun is_constructed thy t =
  (case Term.head_of t of
    Const (c, _) => (case get_kind thy c of SOME (Constructor _) => true | _ => false)
  | _ => false);

(*what the accessor constant c reads of a constructor on its arguments, for a structure of the
  type that concept C owns at Ts: a field, the value of the major parent, or the hidden field*)
fun accessor thy (p as (_, C)) c =
  let
    fun field j = SOME (#conv (nth (flat_fields thy p) j));
    fun of_layer select = SOME (select (the_layer thy C));
  in
    (case get_kind thy c of
      SOME (Field_Sel j) => field j
    | SOME (Anon_Sel j) => field j
    | SOME (View_Const {major = true, ...}) => of_layer #first_conv
    | SOME Predicate => of_layer #concept_conv
    | _ => NONE)
    |> Option.map (stored_in thy)
  end;

(*the structure ct == a term that a constructor makes: by the definition of its head; for the
  view of a major parent, what the view reads of such a term of its argument, unfolded in turn*)
fun unfolded ctxt ct =
  let
    val thy = Proof_Context.theory_of ctxt;
    val w = Thm.term_of ct;
  in
    if is_constructed thy w then SOME (Thm.reflexive ct)
    else
      (case dest_head thy w of
        SOME (Instance_Head {def, ...}, _, _) => SOME (Conv.rewr_conv (stored_in thy def) ct)
      | SOME (View_Head {def, ...}, _, _) => SOME (Conv.rewr_conv (stored_in thy def) ct)
      | SOME (Major_Head _, _, _) =>
          read ctxt ct |> Option.mapPartial (fn th =>
            unfolded ctxt (Thm.rhs_of th) |> Option.map (Thm.transitive th))
      | NONE => NONE)
  end

(*ct, an accessor constant applied to a structure w == what it reads of the term that a
  constructor makes of w*)
and read ctxt ct =
  let
    val thy = Proof_Context.theory_of ctxt;
    val (acc, w) = Thm.dest_comb ct;
    val conv =
      (case (Thm.term_of acc, owner_of_type thy (Thm.typ_of_cterm w)) of
        (Const (c, _), SOME (C, Ts)) => accessor thy (Ts, C) c
      | _ => NONE);
  in
    (case conv of
      SOME conv =>
        unfolded ctxt w |> Option.map (fn def =>
          let val th = Drule.arg_cong_rule acc def
          in Thm.transitive th (Conv.rewr_conv conv (Thm.rhs_of th)) end)
    | NONE => NONE)
  end;

(*ct == ct as users see it: the accessor of an anonymous field applied to a structure is the read
  through the views holding the field, as read_field writes it; any other term is left*)
fun folded ctxt ct =
  let val thy = Proof_Context.theory_of ctxt in
    (case Thm.term_of ct of
      Const (c, _) $ u =>
        (case (get_kind thy c, owner_of_type thy (fastype_of u)) of
          (SOME (Anon_Sel k), SOME (C, Ts)) =>
            let
              val (_, views, parent, r) = holder thy (Ts, C) k;
              val {acc, owner, ...} = nth (flat_fields thy parent) r;
              val ct' = Thm.cterm_of ctxt (app_at thy owner acc (view_at thy (Ts, C) views u));
            in Thm.transitive (Thm.symmetric (the (read ctxt ct'))) (folded ctxt ct') end
        | _ => Thm.reflexive ct)
    | _ => Thm.reflexive ct)
  end;

(*th continued: where its right side is an accessor constant applied to a structure that ok
  holds of, that is read, for as long as it can be*)
fun read_on ctxt ok th =
  (case Thm.term_of (Thm.rhs_of th) of
    Const _ $ w =>
      (case if ok w then read ctxt (Thm.rhs_of th) else NONE of
        SOME th' => read_on ctxt ok (Thm.transitive th th')
      | NONE => th)
  | _ => th);

(*an equation as users see its right side: the accessor of an anonymous field is read on where
  its structure can be read, else written as the read through its view*)
fun shown ctxt th =
  let
    val thy = Proof_Context.theory_of ctxt;
    val rhs = Thm.rhs_of th;
  in
    (case Thm.term_of rhs of
      Const (c, _) $ _ =>
        (case get_kind thy c of
          SOME (Anon_Sel _) =>
            Thm.transitive th
              (case read ctxt rhs of SOME th' => shown ctxt th' | NONE => folded ctxt rhs)
        | _ => th)
    | _ => th)
  end;

(*the equation that the selector simproc gives for ct, an accessor constant applied to a
  structure: none where the right side would be ct itself, or a constructor's application,
  which no user sees*)
fun value_equation ctxt ct =
  let val thy = Proof_Context.theory_of ctxt in
    Option.map (shown ctxt) (read ctxt ct)
    |> Option.mapPartial (Option.filter (fn th =>
      let val rhs = Thm.term_of (Thm.rhs_of th)
      in not (rhs aconv Thm.term_of ct) andalso not (is_constructed thy rhs) end))
  end;


(** equations **)

val concl_of = HOLogic.dest_Trueprop o Logic.strip_imp_concl;
val lhs_of = #1 o HOLogic.dest_eq o concl_of;
val lhs_of_cterm = Thm.dest_arg1 o HOLogic.dest_judgment o Drule.strip_imp_concl;

fun trans th1 th2 = @{thm trans} OF [th1, th2];
fun sym th = th RS @{thm sym};

(*f x = f y from x = y, whose variables may be schematic*)
fun cong ctxt f th =
  let
    val T = fastype_of (lhs_of (Thm.prop_of th));
    val z = singleton (Name.variant_list (Term.add_free_names (f (Const ("", T))) [])) "z";
    val g = lambda (Free (z, T)) (f (Free (z, T)));
    val i = Term.maxidx_of_term g + 1;
  in
    Drule.infer_instantiate ctxt [(("f", i), Thm.cterm_of ctxt g)]
      (Thm.incr_indexes i @{thm arg_cong}) OF [th]
  end;

(*s = t from x = y, where eq_x is f x = s and eq_y is f y = t*)
fun through ctxt f (eq_x, eq_y) th = trans (sym eq_x) (trans (cong ctxt f th) eq_y);


(** theorems instantiated by matching **)

(*a term under an instantiation got by matching, beta-normalised*)
fun instantiated env = Envir.beta_norm o Envir.subst_term env;

(*a matcher as an instantiation*)
fun instantiation (tyenv, tenv) =
  (TVars.build (tyenv |> Vartab.fold (fn (ai, (S, T)) => TVars.add ((ai, S), T))),
   Vars.build (tenv |> Vartab.fold (fn (xi, (T, t)) =>
    Vars.add ((xi, Envir.subst_type tyenv T), t))));

(*an instantiation certified in ctxt*)
fun certify ctxt (instT, inst) =
  (TVars.map (K (Thm.ctyp_of ctxt)) instT, Vars.map (K (Thm.cterm_of ctxt)) inst);

(*the pattern has none of the variables that env instantiates*)
fun matches thy pair env =
  SOME (Pattern.match thy pair env) handle Pattern.MATCH => NONE | Pattern.Pattern => NONE;

(*the instantiation that makes the subterm of the proposition of th that select gives obj, with
  th, its variables kept apart from those of obj.  The matching is on terms: an obj that is
  ill-typed or does not fit gives none*)
fun match_at thy select obj th =
  let val th' = Thm.incr_indexes (Term.maxidx_of_term obj + 1) th in
    matches thy (select (Thm.prop_of th'), obj) (Vartab.empty, Vartab.empty)
    |> Option.map (rpair th')
  end;

(*th so instantiated; Pattern.MATCH without such an instantiation*)
fun instantiate_at ctxt select obj th =
  (case match_at (Proof_Context.theory_of ctxt) select obj th of
    SOME (env, th') => Thm.instantiate (certify ctxt (instantiation env)) th'
  | NONE => raise Pattern.MATCH);

(*match_at for a certified obj, select on cterms: Thm.match gives the instantiation certified.
  The variables of th are kept apart by the maxidx of the term, as match_at keeps them*)
fun match_at_cterm select ct th =
  let
    val ct' = Thm.adjust_maxidx_cterm ~1 ct;
    val th' = Thm.incr_indexes (Thm.maxidx_of_cterm ct' + 1) th;
  in
    SOME (Thm.match (select (Thm.cprop_of th'), ct'), th')
      handle Pattern.MATCH => NONE | Pattern.Pattern => NONE
  end;

(*instantiate_at for a certified obj*)
fun instantiate_at_cterm select ct th =
  (case match_at_cterm select ct th of
    SOME (inst, th') => Thm.instantiate inst th'
  | NONE => raise Pattern.MATCH);


(** theorems up to beta-eta **)

(*a theorem of ct from one of the beta-eta normal form of ct*)
fun of_normal_form ct th = Thm.equal_elim (Thm.symmetric (Drule.beta_eta_conversion ct)) th;

(*a theorem of ct from one of a proposition with the same beta-eta normal form*)
fun stating ct th =
  if Thm.prop_of th aconv Thm.term_of ct then th
  else of_normal_form ct (Conv.fconv_rule Drule.beta_eta_conversion th);


(** fixing schematic variables **)

(*A context that fixes the schematic variables of the terms, with the ways there, for terms and
  theorems, and back, for terms and theorems; thaw_above k: thaw and thaw_thm with the
  indexes of the variables raised by k*)
type fixing =
 {context: Proof.context, fix: term -> term, freeze: thm -> thm, thaw: term -> term,
  thaw_thm: thm -> thm, thaw_above: int -> (term -> term) * (thm -> thm)};

(*the counter that names the type variables fixed along a context*)
structure Fixed_Types = Proof_Data
(
  type T = int;
  fun init _ = 0;
);

(*free type variables of these sorts, named by that number, skipping a name that the context has
  declared, as Variable.next_bound names term variables; declared as Variable.invent_types
  declares its own*)
fun fix_types Ss ctxt =
  let
    val names = Variable.names_of ctxt;
    fun name n =
      let val a = "'" ^ Name.bound n
      in if Name.is_declared names a then name (n + 1) else (a, n + 1) end;
    val (tfrees, n) = fold_map (fn S => name #>> rpair S) Ss (Fixed_Types.get ctxt);
  in
    (tfrees,
      ctxt |> Fixed_Types.put n
      |> fold (Variable.declare_constraints o Logic.mk_type o TFree) tfrees)
  end;

(*all but these type and term variables, which stay schematic; none of the others has one of
  these type variables in its type.  The variables are numbered in the order in which
  import_inst reads those of ts.  No name is a variant among the names that the context has
  taken, which vary from place to place: a term variable is fixed as a focus under bound_focus
  fixes a parameter, by the counter of bounds of the context, as the simplifier names the
  variable of a binder; a type variable by Fixed_Types; either counter skips a name that the
  context has declared.  Where the counters of two contexts differ, these names still stand in
  one order to each other and to every other name, so what reads the order of terms does the
  same in both.  That needs each counter above every such name in the terms met there, as it is
  in a context made from the one that made them, and both counters below 1000, where the names
  get longer (4.14 of the plan of the cache).
  Concept_Search.for_closing and fits_closing keep what this fixes for the context of a premise
  state*)
fun fix_schematics_except (keptT, kept) ctxt ts : fixing =
  let
    val tvars = subtract (op =) keptT (TVars.list_set (TVars.build (fold TVars.add_tvars ts)));
    val vars = subtract (op =) kept (Vars.list_set (Vars.build (fold Vars.add_vars ts)));
    val (tfrees, ctxt1) = fix_types (map #2 tvars) (fold Variable.declare_term ts ctxt);
    val instT = TVars.make (tvars ~~ map TFree tfrees);
    val vars' = map (apsnd (Term_Subst.instantiateT instT)) vars;
    val (frees, ctxt') =
      if null vars' then ([], ctxt1)
      else
        Variable.focus_params NONE
          (Logic.list_all (map (fn ((x, _), T) => (Name.clean x, T)) vars', Term.dummy_prop))
          (Variable.set_bound_focus true ctxt1)
        |>> #2 ||> Variable.restore_bound_focus ctxt1;
    val inst = (instT, Vars.make (vars' ~~ map Free frees));
    fun thaw_by inst =
      let val (revertT, revert) = Variable.import_inst_revert inst in
        (Term_Subst.instantiate_frees (revertT, revert),
         Thm.instantiate_frees
          (TFrees.map (K (Thm.ctyp_of ctxt)) revertT, Frees.map (K (Thm.cterm_of ctxt)) revert))
      end;
    val (thaw, thaw_thm) = thaw_by inst;
    fun raised k = map (apfst (apsnd (Integer.add k)));
  in
    {context = ctxt',
     fix = Term_Subst.instantiate inst,
     freeze = Thm.instantiate (certify ctxt' inst),
     thaw = thaw,
     thaw_thm = thaw_thm,
     thaw_above = fn k =>
       thaw_by
        (TVars.make (raised k tvars ~~ map TFree tfrees),
         Vars.make (raised k vars' ~~ map Free frees))}
  end;

val fix_schematics = fix_schematics_except ([], []);

(*ctxt, where it has fixed fewer type variables than from, with the number of from: a type
  variable fixed there later is named above those of from*)
fun fixed_types_as from ctxt =
  Fixed_Types.map (Integer.max (Fixed_Types.get from)) ctxt;

(*f in a context that fixes the schematic variables of the terms; it gets this fixing for
  theorems and for terms.  Its theorem comes back with these variables schematic again, so
  nothing that f does can rename them*)
fun fixing ctxt ts f =
  let val {context, fix, freeze, thaw_thm, ...} = fix_schematics ctxt ts
  in thaw_thm (f context freeze fix) end;

(*Subgoal.FOCUS_PREMS after fix_schematics_except has fixed what the focus would import, the
  type variables of the state and the variables of the premises of the subgoal, so that the
  focus invents no name for them*)
fun FOCUS_PREMS tac ctxt i st =
  if Thm.nprems_of st < i then Seq.empty
  else
    let
      val st' = Thm.transfer' ctxt st;
      val prop = Thm.full_prop_of st';
      val premises =
        Logic.strip_assums_hyp (Thm.prem_of (Raw_Simplifier.norm_hhf_protect ctxt st') i);
      val imported = Vars.build (fold Vars.add_vars premises);
    in
      if Vars.is_empty imported andalso not (Term.exists_type (Term.exists_subtype is_TVar) prop)
      then Subgoal.FOCUS_PREMS tac ctxt i st
      else
        let
          val kept = filter_out (Vars.defined imported) (Term.add_vars prop []);
          val {context, freeze, thaw_thm, ...} = fix_schematics_except ([], kept) ctxt [prop];
          (*the focus numbers the variables that tac leaves from the maxidx of its state*)
          val frozen = Thm.adjust_maxidx_thm (Thm.maxidx_of st') (freeze st');
        in Seq.map thaw_thm (Subgoal.FOCUS_PREMS tac context i frozen) end
    end;


(** the hidden field **)

val rhs_of = #2 o HOLogic.dest_eq o concl_of;

(*the u of concept u = H*)
val hidden_structure = #2 o dest_comb o lhs_of;

(*for an instance or a view with a qualifier u applied to its arguments: its theorem
  concept (c ?xs) = H, and the hidden field of u, which is H at u*)
fun hidden_field thy u =
  let
    fun at th =
      match_at thy hidden_structure u th
      |> Option.map (fn (env, th') => (th, instantiated env (rhs_of (Thm.prop_of th'))));
  in
    (case dest_head thy u of
      SOME (Instance_Head {concept_eq, ...}, _, _) => at (stored_in thy concept_eq)
    | SOME (View_Head {concept_eq, ...}, _, _) => at (stored_in thy concept_eq)
    | _ => NONE)
  end;

(*concept u = H from that theorem, H as hidden_field gives it modulo beta*)
fun hidden_at ctxt u = instantiate_at ctxt hidden_structure u;

(*concept t, when the hidden field of t is True: t an instance or a view with a qualifier,
  under views of major parents, which keep it.  The variables of t stay as they are: eqTrueE is
  instantiated, not resolved with; the hidden field is True modulo beta, as hidden_field reads
  it*)
fun concept_holds ctxt t =
  let
    val thy = Proof_Context.theory_of ctxt;
    val u = below_major_views thy t;
  in
    (case hidden_field thy u of
      SOME (th, \<^Const_>\<open>True\<close>) =>
        let
          val hidden =
            hidden_at ctxt u th
            |> Conv.fconv_rule
                (HOLogic.Trueprop_conv (Conv.arg_conv (Thm.beta_conversion true)));
          val concept_u = Thm.dest_arg1 (Thm.dest_arg (Thm.cprop_of hidden));
        in
          SOME
            (Thm.equal_elim
              (Thm.symmetric
                (Drule.arg_cong_rule \<^cterm>\<open>Trueprop\<close> (concept_below_views ctxt t)))
              (Thm.implies_elim (Thm.instantiate' [] [SOME concept_u] @{thm eqTrueE}) hidden))
        end
    | _ => NONE)
  end;

(*whether concept_holds gives concept t, by the theory alone*)
fun holds_by_hidden_field thy t =
  (case hidden_field thy (below_major_views thy t) of
    SOME (_, \<^Const_>\<open>True\<close>) => true
  | _ => false);


(** the selector Simpset **)

(*whether a context is one in which the package makes a form, or comes from one: a run of the
  selector Simpset, or closing_rewrite; for the procedures and handlers that such a
  simplification calls: a form must not depend on where it is made*)
val making_form_config =
  Config.declare_bool ("concept_making_form", \<^here>) (K false);

fun making_form ctxt = Config.get ctxt making_form_config;

(*the option concept_fact_trace, of the search for concept facts: declared here, for what this
  layer traces of its own work*)
val trace = Attrib.setup_config_bool \<^binding>\<open>concept_fact_trace\<close> (K false);

(*the simplifier steps that one unit of work of this package may take: a call of an entry of
  the selector Simpset, a comparison of two values.  A unit that needs more gives NONE from
  bounded, and under concept_fact_trace says so, with what it was simplifying; each unit says
  what it then gives.  Nested units count on the bounds around them too; where the option is
  the same for all of them a nested unit never gives NONE: the outermost unit stops.  In the key
  of the cache of searches (Concept_Search.option_values)*)
val selector_simp_step_limit =
  Attrib.setup_config_int \<^binding>\<open>concept_selector_simp_step_limit\<close> (K 150);

(*the goals that a search of concept_fact tells, counted as Simp_Steps counts simplifier steps:
  each on the counter of its call and on those around it; the one that a counter refuses raises
  STOP, which ends the search with what it has.  Declared here, so that the reasoner can tell
  whether a counter is open*)
exception STOP;
structure Goal_Count = Bounded_Count(exception EXCEEDED = STOP);

(*no counter of the package (Simp_Steps, Goal_Count) is open*)
fun outside_work ctxt =
  is_none (Simp_Steps.count ctxt) andalso is_none (Goal_Count.count ctxt);

(*a counter of the searches that a context would start: where one is put, no search is made;
  the counter goes up and Search_Needed is raised (for zone E, whether a making needs one).
  Declared here, so that the reasoner can tell whether one is put*)
exception Search_Needed;

structure Search_Counter = Proof_Data
(
  type T = int Unsynchronized.ref option;
  fun init _ = NONE;
);

fun with_search_counter counter = Search_Counter.put (SOME counter);

(*Whether a search inside another one (a search of a call that started earlier) has started
  under f: what f gives, and whether one has.  Such a search notes itself at its entrance
  (note_search), also where the cache of the searches gives its result; every searches_started
  around it hears of it.  Declared here, so that the reasoner can ask*)
structure Searches_Started = Proof_Data
(
  type T = bool Unsynchronized.ref list;
  fun init _ = [];
);

fun note_search ctxt = List.app (fn started => started := true) (Searches_Started.get ctxt);

fun searches_started f ctxt =
  let
    val started = Unsynchronized.ref false;
    val result = f (Searches_Started.map (cons started) ctxt);
  in (result, ! started) end;

(*the same, where f changes the context: the context it gives, with the notes around as they
  were*)
fun noting_searches f ctxt =
  searches_started f ctxt |>> Searches_Started.put (Searches_Started.get ctxt);

(*the context of the outermost search of a call: no searches_started around it hears of the
  searches inside it, which are not inside a search of a call that started earlier*)
val outside_searches = Searches_Started.put [];

(*ctxt, where a search notes itself as it would in from*)
fun searches_noted_as from = Searches_Started.put (Searches_Started.get from);

(*Whether the simplifier has called its prover under f: none where it has, whatever f then did;
  else what f gives or raises.  The prover is the subgoaler of the selector Simpset, which closes
  the conditions of a conditional rewrite rule, of a congruence rule, of the conditional result of
  a procedure.  Its first call under f is noted on every run around that has not returned
  (note_prover) and raises Prover_Called, which ends the run.  A run of f with no premise held
  is kept only where the prover was not called: held premises reach a run only through the
  prover, which closes conditions, through procedures other than the selector simprocs and
  through extended rules, whose condition solvers close conditions without it; held_if_needed
  refuses the last two beforehand.  Interrupts pass*)
exception Prover_Called;

structure Provers_Called = Proof_Data
(
  type T = {called: bool Unsynchronized.ref, active: bool Unsynchronized.ref} list;
  fun init _ = [];
);

fun note_prover ctxt =
  (case filter (! o #active) (Provers_Called.get ctxt) of
    [] => ()
  | runs => (List.app (fn {called, ...} => called := true) runs; raise Prover_Called));

fun unless_prover_called f ctxt =
  let
    val run = {called = Unsynchronized.ref false, active = Unsynchronized.ref true};
    val result = Exn.result f (Provers_Called.map (cons run) ctxt);
    val _ = #active run := false;
  in if ! (#called run) then NONE else SOME result end;

fun bounded simplifying f ctxt =
  let val n = Config.get ctxt selector_simp_step_limit in
    (case Simp_Steps.limited n f ctxt of
      NONE =>
        (if Config.get ctxt trace then
          tracing ("the selector Simpset stopped: it reached its bound of " ^
            string_of_int n ^ (if n = 1 then " simplifier step" else " simplifier steps") ^
            "\n  simplifying: " ^ Syntax.string_of_term ctxt (simplifying ()))
         else ();
         NONE)
    | result => result)
  end;

(*The simpset of a call: the one that the outermost call of simp came in with (noted at
  Concept.simp_entry), or that a search outside any simp starts from.  The first one noted
  stays: a simplification inside does not replace it.  Searches under simpsets that are not the
  same value share no record*)
structure Call_Simpset = Proof_Data
(
  type T = simpset option;
  fun init _ = NONE;
);

val call_simpset = Call_Simpset.get;

fun note_call_simpset ss = Call_Simpset.map (fn NONE => SOME ss | noted => noted);

(*the simpset that a context had where its contextual simpset was first kept
  (keep_contextual_simpset): where the selector Simpset is put on it, the simpset that this
  replaces; where the solver concept_fact assumes the premises of its subgoal, the simpset that
  simp has handed it; where Concept_Reasoner.give_premises holds the premises of a lemma, the
  simpset without the handler of simp*)
structure Replaced_Simpset = Proof_Data
(
  type T = simpset option;
  fun init _ = NONE;
);

val replaced_simpset = Replaced_Simpset.get;

(*the contextual simpset: the one kept first around the context (Replaced_Simpset), else the
  simpset of the context.  A search closes its conditions in it, and the lookup table simplifies
  a fact in it*)
fun contextual_simpset ctxt = the_default (Simplifier.simpset_of ctxt) (replaced_simpset ctxt);

(*the contextual simpset of ctxt stays the one that it is now, whatever simpset ctxt gets later*)
fun keep_contextual_simpset ctxt =
  Replaced_Simpset.map (fn NONE => SOME (Simplifier.simpset_of ctxt) | kept => kept) ctxt;

(*What a caller asks of one run of the selector Simpset.  values: that the run reads the values
  of all instances, or of these ones, by their constants: where a field does not unfold and where
  the user's simp does not use a source; only for runs whose result is not stored as a rule or a
  form.  all_concept_facts: that the run hands every concept fact that is a condition to the
  search, as every run hands concept t (is_concept_condition); for selector_simplify_fixed.
  requested: what a caller puts on the context that it hands to an entry; in_force: what
  put_selector_simpset makes of it for that run, where it is no longer requested, so that an
  entry started inside the run reads by the flags again and hands concept t alone;
  put_closing_simpset puts nothing in force*)
datatype value_request = All_Instances | Instances of string list;

type request = {values: value_request option, all_concept_facts: bool};

val empty_request: request = {values = NONE, all_concept_facts = false};

structure Request = Proof_Data
(
  type T = {requested: request, in_force: request};
  fun init _ = {requested = empty_request, in_force = empty_request};
);

fun map_requested f =
  Request.map (fn {requested, in_force} => {requested = f requested, in_force = in_force});

fun request_values values =
  map_requested (fn {all_concept_facts, ...} =>
    {values = SOME values, all_concept_facts = all_concept_facts});

val request_all_concept_facts =
  map_requested (fn {values, ...} => {values = values, all_concept_facts = true});

fun put_request_in_force ctxt =
  Request.put {requested = empty_request, in_force = #requested (Request.get ctxt)} ctxt;

val no_request = Request.put {requested = empty_request, in_force = empty_request};

(*whether the request in force covers the instance with the constant x*)
fun requested ctxt x =
  (case #values (#in_force (Request.get ctxt)) of
    NONE => false
  | SOME All_Instances => true
  | SOME (Instances xs) => member (op =) xs x);

(*where a left side of a simpset comes from: a rewrite rule, with or without premises; the
  selector simproc of the constant at its head; another procedure, with its name; a congruence
  rule, under which the simplifier assumes one side while it rewrites the other, or does not*)
datatype left_side_origin =
    Rule of {premises: bool}
  | Selector_Simproc
  | Procedure of string
  | Congruence of {assumes: bool};

(*a congruence rule f xs == f ys under which every argument is rewritten; one with the same term
  at an argument of both sides (the branches of if and case) leaves that argument as it is*)
fun rewrites_all_args cong =
  let val (lhs, rhs) = Logic.dest_equals (Thm.concl_of cong)
  in not (ListPair.exists (op aconv) (#2 (strip_comb lhs), #2 (strip_comb rhs))) end;

(*c part = value from the two sides of an equation c part x1 ... xn = r, the xs distinct variables
  that part does not have; none for an equation of another shape*)
fun value_of_equation (lhs, rhs) =
  (case Term.strip_comb lhs of
    (c as Const _, part :: xs) =>
      if forall is_Var xs andalso not (has_duplicates (op aconv) xs) andalso
        not (exists (fn x => Logic.occs (x, part)) xs)
      then SOME (c $ part, Envir.beta_eta_contract (fold_rev lambda xs rhs))
      else NONE
  | _ => NONE);

(*schematic variables of the names and types xs, named apart from the schematic variables of ts
  and from one another*)
fun vars_apart ts xs =
  map2 (fn x => fn (_, T) => Var ((x, 0), T))
    (Name.variant_list (map (#1 o #1) (fold Term.add_vars ts [])) (map #1 xs)) xs;

(*A value \<lambda>xs. b as b with a schematic variable in place of each x, the variables outermost
  first, named apart from the schematic variables of ts; with the constant at the head of b.
  None where b has no constant at its head*)
fun value_body ts v =
  let
    val (xs, b) = Term.strip_abs v;
    val bound = vars_apart ts xs;
    val body = Term.subst_bounds (rev bound, b);
  in
    (case Term.head_of body of
      Const (c, _) => SOME (c, (body, bound))
    | _ => NONE)
  end;

(*whether a subgoal is a condition that the solver concept_condition takes: a concept fact
  without schematic variables, concept t, or any where the run is asked so
  (request_all_concept_facts)*)
fun is_concept_condition ctxt goal =
  let val thy = Proof_Context.theory_of ctxt in
    (case dest_fact thy goal of
      SOME (C, _, _) =>
        (C = base_name thy orelse #all_concept_facts (#in_force (Request.get ctxt))) andalso
        not (Term.exists_subterm is_Var goal)
    | NONE => false)
  end;

(*the unsafe solvers of ctxt as generic_simp_tac tries them after its rewriting: from the last
  of their list*)
fun simp_solvers_tac ctxt =
  FIRST' (map (Simplifier.solver ctxt) (rev (#1 (Simplifier.solvers ctxt))));

(*The subgoaler of the selector Simpset and of normalize_base.  It notes each call
  (unless_prover_called); a condition that concept_condition takes (is_concept_condition) it closes
  by a premise of the simplifier that states it, else hands it to the solvers as written, as
  asm_simp_tac hands them a subgoal after its rewriting; every other condition it hands to HOL's
  subgoaler, asm_simp_tac*)
fun condition_subgoaler ctxt =
  (note_prover ctxt;
   SUBGOAL (fn (goal, i) =>
     if is_concept_condition ctxt goal
     then
       (SOLVED' (match_tac ctxt (Simplifier.prems_of ctxt)) ORELSE'
         simp_solvers_tac (Concept.simp_entry ctxt)) i
     else Simplifier.asm_simp_tac ctxt i));

(*only here is the selector Simpset put on a context: map_selector_simpset does it to change it,
  the entries to run it, each within a bound.  A procedure that the selector Simpset calls
  gets a context with the counters of the entry*)
local

(*A simpset with what the package asks of its left sides, made in one pass when first asked
  for.  heads: the constants at the head of a left side of its rewrite rules, simprocs and
  congruence rules, each with its type there, where the left side comes from, and the left side
  with its number of arguments; others: of each left side that is not that of a selector
  simproc, its constants with their types, by the constant at its head; procedure: whether some
  left side is that of a procedure other than a selector simproc; extended: whether the simpset
  has an extended cong rule, a relation simp or a condition solver (Simplifier.dest_extended,
  which dest_ss does not show); rules: the two sides of its rewrite rules, of those without
  premises and those whose only premise is concept _, by the constant at the head of the left
  side.  Permutative rules, whose two sides differ only in which variable stands where, are not
  among them: the simplifier applies them by the order of terms, and the estimates of
  concept_match.ML do not follow them; values: what value_of_equation makes of these, each with
  the body of its value and the variables in place of its abstractions (value_body), by the
  constant at the head of the body.
  None when some left side has no constant at its head.  own: the constants whose selector
  simprocs the package has added (map_selector_simpset_own): a simproc named as the constant
  at the head of its left side is the selector simproc of that constant only then*)
fun with_heads own ss =
  let
    fun heads () =
      let
        val {simps, simprocs, congprocs, congs, ...} = Simplifier.dest_ss ss;
        fun lhs th = #1 (Logic.dest_equals (Thm.concl_of th));
        (*a premise with a premise of its own, under ==> or =simp=>*)
        fun assumes cong =
          Thm.prems_of cong |> exists (fn prem =>
            not (null (Logic.strip_assums_hyp prem)) orelse
            (case Logic.strip_assums_concl prem of
              \<^Const_>\<open>simp_implies for _ _\<close> => true
            | _ => false));
        val lhss =
          map (fn (_, th) => (lhs th, Rule {premises = not (Thm.no_prems th)})) simps @
          maps (fn (name, lhss) => lhss |> map (fn t =>
            (t,
              (case Term.head_of t of
                Const (c, _) =>
                  if c = name andalso Symtab.defined own c then Selector_Simproc
                  else Procedure name
              | _ => Procedure name)))) simprocs @
          maps (fn (name, {lhss, ...}) => map (rpair (Procedure name)) lhss) congprocs @
          map (fn (_, th) => (lhs th, Congruence {assumes = assumes th})) congs;
        val consts =
          lhss |> map (fn (t, origin) =>
            (case Term.strip_comb t of
              (Const (c, T), args) => SOME (c, (T, origin, (t, length args)))
            | _ => NONE));
        fun is_concept \<^Const_>\<open>Trueprop for \<open>Const (c, _) $ _\<close>\<close> = c = concept_const
          | is_concept _ = false;
        val one_variable = Term.map_aterms (fn Var (_, T) => Var (("", 0), T) | a => a);
        val permutative = op aconv o apply2 (one_variable o Envir.eta_contract);
        val equations =
          map #2 simps
          |> filter (fn th => Thm.nprems_of th <= 1 andalso forall is_concept (Thm.prems_of th))
          |> map (Logic.dest_equals o Thm.concl_of) |> filter_out permutative;
      in
        if forall is_some consts then
          SOME
           {heads = Symtab.make_list (map the consts),
            others =
              Symtab.make_list (lhss |> map_filter (fn (_, Selector_Simproc) => NONE
                | (t, _) => SOME (dest_Const_name (Term.head_of t), Term.add_consts t []))),
            rules =
              Symtab.make_list
                (map (fn eq => (dest_Const_name (Term.head_of (#1 eq)), eq)) equations),
            values =
              Symtab.make_list (map_filter value_of_equation equations |> map_filter (fn (l, v) =>
                value_body [l, v] v |> Option.map (fn (c, body) => (c, (l, body))))),
            procedure = exists (fn (_, Procedure _) => true | _ => false) lhss,
            extended =
              let
                val {extended_congs, relation_simps, condition_solvers} =
                  Simplifier.dest_extended ss;
              in
                not (null extended_congs) orelse not (null relation_simps) orelse
                not (null condition_solvers)
              end}
        else NONE
      end;
  in (ss, own, Lazy.lazy heads) end;

(*the simpset for rewriting inside the package: the simpset of the theory loading this file
  without its rewrite rules, simprocs and loopers, with those of its congruence rules again
  under which every argument is rewritten, and with the solvers of HOL_basic_ss: those of the
  theory would prove conditions and facts of their own, as linear arithmetic does.  The
  selector simprocs are added to it.  Under these congruence rules the simplifier assumes one
  side while it rewrites the other, and what it assumes becomes rewrite rules there, as in
  simp.  Its subgoaler is condition_subgoaler.  Its
  rules are a fixed set of HOL's that take away UNIV, which values give, and the True and False
  this leaves (6.6 of CONCEPT_DESIGN_E_IMPORT.md).  The selector Simpset starts as this;
  concept_import_simp adds rules to it and deletes rules from it, the fixed ones included*)
val selector_simpset_init =
  let
    val ctxt = Context.the_local_context ();
    val congs =
      filter rewrites_all_args (map #2 (Simplifier.dest_congs (Simplifier.simpset_of ctxt)));
  in
    Simplifier.clear_simpset ctxt
    |> Simplifier.set_safe_solver Simpdata.safe_solver
    |> Simplifier.set_unsafe_solver Simpdata.unsafe_solver
    |> Simplifier.set_subgoaler condition_subgoaler
    |> fold Simplifier.add_eqcong congs
    |> Simplifier.add_simps
      @{thms UNIV_I subset_UNIV not_top_less ball_UNIV bex_UNIV UNIV_not_empty empty_not_UNIV
        simp_thms(6)[where x = UNIV]
        Int_UNIV_left Int_UNIV_right Un_UNIV_left Un_UNIV_right insert_UNIV
        UNIV_Times_UNIV Pow_UNIV vimage_UNIV
        UNIV_Plus_UNIV lists_UNIV converse_UNIV Union_UNIV atMost_UNIV_triv
        refl_on_top sym_on_top trans_on_top total_on_top
        simp_thms(7,8,11-17,19,21-24,29-32) if_True if_False
        simp_thms(35)[where P = True] simp_thms(35)[where P = False]
        simp_thms(36)[where P = True] simp_thms(36)[where P = False]
        ball_triv[where P = True] bex_triv[where P = False]}
    |> Simplifier.simpset_of
  end;

structure Selector_Simpset = Generic_Data
(
  type T =
    simpset * Symtab.set *
    {heads: (typ * left_side_origin * (term * int)) list Symtab.table,
     others: (string * typ) list list Symtab.table,
     rules: (term * term) list Symtab.table,
     values: (term * (term * term list)) list Symtab.table,
     procedure: bool, extended: bool}
      option lazy;
  val empty = with_heads Symtab.empty selector_simpset_init;
  fun merge (data as (ss1, own1, _), (ss2, own2, _)) =
    if pointer_eq (ss1, ss2) then data
    else with_heads (Symtab.merge (K true) (own1, own2)) (Simplifier.merge_ss (ss1, ss2));
);

fun selector_simpset_of ctxt = #1 (Selector_Simpset.get (Context.Proof ctxt));

(*the context having the selector Simpset as simpset, with the premises that a surrounding
  simplification has assumed (put_simpset alone drops them).  The simpset that it replaces is
  that of the simp call where none is noted (4.13 of the cache plan).  The request of the caller,
  or none, is in force.  The simplifier's loop detection skips a cycle ("skip"), whatever the
  caller's option says: equations of the user may rewrite in a cycle, which is left at its least
  term*)
fun put_selector_simpset ctxt =
  ctxt
  |> note_call_simpset (Simplifier.simpset_of ctxt)
  |> keep_contextual_simpset
  |> Simplifier.put_simpset (selector_simpset_of ctxt)
  |> Simplifier.add_prems (Simplifier.prems_of ctxt)
  |> Config.put making_form_config true
  |> Config.put Raw_Simplifier.simp_loop_detection "skip"
  |> put_request_in_force;

in

(*the same value (pointer_eq) for as long as no declaration changes it, also in the theory that
  merges two theories with the same value: what it has rewritten then stands*)
val selector_simpset_of = selector_simpset_of;

(*change the selector Simpset: f gets a context having it as simpset.  own: f adds the selector
  simproc of this constant, under the name of the constant*)
local
  fun change own f context =
    Selector_Simpset.map (fn (ss, names, _) =>
      with_heads (own names) (Simplifier.simpset_map (Context.proof_of context) f ss)) context;
in
  fun map_selector_simpset f = change I f;
  fun map_selector_simpset_own c f = change (Symtab.insert_set c) f;
end;

(*what the package asks of the left sides of the selector Simpset of a context (with_heads)*)
fun selector_heads_of context = Lazy.force (#3 (Selector_Simpset.get context));
val selector_heads = selector_heads_of o Context.Proof;

(*a term rewritten at its head by a rule of the selector Simpset, the first that matches of the
  rules of with_heads, the premise concept _ taken to hold: on terms, without the simplifier*)
fun rewrite_by_rule ctxt =
  (case selector_heads ctxt of
    NONE => K NONE
  | SOME {rules, ...} =>
      let
        val thy = Proof_Context.theory_of ctxt;
        val arity = length o #2 o Term.strip_comb;
        fun rewrite t (eq as (lhs, _)) =
          if arity lhs = arity t then Option.map #1 (Pattern.match_rew thy t eq) else NONE;
      in
        fn t =>
          (case Term.head_of t of
            Const (c, _) => get_first (rewrite t) (Symtab.lookup_list rules c)
          | _ => NONE)
      end);

(*whether some left side of the selector Simpset is that of a procedure other than the selector
  simprocs; true where some left side has no constant at its head*)
fun selector_has_procedure ctxt =
  (case selector_heads ctxt of SOME {procedure, ...} => procedure | NONE => true);

(*whether the selector Simpset has an extended cong rule, a relation simp or a condition solver;
  true where some left side has no constant at its head*)
fun selector_has_extended_rule ctxt =
  (case selector_heads ctxt of SOME {extended, ...} => extended | NONE => true);

(*f held ctxt: a run of the selector Simpset, with premises held as true or not.  Held premises
  reach the selector Simpset only through its prover, through procedures other than the selector
  simprocs and through extended rules (unless_prover_called).  Where neither of the last two is
  in the selector Simpset, no counter of the package is open and no Search_Counter is put, f
  runs with nothing held, and that run is kept where it did not call the prover.  Else, and
  where it did, whatever it then gave or raised, f runs with the premises held.  Under those
  counters the count must be that of the held run: holding the premises is work they count,
  steps of the selector Simpset on the premises and searches started where they enter the
  lookup table.  An exception raised before any call passes: the held run would take the same
  steps and raise it too*)
fun held_if_needed f ctxt =
  if not (outside_work ctxt) orelse is_some (Search_Counter.get ctxt) orelse
    selector_has_procedure ctxt orelse selector_has_extended_rule ctxt
  then f true ctxt
  else
    (case unless_prover_called (f false) ctxt of
      SOME result => Exn.release result
    | NONE => f true ctxt);

(*th, which has no schematic variables, by conversions at its premises in turn and then at its
  conclusion, as Simplifier.asm_lr_simplify goes: premise ctxt' converts a premise, conclusion
  ctxt' the conclusion.  A premise so converted is assumed (Thm.assume_hyps) and discharged
  again: it stays a premise.  A conversion runs in ctxt, the premises before it assumed, and,
  where that run called the prover (held_if_needed), again where they are held: in holding (),
  where hold prem has held each of them, in their order, made where a run first needs it, so
  that each premise is held once; ready, with the theorems that hold has given, appended in
  their order, makes that context ready for a run*)
fun premises_in_turn {hold, ready, premise, conclusion} holding ctxt th =
  let
    fun parts first holding ctxt' th1 =
      let
        fun convert conv held ctxt'' =
          Conv.fconv_rule (conv (if held then uncurry ready (Lazy.force holding) else ctxt'')) th1;
        fun form conv =
          if first then convert conv false ctxt' else held_if_needed (convert conv) ctxt';
      in
        if Thm.no_prems th1 then form conclusion
        else
          let
            val th2 = form (fn ctxt'' => Conv.implies_conv (premise ctxt'') Conv.all_conv);
            val prem = Thm.cprem_of th2 1;
            val (prem_th, ctxt1) = Thm.assume_hyps prem ctxt';
            val holding1 =
              Lazy.lazy (fn () =>
                let val (ths, ctxt'') = Lazy.force holding
                in hold prem ctxt'' |>> append ths end);
          in
            parts false holding1 ctxt1 (Thm.implies_elim th2 prem_th)
            |> Thm.implies_intr prem
          end
      end;
  in parts true (Lazy.lazy (fn () => ([], holding ()))) ctxt th end;

(*the step of meta_true_conv at the head of a term: an implication has the premise True, or the
  conclusion True, or the premise False and a Trueprop at the end of the chain; or a \<And> binds a
  variable that does not occur*)
fun meta_true_step \<^Const_>\<open>Pure.imp for A B\<close> =
      if A aconv \<^prop>\<open>True\<close> then SOME B
      else if B aconv \<^prop>\<open>True\<close> orelse
        A aconv \<^prop>\<open>False\<close> andalso HOLogic.is_Trueprop (Logic.strip_imp_concl B)
      then SOME \<^prop>\<open>True\<close>
      else NONE
  | meta_true_step \<^Const_>\<open>Pure.all _ for \<open>Abs (_, _, b)\<close>\<close> =
      if Term.is_dependent b then NONE else SOME (Term.incr_boundvars ~1 b)
  | meta_true_step _ = NONE;

(*whether meta_true_conv changes t, a test that costs little*)
val has_meta_true_redex = Term.exists_subterm (is_some o meta_true_step);

(*what meta_true_conv makes of t, on terms*)
fun meta_true_term thy t =
  if has_meta_true_redex t then Pattern.rewrite_term thy [] [meta_true_step] t else t;

(*ct with a premise True dropped, an implication whose conclusion is True, or whose premise is
  False and whose chain of premises ends in a Trueprop, made True, and a \<And> over a variable
  that does not occur dropped, everywhere in ct, premises included: rules of HOL.thy and Pure,
  bottom up, as conversions, so no simplifier step is counted.  ct \<equiv> ct at once where none
  applies (has_meta_true_redex)*)
local
  (*False \<Longrightarrow> P1 \<Longrightarrow> \<dots> \<Longrightarrow> C, C a Trueprop: True, the premise False swapped to the last place
    first, as HOL's simproc eliminate_false_implies does*)
  fun false_premise ct =
    (case Thm.term_of ct of
      \<^Const_>\<open>Pure.imp for _ \<open>\<^Const_>\<open>Pure.imp for _ _\<close>\<close>\<close> =>
        (Conv.rewr_conv @{thm implies_False_swap} then_conv Conv.arg_conv false_premise then_conv
          Conv.rewr_conv @{thm implies_True_equals}) ct
    | _ => Conv.rewr_conv @{thm False_implies_equals} ct);
  val rules = @{thms True_implies_equals implies_True_equals triv_forall_equality};
in
  fun meta_true_conv ctxt ct =
    if has_meta_true_redex (Thm.term_of ct) then
      Conv.bottom_conv (K (Conv.try_conv (Conv.rewrs_conv rules else_conv false_premise))) ctxt ct
    else Conv.all_conv ct;
end;

(*whether the constant d at type U is among consts, at an instance of U*)
fun within thy consts (d, U) =
  consts |> exists (fn (d', T) => d = d' andalso Sign.typ_instance thy (T, U));

(*Whether some entry of the selector Simpset other than the selector simprocs (a rewrite rule,
  another procedure, a congruence rule) has a left side all of whose constants are among
  consts, each at an instance of its type in that left side: only such an entry can rewrite a
  term made of these constants.  True where some left side has no constant at its head.  The
  left sides of the other entries are kept apart when the heads are made, by the constant at
  their head, which such a left side has among consts: only those of the constants of consts
  are gone through, and never the selector simprocs, one for every selector and view*)
fun other_rule_within ctxt consts =
  (case selector_heads ctxt of
    NONE => true
  | SOME {others, ...} =>
      let val thy = Proof_Context.theory_of ctxt in
        distinct (op =) (map #1 consts) |> exists (fn c =>
          Symtab.lookup_list others c |> exists (forall (within thy consts)))
      end);

(*whether the entries that rewrite a term may change t, modulo beta and eta,
  read off the ordinary rewrite rules, simprocs, congprocs and congruence rules of the
  selector Simpset (with_heads): false where each of their left sides has a
  constant at its head, no constant of t is the head of a selector simproc at an
  instance of its type there, and no other left side has all its constants in t
  (other_rule_within).  The extended congruence rules and the rules of relations
  are not read: a term that only they rewrite counts as not rewritable*)
fun may_rewrite ctxt t =
  (case selector_heads ctxt of
    SOME {heads, ...} =>
      let
        val thy = Proof_Context.theory_of ctxt;
        val consts = Term.add_consts t [];
      in
        consts |> exists (fn (c, T) =>
          Symtab.lookup_list heads c |> exists (fn (U, origin, _) =>
            origin = Selector_Simproc andalso Sign.typ_instance thy (T, U))) orelse
        other_rule_within ctxt consts
      end
  | NONE => true);

(*ct rewritten by the selector Simpset; none where the steps do not suffice*)
fun selector_rewrite ctxt ct =
  bounded (fn () => Thm.term_of ct)
    (fn ctxt' => Simplifier.rewrite (put_selector_simpset ctxt') ct) ctxt;

(*the same, ct unchanged where the steps do not suffice*)
fun selector_conv ctxt ct = the_default (Thm.reflexive ct) (selector_rewrite ctxt ct);

(*a proposition rewritten by the selector Simpset, its premises too: selector_conv leaves the
  premises of a proposition as they are.  No premise is assumed while the rest is rewritten;
  ct unchanged where the steps do not suffice*)
fun selector_full_conv ctxt ct =
  the_default (Thm.reflexive ct)
    (bounded (fn () => Thm.term_of ct)
      (fn ctxt' => Simplifier.full_rewrite (put_selector_simpset ctxt') ct) ctxt);

(*subgoal i simplified by the selector Simpset with the rules, which are added for this call
  only; its premises are assumed, as in asm_full_simp_tac.  The rules rewrite the subgoal, not
  a condition that the subgoaler hands to the solvers as written (selector_simpset_init).  The
  subgoal stays as it is where the steps do not suffice*)
fun selector_simp_tac ctxt rules i st =
  (case
    bounded (fn () => Logic.get_goal (Thm.prop_of st) i) (fn ctxt' =>
      SINGLE (asm_full_simp_tac (Simplifier.add_simps rules (put_selector_simpset ctxt')) i)
        st) ctxt of
    SOME (SOME st') => Seq.single st'
  | SOME NONE => Seq.empty
  | NONE => Seq.single st);

(*a theorem simplified by the selector Simpset, as in asm_lr_simplify: each premise is
  rewritten, then assumed for what follows it.  What is assumed makes no rewrite rule: it only
  enters the premises, where it solves the conditions of the equations; the mksimps handlers
  still take it apart.  None where the steps do not suffice*)
fun selector_simplify ctxt th =
  bounded (fn () => Thm.prop_of th) (fn ctxt' =>
    Simplifier.asm_lr_simplify
      (put_selector_simpset ctxt'
        |> Simplifier.set_mksimps_context (fn prem => fn ctxt'' =>
            ([], Simplifier.add_prems [prem] ctxt''))) th) ctxt;

(*The pieces of the writing of a copy of a rule (Concept_Import.make_copy) and of a template
  instance (Concept_Fact.post_processing).  th by selector_simplify, silently and handing every
  concept fact that is a condition to the search, its schematic variables fixed meanwhile, so
  that it cannot rename them; th itself where the steps do not suffice*)
fun selector_simplify_fixed ctxt th =
  fixing ctxt [Thm.prop_of th] (fn ctxt' => fn freeze => fn _ =>
    let
      val frozen = freeze th;
      val pass = Context_Position.set_visible false ctxt' |> request_all_concept_facts;
    in the_default frozen (selector_simplify pass frozen) end);

(*True taken out of the inside of each premise of th, not out of the chain of the premises; then
  the premises that are True removed by TrueI: the theorem and their positions, from 0; th itself
  at once where none applies (has_meta_true_redex)*)
fun prune_true_premises ctxt th =
  if not (has_meta_true_redex (Thm.prop_of th)) then (th, [])
  else
    let
      val trued = Conv.fconv_rule (Conv.prems_conv ~1 (meta_true_conv ctxt)) th;
      val true_at =
        map_index I (Thm.prems_of trued)
        |> map_filter (fn (k, prem) => if prem aconv \<^prop>\<open>True\<close> then SOME k else NONE);
    in (fold_rev (fn k => fn th' => @{thm TrueI} RSN (k + 1, th')) true_at trued, true_at) end;

(*the terms written by selector_simplify_fixed under the premises, as the arguments of a copy
  are (design E 4.6)*)
fun selector_simplify_terms _ _ [] = []
  | selector_simplify_terms ctxt prems ts =
      Conjunction.intr_balanced (map (Drule.mk_term o Thm.cterm_of ctxt) ts)
      |> fold_rev Thm.implies_intr prems
      |> selector_simplify_fixed ctxt
      |> Thm.concl_of |> Logic.dest_conjunction_balanced (length ts)
      |> map Logic.dest_term;

(*the rewrite rules that the simplifier makes of a theorem for the selector Simpset, each with its
  left side: a theorem P that is no equation gives the rule P == True*)
fun selector_rewrite_rules ctxt th =
  Simplifier.mk_rrules (put_selector_simpset ctxt) (Thm.transfer' ctxt th)
  |> map (fn {elhs, thm, ...} => (Thm.term_of elhs, Thm.transfer' ctxt thm));

end;


(** the simpset that closes conditions **)

(*a simpset at simp depth 0*)
datatype closing_simpset = Closing_Simpset of simpset;

(*ss at simp depth 0*)
fun closing_simpset ctxt ss =
  Closing_Simpset (Simplifier.simpset_map ctxt Simplifier.reset_simp_depth ss);

(*the simplifier steps of one closing of a condition, where the package bounds them: the bound
  of the closings of its call sites, and that of closing_rewrite.  In the key of the cache of
  searches (Concept_Search.option_values)*)
val condition_solver_step_limit =
  Attrib.setup_config_int \<^binding>\<open>concept_fact_condition_solver_step_limit\<close>
    (K 400);

(*ctxt with the closing simpset: where the conditions of rules are closed.  Whether a form is
  being made stays as ctxt has it; no request is in force.  The loop detection skips a cycle, as
  in put_selector_simpset*)
fun put_closing_simpset (Closing_Simpset ss) ctxt =
  Simplifier.put_simpset ss ctxt
  |> Config.put Raw_Simplifier.simp_loop_detection "skip"
  |> no_request;

(*ct rewritten once as in asm_lr_rewrite by the closing simpset, with the premises of ctxt that it
  lacks, in beta-eta normal form, on a context in which a form is made; none where the
  simplifier steps of concept_fact_condition_solver_step_limit do not suffice.  The steps count
  on that bound alone, on no enclosing counter*)
fun closing_rewrite ctxt closing ct =
  let
    val ctxt1 = put_closing_simpset closing ctxt |> Config.put making_form_config true;
    val ctxt2 =
      ctxt1
      |> Simplifier.add_prems
          (subtract Thm.eq_thm_prop (Simplifier.prems_of ctxt1) (Simplifier.prems_of ctxt));
  in
    Simp_Steps.limited_alone (Config.get ctxt condition_solver_step_limit)
      (fn ctxt3 => (Simplifier.asm_lr_rewrite ctxt3 then_conv Drule.beta_eta_conversion) ct)
      ctxt2
  end;


(** two terms converted to one **)

(*both terms converted*)
fun convert_both conv ctxt = apply2 (conv o Thm.cterm_of ctxt);

(*l: t == w and r: u == w joined to t == u*)
fun join_converted (l, r) =
  if Thm.rhs_of l aconvc Thm.rhs_of r then SOME (Thm.transitive l (Thm.symmetric r)) else NONE;


(** the cache of the equations **)

(*What the selectors read of structures, by their left sides: a selector applied to the skeleton
  of a structure, with standard type variables (standard_tvars).  For a left side, the equation
  of its value; or that it has no value in a theory.  Either holds in every theory that has the
  theory where it was found: what gives a value is there with the constants of the left side.
  An entry is kept until the next garbage collection, as with Synchronized.cache_eval
  {persistent = false}; the count is of the entries stored since the dead ones were last
  removed.*)
datatype cached = Value of thm | No_Value of Context.theory_id;

fun cached_theory (Value th) = Thm.theory_id th
  | cached_theory (No_Value id) = id;

val cache =
  Synchronized.var "Concept_Type.cache"
    (0, Termtab.empty: cached Unsynchronized.weak_ref Termtab.table);

fun add_tycos (Type (c, Ts)) = insert (op =) c #> fold add_tycos Ts
  | add_tycos _ = I;

(*the finished ancestor theory that has every constant and type constructor of t, in which t
  certifies and its constants have well-sorted types, if any: what is proved there serves all
  theories that import it*)
fun home thy t =
  let
    val names =
      map (Name_Space.theory_name {long = true} (Sign.const_space thy))
        (Term.add_const_names t []) @
      map (Name_Space.theory_name {long = true} (Sign.type_space thy))
        (Term.fold_types add_tycos t [])
      |> distinct (op =);
    val thys = map (try (Context.get_theory {long = true} thy)) names;
    (*a class or an arity of the types of t may be younger than the theory: certification finds
      a class the theory lacks, the instance test a sort that a type does not have there*)
    fun well_sorted thy' =
      can (Sign.certify_term thy') t andalso
      Term.fold_aterms (fn Const (c, T) => (fn ok =>
          ok andalso Sign.typ_instance thy' (T, Sign.the_const_type thy' c))
        | _ => I) t true;
  in
    if null thys orelse exists is_none thys then NONE
    else
      let val thys' = map the thys in
        find_first (fn thy' => forall (fn thy'' => Context.subthy (thy'', thy')) thys') thys'
        |> Option.mapPartial (Option.filter well_sorted)
      end
  end;

(*a structure with its instance and view constants kept and every other term in it replaced by
  a schematic variable of its own, numbered from i on; with the next number*)
fun skeleton thy w i =
  (case dest_head thy w of
    SOME (_, _, args) => fold_map (skeleton thy) args i |>> curry list_comb (Term.head_of w)
  | NONE => (Var (("x", i), fastype_of w), i + 1));

(*t with standard type variables: each type variable, fixed or schematic, replaced by a schematic
  one of its sort, named by the order of first occurrence as Logic.unconstrainT names them.  Terms
  that differ only in the names of their type variables give the same term*)
fun standard_tvars t =
  let val {typ_operation, ...} = Logic.unconstrain_context [] (Types.build (Types.add_atyps t))
  in Term.map_types (typ_operation {strip_sorts = false}) t end;

(*The value of a selector on a structure, t being the selector applied to the structure, which
  has no loose bound variables: the equation of the skeleton of the structure, with standard type
  variables, not transferred to thy; none where the selector reads nothing of that skeleton.
  What is stored answers, when the theory has the theory of that; else the equation is made in
  the home of the skeleton, or in the theory where the skeleton has no home, and it, or that
  there is none, is stored unless what is stored serves the theories that the new entry serves.
  It is made by value_equation, in a context of a theory alone: such a context has none of the
  counters around the call, so that the bounds around count the same whether the equation was
  stored or not.  value_equation takes no simplifier step and starts no search.  A way of making
  it that takes steps which the bounds around are to limit, or that can start a search, which
  could ask for the same key again, needs more: the steps kept with the equation and charged
  where it is found stored, and the keys that are being made*)
fun skeleton_value thy t =
  let
    val thy_id = Context.theory_id thy;
    val (f, w) = Term.dest_comb t;
    val (w', _) = skeleton thy w 0;
    val key = standard_tvars (f $ w');
    fun peek tab = Option.mapPartial Unsynchronized.weak_peek (Termtab.lookup tab key);
    fun serves c id = Context.subthy_id (cached_theory c, id);
    fun kept c (n, tab) =
      let
        val tab' =
          if (case peek tab of SOME c' => serves c' (cached_theory c) | NONE => false) then tab
          else Termtab.update (key, Unsynchronized.weak_ref c) tab;
        fun live (entry as (_, r)) = Unsynchronized.weak_active r ? Termtab.update entry;
      in if n < 255 then (n + 1, tab') else (0, Termtab.fold live tab' Termtab.empty) end;
    fun made () =
      let
        val thy' = the_default thy (home thy key);
        val ctxt' = Proof_Context.init_global thy';
        val value = value_equation ctxt' (Thm.cterm_of ctxt' key);
        val c =
          (case value of
            SOME th => Value (Thm.trim_context th)
          | NONE => No_Value (Context.theory_id thy'));
      in Synchronized.change cache (kept c); value end;
  in
    if is_Var w' then NONE
    else
      (case
        peek (#2 (Synchronized.value cache))
        |> Option.mapPartial (Option.filter (fn c => serves c thy_id))
       of
        SOME (Value th) => SOME th
      | SOME (No_Value _) => NONE
      | NONE => made ())
  end;

(*that of skeleton_value at ct*)
fun value_at thy ct =
  skeleton_value thy (Thm.term_of ct)
  |> Option.map (fn th => Conv.rewr_conv (Thm.transfer thy th) ct);

(*the name x.f of field j of an instance; none for a field without one (named_fields)*)
fun field_fact_name thy ({name, concept, named, ...}: instance_entry) j =
  if nth named j then SOME (Long_Name.append name (implode_path (field_path thy concept j)))
  else NONE;

(*The instance whose field a selector on a structure reads, as the reading walks: below the views
  of major parents, and through the slot of a view with a qualifier that holds a field, a slot
  that a header maps included.  The instance, the instance term, the number of the field, and the
  function that puts a term in place of the instance term in t; none where the walk meets a slot
  to which a header gives a value, or a term that is neither an instance on all its parameters
  nor a view on one structure*)
fun instance_field thy t =
  let
    fun walk k w around =
      (case dest_head thy w of
        SOME (Instance_Head inst, _, _) => SOME (inst, w, k, around)
      | SOME (Major_Head _, _, [s]) => walk k s (around o curry (op $) (Term.head_of w))
      | SOME (View_Head {slots, ...}, _, [s]) =>
          (case nth slots k of
            Field_Slot j => walk j s (around o curry (op $) (Term.head_of w))
          | Given _ => NONE)
      | _ => NONE);
  in
    (case t of
      (f as Const (c, _)) $ w =>
        (case get_kind thy c of
          SOME (Field_Sel k) => walk k w (curry (op $) f)
        | _ => NONE)
    | _ => NONE)
  end;

(*the member of its family that an instance continues, at the instance term x*)
fun member_term thy (inst as {sources, ...}: instance_entry) x =
  sources |> get_first (fn {origin = From_Member, term, ...} =>
      SOME (instance_term thy inst (fastype_of (Term.head_of x)) (snd (strip_comb x)) term)
    | _ => NONE);

(*where stored_value takes the value of field j of an instance: the instance's own, where the
  field unfolds or the request in force covers the instance (requested); else a header's mapping
  first, then the member's, where the instance takes the field over from the member it continues,
  having no value of its own, or the mapping only*)
datatype field_reading = Own_Value | Member_Value | Mapping_Only;

fun field_reading requested ({unfolds, value_positions, sources, ...}: instance_entry) j =
  if nth unfolds j orelse requested then Own_Value
  else if
    is_none (nth value_positions j) andalso
    exists (fn {origin = From_Member, ...} => true | _ => false) sources
  then Member_Value
  else Mapping_Only;

(*The value of a selector on a structure, ct being the selector applied to the structure: that of
  skeleton_value, at ct, where the selector reads a field of an instance x whose own value is
  taken (field_reading).  Else what the reading gives with a variable in place of x, which only a
  header's mapping answers; else, for a field that x takes over from the member it continues, that
  field read on the member*)
fun stored_value ctxt ct =
  let
    val thy = Proof_Context.theory_of ctxt;
    val t = Thm.term_of ct;
  in
    (case instance_field thy t of
      SOME (inst as {name, ...}, x, j, around) =>
        (case field_reading (requested ctxt name) inst j of
          Own_Value => value_at thy ct
        | reading =>
            (case
              skeleton_value thy (around (Var (("x", Term.maxidx_of_term t + 1), fastype_of x)))
              |> Option.map (fn th => Conv.rewr_conv (Thm.transfer thy th) ct)
             of
              NONE =>
                if reading = Mapping_Only then NONE
                else
                  member_term thy inst x |> Option.mapPartial (fn m =>
                    let
                      val on_m = Thm.cterm_of ctxt (read_field thy (concept_of_structure thy m) j m)
                    in
                      (case (value_at thy ct, value_at thy on_m) of
                        (SOME l, SOME r) => join_converted (l, r)
                      | _ => NONE)
                    end)
            | value => value))
    | NONE => value_at thy ct)
  end;

(*Whether stored_value gives a value to t, a field f w read on an instance, where no request is
  in force, by the theory alone (the test of normalized_rules): it takes the instance's own value
  or the member's.  The branch of a header's mapping is a concept equation, which on_view finds*)
fun switched_field thy t =
  (case instance_field thy t of
    SOME (inst, _, j, _) => field_reading false inst j <> Mapping_Only
  | NONE => false);

(*t is a selector that reads a field of an instance that does not unfold*)
fun reads_folded_field thy t =
  (case instance_field thy t of
    SOME ({unfolds, ...}, _, j, _) => not (nth unfolds j)
  | NONE => false);

(*the case constant of a datatype with one constructor: the constructor and the case theorem,
  both of the registration of the datatype that has this case constant*)
fun single_case ctxt c =
  (case Case_Translation.lookup_by_case ctxt c of
    SOME (_, [ctr]) =>
      (case Ctr_Sugar.ctr_sugar_of ctxt (dest_Type_name (body_type (fastype_of ctr))) of
        SOME {casex = Const (c', _), ctrs = [ctr'], case_thms = [th], ...} =>
          if c' = c then SOME (ctr', th) else NONE
      | _ => NONE)
  | _ => NONE);

(*what the head of a term is on the walk of a value at its arguments*)
datatype head_class =
  Beta of term * term * term list
    (*an abstraction applied to an argument: its body, the argument and the further arguments*)
| Step of thm list * term * term list * term list
    (*the case constant of a datatype with one constructor, applied to F and to an explicit
      value of the datatype, or a let of such a value whose function is that constant applied
      to F alone: the equations of the step, F, the components of the value and the further
      arguments*)
| Stuck  (*such a case or let at a subterm of one of the arguments*)
| Stop;  (*anything else*)

(*the head of t on the walk of a value at the arguments args*)
fun classify ctxt args t =
  let
    (*the components of u where it is ctr applied to all its arguments*)
    fun explicit ctr u =
      (case strip_comb u of
        (Const (c, _), xs) =>
          if c = dest_Const_name ctr andalso length xs = length (binder_types (fastype_of ctr))
          then SOME xs else NONE
      | _ => NONE);
    fun part u = exists (fn a => Logic.occs (u, a)) args;
    fun case_at eqs c F s rest =
      (case single_case ctxt c of
        SOME (ctr, th) =>
          (case explicit ctr s of
            SOME xs => Step (eqs @ [th], F, xs, rest)
          | NONE => if part s then Stuck else Stop)
      | NONE => Stop);
  in
    (case strip_comb t of
      (Abs (_, _, b), a :: rest) => Beta (b, a, rest)
    | (Const (\<^const_name>\<open>Let\<close>, _), s :: (Const (c, _) $ F) :: rest) =>
        case_at [@{thm Let_def}] c F s rest
    | (Const (c, _), F :: s :: rest) => case_at [] c F s rest
    | _ => Stop)
  end;

(*the number of arguments that the field of the selector c takes after the structure*)
fun field_arity thy c = length (binder_types (range_type (Sign.the_const_type thy c)));

(*a value of a field that takes n arguments begins with a pattern: at n distinct free
  variables, the walk of its head by the steps of reduce ends stuck.  begins_with_pattern ctxt
  n v holds iff reduce at n distinct free variables gives none, because both walk the same terms
  and ask the same classifier*)
fun begins_with_pattern ctxt n v =
  let
    val (frees, t) = Term.strip_abs_eta n v;
    val args = map Free frees;
    fun walk u =
      (case classify ctxt args u of
        Beta (b, a, rest) => walk (list_comb (subst_bound (a, b), rest))
      | Step (_, F, xs, rest) => walk (list_comb (Envir.beta_norm (list_comb (F, xs)), rest))
      | Stuck => true
      | Stop => false);
  in walk t end;

(*ct reduced at its head by the steps that classify finds there, for as long as it finds one;
  none where the head is stuck at a part of args*)
fun reduce ctxt args ct =
  let
    fun loop th =
      let
        val t = Thm.term_of (Thm.rhs_of th);
        (*the head with its first arguments, the last k left aside*)
        fun step k cv = loop (Thm.transitive th (funpow k Conv.fun_conv cv (Thm.rhs_of th)));
      in
        (case classify ctxt args t of
          Beta (_, _, rest) => step (length rest) (Thm.beta_conversion false)
        | Step (eqs, _, _, rest) =>
            step (length rest) (Conv.every_conv (map (Conv.rewr_conv o Simpdata.mk_eq) eqs))
        | Stuck => NONE
        | Stop => SOME th)
      end;
  in loop (Thm.reflexive ct) end;

(*where two values of a field are compared, the selectors also give a value that begins with a
  pattern*)
val pattern_values = Config.declare_bool ("concept_pattern_values", \<^here>) (K false);

(*the value of a selector on a structure, ct being the selector applied to it; none for a value
  that begins with a pattern*)
fun select ctxt ct =
  let
    val thy = Proof_Context.theory_of ctxt;
    val n = field_arity thy (dest_Const_name (Term.head_of (Thm.term_of ct)));
  in
    stored_value ctxt ct |> Option.mapPartial (fn th =>
      if Config.get ctxt pattern_values orelse
        not (begins_with_pattern ctxt n (Thm.term_of (Thm.rhs_of th)))
      then SOME th else NONE)
  end;

(*t with every field of a structure in it read by sel, which gives the value of a selector on a
  structure as select does, the values read in turn, until nothing is left to read: on terms,
  without the simplifier and without a search*)
fun read_by ctxt sel =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun value (t as Const (c, _) $ _) =
          (case get_kind thy c of
            SOME (Field_Sel _) => sel (Thm.cterm_of ctxt t) |> Option.map (Thm.term_of o Thm.rhs_of)
          | _ => NONE)
      | value _ = NONE;
  in Pattern.rewrite_term thy [] [value] end;

(*that of read_by with select*)
fun read_values ctxt = read_by ctxt (select ctxt);

(*v, as read_values reads it, read on to the end, also under a binder, where select leaves a field
  of an instance that does not unfold: by the value of that field.  The value; unfolds: whether no
  such field was read; equations: the names x.f of those fields, in the order met, without the
  fields that have none (named_fields)*)
fun read_unfolding ctxt v =
  let
    val thy = Proof_Context.theory_of ctxt;
    val all = put_request_in_force (request_values All_Instances ctxt);
    val read = Unsynchronized.ref [];
    fun sel ct =
      (case select ctxt ct of
        NONE =>
          let val u = Thm.term_of ct in
            if reads_folded_field thy u
            then select all ct |> Option.map (tap (fn _ => Unsynchronized.change read (cons u)))
            else NONE
          end
      | th => th);
    val v' = read_by ctxt sel v;
    val fields = rev (! read);
    fun name u = Option.mapPartial (fn (inst, _, j, _) => field_fact_name thy inst j)
      (instance_field thy u);
  in (v', {unfolds = null fields, equations = distinct (op =) (map_filter name fields)}) end;

(*a value of a field as it is compared with another: rewritten by the selector Simpset with the
  values of all instances, under what ctxt assumes, then once more with the values that begin
  with a pattern, so that values the selector Simpset makes equal stay equal; beta-eta normal.
  It runs where no table of searches is open: concept_pattern_values is not in their key*)
fun value_conv ctxt =
  let val ctxt' = request_values All_Instances ctxt in
    selector_conv ctxt' then_conv
    selector_conv (Config.put pattern_values true ctxt') then_conv
    Drule.beta_eta_conversion
  end;

(*two values t and u of a field compared: the same, as they stand or so rewritten, with
  t == u; different, with t == t' and u == u' for what they are rewritten to; or not told
  apart, where the steps do not suffice*)
datatype comparison = Agree of thm | Differ of thm * thm | Undecided;

fun compare_values ctxt t u =
  if t aconv u then Agree (Thm.reflexive (Thm.cterm_of ctxt t))
  else
    (case
      bounded (fn () => HOLogic.mk_eq (t, u))
        (fn ctxt' => convert_both (value_conv ctxt') ctxt' (t, u)) ctxt of
      SOME sides =>
        (case join_converted sides of
          SOME th => Agree th
        | NONE => Differ sides)
    | NONE => Undecided);

(*a selector on a structure and the arguments of its field, where the value on the structure
  begins with a pattern: that value at the arguments, reduced at its head; none where the head
  is stuck at a part of the arguments*)
fun select_applied ctxt ct =
  let
    val (f, w :: args) = Drule.strip_comb ct;
    val n = field_arity (Proof_Context.theory_of ctxt) (dest_Const_name (Thm.term_of f));
    val applied = fold (fn a => fn th => Drule.fun_cong_rule th a) args;
  in
    if length args <> n then NONE
    else
      stored_value ctxt (Thm.apply f w) |> Option.mapPartial (fn th =>
        if begins_with_pattern ctxt n (Thm.term_of (Thm.rhs_of th)) then
          let val th' = applied th in
            reduce ctxt (map Thm.term_of args) (Thm.rhs_of th')
            |> Option.map (Thm.transitive th')
          end
        else NONE)
  end;


(** structures compared by their fields **)

(*the structure t of ... ==> concept t, and of concept t ==> ...*)
val structure_of = #2 o dest_comb o concl_of;
val premise_structure_of = #2 o dest_comb o HOLogic.dest_Trueprop o hd o Logic.strip_imp_prems;

(*concept t from th: concept t', the two being one term below the views of major parents at
  their heads*)
fun concept_at ctxt t th =
  Thm.equal_elim
    (Drule.arg_cong_rule \<^cterm>\<open>Trueprop\<close>
      (Thm.transitive (concept_below_views ctxt (structure_of (Thm.prop_of th)))
        (Thm.symmetric (concept_below_views ctxt t))))
    th;

(*the fields of a structure*)
fun flat_fields_of thy t = flat_fields thy (concept_of_structure thy t);

(*the equations that same gives of what the accessor of each field, by the number of the field,
  makes of two structures x and y of one type; none where same gives none for a field*)
fun field_equations ctxt same (x, y) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val eqs =
      map_index (fn (k, {acc, owner, ...}: flat_field) =>
        same k (app_at thy owner acc x, app_at thy owner acc y)) (flat_fields_of thy x);
  in if forall is_some eqs then SOME (map the eqs) else NONE end;

(*x = y from concept x and concept y and from the equations of their fields*)
fun of_fields ctxt (x, y) (cx, cy) eqs =
  let
    val thy = Proof_Context.theory_of ctxt;
    val layers = chain thy (concept_of_structure thy x);
    (*the hidden fields agree: both are true*)
    fun at_root z = concept_at ctxt (at_owner thy (#2 (hd layers)) z);
    val hidden = @{lemma "P \<Longrightarrow> Q \<Longrightarrow> P = Q" by simp} OF [at_root x cx, at_root y cy];
    (*the first components agree, and the fields of a layer: the values of the layer agree*)
    fun layer (_, C) (th, eqs) =
      let
        val {equality, fields, ...} = the_layer thy C;
        val (own, rest) = chop (length fields) eqs;
      in (stored_in thy equality OF (th :: own), rest) end;
  in #1 (fold layer layers (hidden, eqs)) end;

(*x = y for two structures of one type, from concept x and concept y and from the equation that
  same gives of each field; none where same gives none for a field*)
fun by_fields ctxt same xy cxy = Option.map (of_fields ctxt xy cxy) (field_equations ctxt same xy);


(** sources **)

(*the constants of the views at the head of w, the one applied first at the head, with the
  structure below them*)
fun strip_views thy w =
  let
    fun strip views u =
      (case (u, dest_view thy u) of
        (Const (c, _) $ _, SOME s) => strip (c :: views) s
      | _ => (views, u));
  in strip [] w end;

(*The views of a structure that another structure provides: for the constant of a view with a
  qualifier, the views that have projection equations, those that its header gives as a whole and
  those made of them, each by the name that the selector Simpset gives it, the written ones
  first; for an instance, by its name, the view that the clause walking the major chain alone
  that the definition takes gives (the one with the fewest steps; the command kept it), by its
  path as written.  Each by the constants of the views from the structure to it, the one
  applied first at the head, with the concept owning the type of the view.
  None for any other name, and for a member of a family that defines no constant of its own*)
fun provided_views thy name =
  let fun at views t = {views = views, concept = #2 (concept_of_structure thy t)} in
    (case get_kind thy name of
      SOME (View_Const {concept = d, major = false}) =>
        #projection_equations (the_view thy d name)
        |> map (fn (N, projection_eq) => at N (lhs_of (stored_prop projection_eq)))
    | _ =>
        (case get_instance_entry thy name of
          SOME {sources, ...} =>
            sources |> map_filter (fn {path, term, origin, ...} =>
              (case origin of From_Major_Clause _ => SOME (at path term) | _ => NONE))
        | NONE => []))
  end;

(*The views with a qualifier on a path of views that have a projection equation N (c ?S) = r ?S,
  written or made, whose right side is the structure under views: for each, the views before
  c, the views M after it, N, the views of r, and the equation.  The view N of c has two names
  then, and the selector Simpset writes it by the second*)
fun projection_equations_on thy (views: string list) =
  (0 upto length views - 1) |> maps (fn j =>
    let val (prefix, c :: M) = chop j views in
      (case get_kind thy c of
        SOME (View_Const {concept = d, major = false}) =>
          #projection_equations (the_view thy d c) |> map_filter (fn (N, projection_eq) =>
            (case strip_views thy (rhs_of (stored_prop projection_eq)) of
              (r_views, Var _) => SOME (prefix, M, N, r_views, projection_eq)
            | _ => NONE))
      | _ => [])
    end);

(*the right side of the projection equation projection_eq at u, an instance of its left side*)
fun view_term thy u projection_eq =
  let val prop = stored_prop projection_eq in
    instantiated (Pattern.match thy (lhs_of prop, u) (Vartab.empty, Vartab.empty)) (rhs_of prop)
  end;

(*a view by its other names, one projection equation applied: where M is N or leads below it by
  views M', the path with c and N replaced by the views of r; with the number of the views M'
  and the equation*)
fun moved_paths thy views =
  projection_equations_on thy views |> map_filter (fn (prefix, M, N, r_views, projection_eq) =>
    if is_prefix (op =) N M then
      let val M' = drop (length N) M in SOME (prefix @ r_views @ M', (length M', projection_eq)) end
    else NONE);

(*the path of a view by the name that the selector Simpset gives it*)
fun normal_path thy views =
  (case moved_paths thy views of [] => views | (views', _) :: _ => normal_path thy views');

(*t == what t is read as, as far as it can be, an anonymous field then written through its view*)
fun read_through ctxt t =
  let val th = read_on ctxt (K true) (Thm.reflexive (Thm.cterm_of ctxt t))
  in Thm.transitive th (folded ctxt (Thm.rhs_of th)) end;

(*t = u, where they are read as one term*)
fun same_read ctxt (t, u) =
  Option.map HOLogic.mk_obj_eq (join_converted (read_through ctxt t, read_through ctxt u));

(*t = u for what an accessor makes of views of an instance x and of their source: t read down
  to the value that the instance stores; u as right converts it; they are one term, or one of
  the equations agreed joins them*)
fun same_given ctxt x agreed right (t, u) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val on_the_way = fn w => #2 (strip_views thy w) aconv x;
    val l = read_on ctxt on_the_way (Thm.reflexive (Thm.cterm_of ctxt t));
    val r = right (Thm.cterm_of ctxt u);
    val joining =
      if Thm.rhs_of l aconvc Thm.rhs_of r then SOME (Thm.reflexive (Thm.rhs_of l))
      else
        agreed |> find_first (fn th =>
          Thm.rhs_of l aconvc Thm.lhs_of th andalso Thm.rhs_of th aconvc Thm.rhs_of r);
  in
    joining |> Option.map (fn th =>
      HOLogic.mk_obj_eq (Thm.transitive l (Thm.transitive th (Thm.symmetric r))))
  end;

(*concept nx ==> concept s ==> nx = s from the field equations of nx and s: every source is put
  together so*)
fun source_of_fields ctxt (nx, s) eqs =
  let
    val cprop = Thm.cterm_of ctxt o HOLogic.mk_Trueprop o mk_concept;
    val cx = cprop nx and cs = cprop s;
  in
    of_fields ctxt (nx, s) (Thm.assume cx, Thm.assume cs) eqs
    |> Thm.implies_intr cs |> Thm.implies_intr cx
  end;

(*r = N' cy, where the projection equation projection_eq, N (c ?S) = r ?S, has N' cy on its left*)
fun pulled_back ctxt N' projection_eq cy =
  sym (instantiate_at ctxt lhs_of (apply_views (Proof_Context.theory_of ctxt) N' cy) projection_eq);

(*M' (r y) = nx, where the projection equation projection_eq, N (c ?S) = r ?S, has N (c y) on its
  left and nx is M' (N (c y)), M' its last n views*)
fun moved_back ctxt n projection_eq nx =
  let
    val thy = Proof_Context.theory_of ctxt;
    val (views, x) = strip_views thy nx;
    val (to_view, M') = chop (length views - n) views;
  in
    cong ctxt (apply_views thy M')
      (sym (instantiate_at ctxt lhs_of (apply_views thy to_view x) projection_eq))
  end;

(*The field equations of r and of N' k, where cy is a view at or below a view c with a qualifier
  of an instance, k is its source, and the projection equation projection_eq of c, N (c ?S) = r ?S,
  has N' cy on its left: r is what it makes of N' cy.  From eqs, the field equations of cy and k.
  An accessor on N' z reads, through the definitions of the views N', the accessor of a field of
  z: the header gave every field of N (c ?S) as a field of the parent of c.  For each field:
  f r = f (N' cy) = acc cy = acc k = f (N' k).  No value of the instance is read, so nothing
  depends on how its values were written*)
fun pulled_equations ctxt N' projection_eq eqs (cy, k) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val z =
      Free (singleton (Name.variant_list (Term.add_free_names cy (Term.add_free_names k [])))
        "z", fastype_of k);
    val cz = Thm.cterm_of ctxt z;
    val on_z =
      map (fn {acc, owner, ...}: flat_field => app_at thy owner acc z) (flat_fields_of thy z);
    val Nz = apply_views thy N' z;
    val back = pulled_back ctxt N' projection_eq cy;
    fun field ({acc, owner, ...}: flat_field) =
      let
        val f = app_at thy owner acc;
        val read =
          HOLogic.mk_obj_eq (read_on ctxt (K true) (Thm.reflexive (Thm.cterm_of ctxt (f Nz))))
          |> Thm.forall_intr cz;
        fun at t = Thm.forall_elim (Thm.cterm_of ctxt t) read;
        val i = find_index (fn t => t aconv rhs_of (Thm.prop_of (at z))) on_z;
      in trans (cong ctxt f back) (trans (at cy) (trans (nth eqs i) (sym (at k)))) end;
  in map field (flat_fields_of thy Nz) end;

(*The field equations of M' (r y) and of k, r y being what the projection equation projection_eq,
  N (c ?S) = r ?S, makes of N (c y); from eqs, the field equations of nx = M' (N (c y)) and k;
  n: the number of the views M'.  For each field: f (M' (r y)) = f (M' (N (c y))) = f k*)
fun moved_equations ctxt n projection_eq eqs nx =
  let
    val thy = Proof_Context.theory_of ctxt;
    val back = moved_back ctxt n projection_eq nx;
  in
    map2 (fn {acc, owner, ...}: flat_field => fn eq =>
        trans (cong ctxt (app_at thy owner acc) back) eq)
      (flat_fields_of thy nx) eqs
  end;

(*pulled_equations for the whole view, from eq: cy = k.  r = N' cy = N' k, by the projection
  equation and congruence; the projection equation has no condition, so none is added*)
fun pulled_equation ctxt N' projection_eq eq =
  trans (pulled_back ctxt N' projection_eq (lhs_of (Thm.prop_of eq)))
    (cong ctxt (apply_views (Proof_Context.theory_of ctxt) N') eq);

(*moved_equations for the whole view, from eq: nx = k.  M' (r y) = M' (N (c y)) = k*)
fun moved_equation ctxt n projection_eq eq =
  trans (moved_back ctxt n projection_eq (lhs_of (Thm.prop_of eq))) eq;

(*how the equations of a source come about: at an instance its field equations, at a declaration
  its whole projection equation.  Read: the source is given, and carries what its caller reads it
  by: at an instance the origin of its values; at a declaration nothing, as prove_view reads
  it.  The other two: made from those of source i of the same list, which is at or below a
  view c with a qualifier, by the projection equation projection_eq of a view N below c.  Pulled (i,
  N', projection_eq): source i is at a view M above N, N = M @ N', and this one is the view N' of
  its term; Moved (i, n, projection_eq): source i is at N or at a view below it, by n views M', and
  this one is the same view by its other name*)
datatype 'a way =
  Read of 'a | Pulled of int * string list * thm | Moved of int * int * thm;

(*f applied to what Read carries*)
fun map_read f (Read a) = Read (f a)
  | map_read _ (Pulled made) = Pulled made
  | map_read _ (Moved made) = Moved made;

(*The closure of the given sources of a structure, each given with what Read carries for it,
  the given ones first: of an instance, whose paths start at it; or of c S, the projection equations
  N (c ?S) = r of a view c being its sources, those that the header writes given.  A view c'
  with a qualifier on the path of a source, where the header of the concept of c' gives a view
  N below c' as a term r of the structure under views: the projection equation takes N of c' to r,
  so that view has two names, and the selector Simpset writes it by the second.  The path is
  prefix @ [c'] @ M, the term K.
  - Moved: M is N or leads below it, M = N @ M'.  The view of the source is the view M' of r
    by its other name: K is its source there too.
  - Pulled: M ends above N, N = M @ N', N' not empty.  The view of r is the view N' of the
    source: N' of K is its source.
  And so on from the sources that are made, breadth-first, each after the one that it is made
  of: the sources are closed under both.  Those made of a given one for which later holds (at
  an instance, a source as an alias), in any number of steps, are made after all others, so
  that a path and term made both ways is made of one of the others.  One path may be made
  several times, with other terms; which of them is stored is decided once all are made
  (kept_sources).  So the sources made follow the routes to a path, not the paths: headers
  that give two views by one, k of them one inside another, make 2^(k + 1) - 2 where k are
  stored.  These are made on terms; of an instance only those stored are proved
  (prove_sources).  The closure ends: each pull or move replaces a view with a qualifier by
  views declared before it*)
fun closed_sources thy later given =
  let
    fun moved_to i (views, K) =
      moved_paths thy views |> map (fn (path, (n, projection_eq)) =>
        (Moved (i, n, stored_in thy projection_eq), (path, K)));
    fun pulled_from i (views, K) =
      projection_equations_on thy views |> map_filter (fn (prefix, M, N, r_views, projection_eq) =>
        if is_prefix (op =) M N andalso length M < length N then
          let val N' = drop (length M) N in
            SOME
              (Pulled (i, N', stored_in thy projection_eq),
                (prefix @ r_views, apply_views thy N' K))
          end
        else NONE);
    fun derived i source = moved_to i source @ pulled_from i source;
    (*a made source gives way to a given one at its path, and to one with its path and its term*)
    fun known sources (path, t) =
      sources |> exists (fn (way, (path', t')) =>
        path' = path andalso (case way of Read _ => true | _ => t' aconv t));
    (*the sources made of those at the positions queued, and of those made of them, in turn*)
    fun with_derived sources [] = sources
      | with_derived sources (i :: queue) =
          let
            val sources' =
              fold (fn made as (_, path_term) => fn sources' =>
                if known sources' path_term then sources' else sources' @ [made])
              (derived i (#2 (nth sources i))) sources;
          in with_derived sources' (queue @ (length sources upto length sources' - 1)) end;
    val (last, first) = List.partition (later o #1 o nth given) (0 upto length given - 1);
  in with_derived (with_derived (map (apfst Read) given) first) last end;

(*Of a closure of the sources of a structure x, the ones stored, in
  order: those that are given; of those that are made, the ones at a view by the name that the
  selector Simpset gives it, where no source of the closure at a proper, non-empty prefix of
  the path has an equation without premise on x: whose term and whose path applied to x both
  have the hidden field True, the two tests of at_source_fixed.  A made source that can be
  moved again is only a step on the way.  Simp uses a source without premise first at every
  term that passes its path, and never reaches the view below it; it reaches that view below
  any other source whenever it cannot prove that source's premise.  At a declaration no projection
  equation has a premise: the made ones stored are those that lie below no other.
  Where several are made for one path, with other terms: of those that the user's simp uses,
  where there is one, the first whose term needs no condition, its hidden field being True,
  else the first, in the order of the closure: breadth-first, those made of the sources as an
  alias last (closed_sources).  So where some source of the closure that simp uses at a path
  has no premise, the one stored there is used by simp and has none, which the rule above
  relies on.  The order of the closure decides only between terms of which all need a
  condition, or none.  A run that reads all values, which uses the sources as an alias too,
  can split at such a path: where the one stored needs a condition that the run cannot prove
  and one made of a source as an alias needs none, the view stays by this path, while by
  another name it is rewritten through that source.
  Only a source that the user's simp uses (the first bool with each) stops simp at its path.  A
  source that rests on a value agreed only under the conditions of the instance (the second) has
  the premise concept x unless the hidden field of x is True, as at_source_fixed makes its
  equation; with that premise it has no equation without premise and needs a condition*)
fun kept_sources ctxt x closure =
  let
    val thy = Proof_Context.theory_of ctxt;
    val x_field = concept_holds ctxt x;
    fun on_x under = under andalso is_none x_field;
    fun made (Read _, _) = false
      | made _ = true;
    fun without_premise ((path, t), under) =
      not (on_x under) andalso is_some (concept_holds ctxt t) andalso
      is_some (concept_holds ctxt (apply_views thy path x));
    fun reached (source as (_, (path, _))) =
      not (made source) orelse
      null (moved_paths thy path) andalso
      not (closure |> exists (fn (((_, path_term' as (path', _)), (in_simp, under)), _) =>
        in_simp andalso not (null path') andalso length path' < length path andalso
        is_prefix (op =) path' path andalso without_premise (path_term', under)));
    val candidates = filter (reached o #1 o #1) closure;
    fun kept (((source as (_, (path, t))), _), _) =
      not (made source) orelse
      let
        (*the terms made for this path: those that simp uses, where there is one*)
        val made_here =
          candidates |> map_filter (fn ((source' as (_, (path', t')), (in_simp, under)), _) =>
            if made source' andalso path' = path then SOME (in_simp, (t', under)) else NONE);
        val terms = map #2 (case filter #1 made_here of [] => made_here | used => used);
        fun no_condition (t', under) = not (on_x under) andalso is_some (concept_holds ctxt t');
      in t aconv #1 (the_default (hd terms) (find_first no_condition terms)) end;
  in filter kept candidates end;

(*concept nx ==> concept s ==> nx = s for views nx of an instance x that is entered in the theory
  and their sources s: of a closure of sources, each with the way to its field equations, a
  source after the one that it is pulled from, those at the positions kept, in order.  The field
  equations of a source are made only where one kept is made of it, in any number of steps.
  Proved together in one goal, forked like any proof; agreed: the equations of the values of x
  that were compared or proved the same, but not as they stand, those agreed only under the
  conditions of x with the hypothesis concept x.  A source kept with true rests on such a value
  at a path that is not empty: concept x is its first premise.  Where nx is x, concept nx
  already is concept x.  What an accessor makes of nx and of a source s that is read is one
  term, an anonymous field through its view*)
fun prove_sources _ _ _ _ [] = []
  | prove_sources ctxt x agreed sources kept =
      let
        val thy = Proof_Context.theory_of ctxt;
        val concept_prop = HOLogic.mk_Trueprop o mk_concept;
        val nx_ss = map (#2 o nth sources o #1) kept;
        val props =
          map2 (fn (_, under) => fn (nx, s) =>
              Logic.list_implies
                ((if under then [concept_prop x] else []) @ [concept_prop nx, concept_prop s],
                 mk_prop_eq (nx, s)))
            kept nx_ss;
      in
        Goal.prove_sorry ctxt [] [] (Logic.mk_conjunction_balanced props)
          (fn {context = ctxt', ...} =>
            let
              fun read origin (nx, s) =
                let
                  val member = #2 (strip_views thy s);
                  val same =
                    same_given ctxt' x agreed
                      (case origin of
                        From_Member =>
                          read_on ctxt' (fn w => #2 (strip_views thy w) aconv member) o
                            Thm.reflexive
                      | _ => folded ctxt');
                in field_equations ctxt' (K same) (nx, s) end;
              (*the field equations of each source, from those of the sources before it, made
                where they are asked for*)
              fun equations (Read origin, nx_s) eqss =
                    eqss @ [Lazy.lazy (fn () => read origin nx_s)]
                | equations (Pulled (i, N', projection_eq), _) eqss =
                    eqss @
                     [nth eqss i |> Lazy.map (Option.map (fn eqs =>
                        pulled_equations ctxt' N' projection_eq eqs (#2 (nth sources i))))]
                | equations (Moved (i, n, projection_eq), _) eqss =
                    eqss @
                     [nth eqss i |> Lazy.map (Option.map (fn eqs =>
                        moved_equations ctxt' n projection_eq eqs (#1 (#2 (nth sources i)))))];
              val all_eqss = fold equations sources [];
              val eqss = map (Lazy.force o nth all_eqss o #1) kept;
              val cx = Thm.cterm_of ctxt' (concept_prop x);
              fun proved ((_, under), nx_s) eqs =
                source_of_fields ctxt' nx_s (the eqs) |> under ? Thm.implies_intr cx;
            in
              if forall is_some eqss then
                SOLVED'
                  (resolve_tac ctxt'
                    [Conjunction.intr_balanced (map2 proved (kept ~~ nx_ss) eqss)]
                    THEN_ALL_NEW assume_tac ctxt') 1
              else no_tac
            end)
        |> Thm.close_derivation \<^here>
        |> Conjunction.elim_balanced (length props)
      end;

(*implications concept x ==> concept u from an instance to a source that a context assumes: the
  instance command hands in their propositions before the implications are proved, so that
  the equations of the instance with its sources are those that it will have afterwards*)
structure Assumed_Implications = Proof_Data
(
  type T = thm list;
  fun init _ = [];
);

fun assume_implications props ctxt =
  Assumed_Implications.map (append (map (Thm.assume o Thm.cterm_of ctxt) props)) ctxt;

(*nx = s for the views nx of an instance x and their source, neither with schematic variables,
  from the fields and the forward of the source.
  Under concept x unless the hidden field of x is True, or that of nx is True and the fields do
  not have concept x first, which they have where the source rests on a value agreed only under
  the conditions of x; under concept u, u being s below the views of major parents at its head,
  unless that holds by a hidden field that is True, or follows from concept x where that is no
  further premise: by the implication of the record of the instance, else by one that the
  context assumes*)
fun at_source_fixed ctxt x nx fields forward =
  let
    val thy = Proof_Context.theory_of ctxt;
    val cprop = Thm.cterm_of ctxt o HOLogic.mk_Trueprop o mk_concept;
    val eq = instantiate_at ctxt lhs_of nx (stored_in thy fields);
    val s = rhs_of (Thm.prop_of eq);
    val u = below_major_views thy s;
    val cx = cprop x and cu = cprop u;
    (*concept x: by its hidden field, else assumed*)
    val x_field = concept_holds ctxt x and nx_field = concept_holds ctxt nx;
    val x_holds = the_default (Thm.assume cx) x_field;
    val left = (case nx_field of SOME th => th | NONE => concept_at ctxt nx x_holds);
    (*concept x, first of the fields of a source that rests on a value agreed under conditions*)
    val on_x = Thm.nprems_of eq > 2;
    (*concept x ==> concept u, unless it would put concept x in the place of concept u, which
      it gives: that is where the hidden field of nx is True and that of x is not, and the
      fields do not have concept x.  The implication may write x or u another way, up to eta*)
    val follows =
      if is_some nx_field andalso is_none x_field andalso not on_x then NONE
      else
        (case forward of
          SOME th => SOME (instantiate_at ctxt premise_structure_of x (stored_in thy th))
        | NONE =>
            Assumed_Implications.get ctxt |> find_first (fn th =>
              Envir.aeconv (premise_structure_of (Thm.prop_of th), x) andalso
              Envir.aeconv (structure_of (Thm.prop_of th), u)))
        |> Option.map (stating (Drule.mk_implies (cx, cu)));
    val right =
      (case (concept_holds ctxt s, follows) of
        (SOME th, _) => th
      | (NONE, SOME th) => concept_at ctxt s (Thm.implies_elim th x_holds)
      | (NONE, NONE) => concept_at ctxt s (Thm.assume cu));
    fun discharge ct th =
      if exists (fn hyp => hyp aconv Thm.term_of ct) (Thm.hyps_of th)
      then Thm.implies_intr ct th else th;
  in
    Drule.implies_elim_list eq ((if on_x then [x_holds] else []) @ [left, right])
    |> discharge cu |> discharge cx
  end;

(*The same; the schematic variables of nx stay.  The equation that the source stores, at nx, as
  projection_equation takes a projection equation, without concept u where the hidden field of u is
  True at nx.  The hidden field of nx is that of x, or True below a view with a qualifier, and an
  instantiation keeps a hidden field that is True; so this has the premises of at_source_fixed
  except where at_source_fixed makes it: in a context that assumes implications; where the
  hidden field of x is True at nx and the stored equation has concept x, or concept u and
  forward; where u, a parameter, is a term under views of major parents at nx.  nx comes
  certified, as cnx*)
fun at_source ctxt x cnx ({fields, equation, forward, ...}: stored source_of) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val nx = Thm.term_of cnx;
    val eq = instantiate_at_cterm lhs_of_cterm cnx (stored_in thy equation);
    fun fixed () =
      if Term.maxidx_of_term nx = ~1 then at_source_fixed ctxt x nx fields forward
      else
        fixing ctxt [nx] (fn ctxt' => fn _ => fn fix =>
          at_source_fixed ctxt' (fix x) (fix nx) fields forward);
  in
    if Thm.no_prems eq then eq
    else if not (null (Assumed_Implications.get ctxt)) then fixed ()
    else
      let
        (*the structures of its premises: x, then u*)
        val (on_x, on_u) =
          List.partition (fn t => t aconv x) (map structure_of (Thm.prems_of eq));
        val x_takes =
          (not (null on_x) orelse is_some forward) andalso is_some (concept_holds ctxt x);
      in
        if x_takes orelse exists (not o null o #1 o strip_major_views thy) on_u then fixed ()
        else
          (case map (concept_holds ctxt) on_u of
            [SOME th] => Thm.implies_elim (Thm.permute_prems 0 ~1 eq) th
          | _ => eq)
      end
  end;

(*the equation of the record of a source with these fields and forward, at the path of the views
  from an instance x = c xs, which ctxt declares and assumes no implication of*)
fun stored_equation ctxt x path fields forward =
  at_source_fixed ctxt x (apply_views (Proof_Context.theory_of ctxt) path x) fields forward
  |> Drule.export_without_context |> store;

(*the source that an instance x has for t: at the views of t; or of its own type, t being the
  view of a major parent of x*)
datatype source_hit = At_Views of stored source_of | Of_Whole of stored source_of;

(*The source that the theory has for t, with the instance: t the views of an instance that has a
  source at them, or an instance with a source of its own type.  A lookup in the theory by the
  term alone: the selector simproc makes it, and whoever asks whether that simproc may rewrite t
  (may_rewrite_at_head)*)
fun source_at thy t =
  let
    val (views, x) = strip_views thy t;
    fun at path = find_first (fn source: stored source_of => #path source = path);
  in
    (case dest_head thy x of
      SOME (Instance_Head {sources, ...}, _, _) =>
        (case (at views sources, views, at [] sources) of
          (SOME source, _, _) => SOME (x, At_Views source)
        | (NONE, [v], SOME source) =>
            if is_some (major_view thy v) then SOME (x, Of_Whole source) else NONE
        | _ => NONE)
    | _ => NONE)
  end;

(*the equation of t with its source, where source_at finds one; with its premises concept _.
  The view of a major parent of an instance x with a source s of its own type has the equation
  v x = v s under the premises of x = s: the view keeps the hidden field.  Views above it follow
  by congruence.  Views of x only where the user's simp uses the source, or the request in force
  covers x; x itself always.  t comes certified, as ct*)
fun source_equation_cterm ctxt ct =
  let
    val t = Thm.term_of ct;
    fun used x ({in_simp, ...}: stored source_of) =
      in_simp orelse requested ctxt (dest_Const_name (Term.head_of x));
  in
    (case source_at (Proof_Context.theory_of ctxt) t of
      SOME (x, At_Views (source as {path, ...})) =>
        if null path orelse used x source then SOME (at_source ctxt x ct source) else NONE
    | SOME (x, Of_Whole source) =>
        if used x source
        then
          SOME (cong ctxt (fn u => Term.head_of t $ u)
            (at_source ctxt x (Thm.dest_arg ct) source))
        else NONE
    | NONE => NONE)
  end;

(*the same for a term t*)
fun source_equation ctxt t = source_equation_cterm ctxt (Thm.cterm_of ctxt t);

(*x = t for an instance x whose record keeps others = t as whole, as at_source gives it*)
fun whole_equation ctxt x =
  (case dest_head (Proof_Context.theory_of ctxt) x of
    SOME (Instance_Head {whole = SOME source, ...}, _, _) =>
      SOME (at_source ctxt x (Thm.cterm_of ctxt x) source)
  | _ => NONE);


(*nx = r for views nx of a view of a structure and the term r that the header gives them as,
  the hidden fields of both being True; xs: the free variables.  What an accessor makes of
  either is read as far as it can be*)
fun prove_view thy xs (nx, r) =
  Goal.prove_sorry_global thy xs [] (mk_prop_eq (nx, r)) (fn {context = ctxt, ...} =>
    (case
      by_fields ctxt (K (same_read ctxt)) (nx, r)
        (the (concept_holds ctxt nx), the (concept_holds ctxt r))
     of
      SOME th => resolve_tac ctxt [th] 1
    | NONE => no_tac));

(*the projection equation that the theory has for t, as it is stored, with the constant of the view:
  t views of a view with a qualifier whose header gives the view they lead to as a whole.  A
  lookup by the term alone, as source_at*)
fun projection_equation_at thy t =
  let
    (*above: the constants of the views between u and t, the one applied first at the head*)
    fun below above u =
      (case (u, dest_head thy u) of
        (Const (c, _) $ s, SOME (View_Head {projection_equations, ...}, _, _)) =>
          (case AList.lookup (op =) projection_equations above of
            SOME th => SOME (c, th)
          | NONE => below (c :: above) s)
      | (Const (c, _) $ s, SOME (Major_Head _, _, _)) => below (c :: above) s
      | _ => NONE);
  in below [] t end;

(*the projection equation of ct, where projection_equation_at finds one*)
fun projection_equation ctxt ct =
  let val thy = Proof_Context.theory_of ctxt in
    projection_equation_at thy (Thm.term_of ct)
    |> Option.map (instantiate_at_cterm lhs_of_cterm ct o stored_in thy o #2)
  end;

(*the values of the fields of a structure x of concept p, each an equation as select gives it,
  a field by its read as users see it, unless that read passes a view with a projection equation
  (projection_equation_at), which simp rewrites first.  A field that x does not determine, and a
  value that begins with a pattern, give none (select).  None has a premise; the free variables
  of x stay*)
fun field_values thy p x =
  let
    val ctxt = Proof_Context.init_global thy;
    val under_projection_equation = Term.exists_subterm (is_some o projection_equation_at thy);
  in
    map_index (fn (k, _) => read_field thy p k x) (flat_fields thy p)
    |> filter_out under_projection_equation
    |> map_filter (select ctxt o Thm.cterm_of ctxt)
    |> map HOLogic.mk_obj_eq
  end;

(*The equations that the definition of a concept gives, one declaration to the completion of
  the intro table (7.2 of the design of the type layer).  Of its own views with a qualifier, in
  header order: their projection equations as stored, each view's written ones first; then the
  equations of the fields of each view's parent on the view, where the header maps or gives
  them.  The variables are schematic, as in the stored projection equations*)
fun concept_equations thy name =
  let
    val views = #views (the_entry thy name);
    fun view_field_equations ({const, parent, ...}: view_entry) =
      field_values thy parent (const $ Free ("S", domain_type (fastype_of const)))
      |> map Drule.export_without_context;
  in
    maps (map (stored_in thy o #2) o #projection_equations) views @
    maps view_field_equations views
  end;

(*The equations of an instance with its sources, one declaration to the completion of the intro
  table (7.2 of the design of the type layer), each as the selector simproc makes it at the term
  that it rewrites (source_equation): the views of each source stored on c ?xs, in order; for a
  source of the type of the instance, the view of the major parent of that type on c ?xs, where
  it has one.  Not where that term has a projection equation, which the simproc takes there instead.
  Views above these follow by congruence and are left out.  Each premise is concept _; the
  parameters are schematic.  None for a name that is no instance constant*)
fun instance_equations thy name =
  (case get_instance_entry thy name of
    NONE => []
  | SOME {sources, ...} =>
      let
        val ctxt = Proof_Context.init_global thy;
        fun rewritten ({path, equation, ...}: stored source_of) =
          let val t = lhs_of (stored_prop equation)
          in if null path then major_step thy t else SOME t end;
      in
        map_filter rewritten sources
        |> filter_out (is_some o projection_equation_at thy)
        |> map_filter (source_equation ctxt)
      end);

(*The equations of the fields of an instance on c ?xs, the values that its declaration gives
  them, to the completion of the intro table with its source equations (33.1 of
  CONCEPT_DESIGN_B_REASONING.md).  Under concept (c ?xs) at an instance with conditions, as its
  rewrites are: the equation holds without it, but what the completion makes of it must not
  reach the conditions of the instance at a smaller distance than its rewrites do (32.4).  The
  parameters are schematic.  None for a name that is no instance constant*)
fun instance_field_equations thy name =
  (case get_instance_entry thy name of
    NONE => []
  | SOME {const, concept, params, premises, ...} =>
      let
        val ctxt = Proof_Context.init_global thy;
        val x = list_comb (const, params);
        val under =
          if null premises then I
          else Thm.implies_intr (Thm.cterm_of ctxt (HOLogic.mk_Trueprop (mk_concept x)));
      in map (Drule.export_without_context o under) (field_values thy concept x) end);

(*Whether the user's simp rewrites something on an instance by what its declaration gives: a
  field of it unfolds, or simp uses a source of it.  The equation of the instance with a source
  of its own type is no rewrite rule, and the equations of headers do not count.  False for a
  name that is no instance constant*)
fun rewritten_by_simp thy name =
  (case get_instance_entry thy name of
    SOME {unfolds, sources, ...} => exists I unfolds orelse exists #in_simp sources
  | NONE => false);

(*a field of an instance by its number, with its path, its read on the instance (read_field),
  whether it unfolds, and the position of the clause that gives its value*)
type named_field = {field: int, path: string list, read: term, unfolds: bool, pos: Position.T};

(*The fields of an instance that have a name x.f, f being the path of the field: those whose value
  is not taken over from the member of its family that it continues, and to whose read no source
  leads that simp uses whichever clauses are transparent: a source of a part of the instance.
  Each read on the instance on its parameters, which are schematic, as are the type variables.
  None for a name that is no instance constant*)
fun named_fields thy name =
  (case get_instance_entry thy name of
    SOME {const, concept, params, unfolds, named, value_positions, ...} =>
      let val x = list_comb (const, params) in
        map_index I named |> map_filter (fn (j, has_name) =>
          if has_name then
            SOME {field = j, path = field_path thy concept j,
              read = Logic.varify_global (read_field thy concept j x), unfolds = nth unfolds j,
              pos = the (nth value_positions j)}
          else NONE)
      end
  | NONE => []);

(*The equation of the field j of named_fields, the fact x.f: its read on the instance on its
  parameters = the value that the declaration stores, as written, whether or not it unfolds or
  begins with a pattern, and not rewritten further.  Without premise: it holds by the definitions
  alone.  The parameters and type variables schematic*)
fun field_equation thy name j =
  let
    val {const, concept, params, ...} = the (get_instance_entry thy name);
    val ctxt = Proof_Context.init_global thy;
    val ct = Thm.cterm_of ctxt (read_field thy concept j (list_comb (const, params)));
  in Drule.export_without_context (HOLogic.mk_obj_eq (the (value_at thy ct))) end;


(** the values of the fields of instances and concepts, by the constants at their heads **)

(*const on the structure term part, applied to bound, is value, all parameters and type variables
  schematic: of the value of a field, read to the end (read_values), or of the right side of an
  equation of rewrites, the body below its abstractions, bound being the schematic variables in
  their place, outermost first (value_body); [] for a value that is no abstraction.  declared:
  the instance whose constant is at the head of part below its views, or the concept with the
  views of whose header part is made, on a variable structure; from_instance: which of the two;
  conditions: whether the concept fact of part has a condition: for an instance one of its own,
  for a concept that the variable is a structure of it.  unfolds: whether the user's simp reads
  const on part as value; else the value is read with the fields of instances that do not
  unfold, and equations names their facts x.f (read_unfolding)*)
type value_read =
 {value: term, bound: term list, const: term, part: term, declared: string,
  from_instance: bool, conditions: bool, unfolds: bool, equations: string list};

(*those of the fields: by the constant at the head of the value, then by the declaration*)
structure Value_Reads = Theory_Data
(
  type T = value_read list Symtab.table Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.join (K (Symtab.merge (K true)));
);

fun is_UNIV \<^Const_>\<open>top \<open>\<^Type>\<open>set _\<close>\<close>\<close> = true
  | is_UNIV _ = false;

(*every field of a structure t of the view of p and of the views below it, by its selector on
  the part that has it; a field that two parts share, on each*)
fun fields_of thy p t =
  children thy p |> maps
    (fn (_, (Field_Child k, _)) => [read_field thy p k t]
      | (_, (View_Child {views, parent, ...}, _)) =>
          fields_of thy parent (view_at thy p views t));

(*The values of these fields, selectors on parts of what is declared, as the user's simp reads
  them (read_values); and where reading on through the fields of instances that do not unfold
  gives another value, that one too (read_unfolding).  Left out: a field that has no value, or
  one that begins with a pattern; a value whose body has no constant at its head, as a
  parameter; one whose body is UNIV, or, of an instance, the same field of a parameter, as the
  product of a subgroup is that of its group, or a read of a field of an instance that does not
  unfold.  Of a concept the same field of another part is kept: the field is shared*)
fun add_values {declared, from_instance, conditions} fields thy =
  let
    val ctxt = Proof_Context.init_global thy;
    fun same_field c (Const (c', _) $ w) =
          from_instance andalso c = c' andalso is_none (dest_head thy (#2 (strip_views thy w)))
      | same_field _ _ = false;
    fun value_reads (t as (const as Const (c, _)) $ part) =
      let
        fun entry v (unfolds, equations) =
          let
            val v = Envir.beta_eta_contract v;
            val (part', v') = apply2 Logic.varify_global (part, v);
          in
            if v aconv t then NONE
            else
              (case value_body [part', v'] v' of
                SOME (c', (body, bound)) =>
                  if is_UNIV body orelse same_field c body orelse reads_folded_field thy body
                  then NONE
                  else
                    SOME (c',
                     {value = body, bound = bound, const = Logic.varify_types_global const,
                      part = part', declared = declared, from_instance = from_instance,
                      conditions = conditions, unfolds = unfolds, equations = equations})
              | NONE => NONE)
          end;
        val v0 = read_values ctxt t;
        val (v1, {unfolds, equations}) = read_unfolding ctxt v0;
      in
        map_filter I
          [entry v0 (true, []), if unfolds then NONE else entry v1 (false, equations)]
      end;
    val reads = Symtab.make_list (maps value_reads fields);
  in
    thy |> Value_Reads.map (reads |> Symtab.fold (fn (c, rs) =>
      Symtab.map_default (c, Symtab.empty) (Symtab.update (declared, rs))))
  end;

(*of an instance: the fields of all its parts*)
fun add_instance_values ({name, const, concept, params, premises, ...}: instance_entry) thy =
  add_values {declared = name, from_instance = true, conditions = not (null premises)}
    (fields_of thy concept (list_comb (const, params))) thy;

(*of a concept: the fields of its own views with a qualifier, on a variable.  Those of an inherited
  view are the same on the part of the ancestor*)
fun add_concept_values name thy =
  let
    val {args, scheme, ...} = the_entry thy name;
    val p = (map TFree args, name);
    val fields =
      children thy p |> maps
        (fn (_, (View_Child {views, parent, ...}, (_, d))) =>
            if d = name then fields_of thy parent (view_at thy p views (Free ("S", scheme)))
            else []
          | _ => []);
  in add_values {declared = name, from_instance = false, conditions = true} fields thy end;

(*the instance at the head of a structure term below all its views*)
fun instance_below_views thy w =
  (case dest_head thy (#2 (strip_views thy w)) of
    SOME (Instance_Head inst, _, _) => SOME inst
  | _ => NONE);

(*the value of an equation of rewrites, or of another equation of the selector Simpset of the
  theory of that shape, as value_of_equation reads it, where its part is an instance under views*)
fun rewrite_read thy (const $ part, (value, bound)) =
    (case instance_below_views thy part of
      SOME {name, premises, ...} =>
        if is_UNIV value then NONE
        else
          SOME {value = value, bound = bound, const = const, part = part, declared = name,
            from_instance = true, conditions = not (null premises), unfolds = true,
            equations = []}
    | NONE => NONE)
  | rewrite_read _ _ = NONE;

(*the values of the equations of the selector Simpset of the theory (value_of_equation), by the
  constant at the head of their bodies*)
fun selector_values thy =
  (case selector_heads_of (Context.Theory thy) of
    SOME {values, ...} => values
  | NONE => Symtab.empty);

(*The values with the constant c at the head of their bodies: those of the fields, and the right
  sides of the equations of rewrites, read off the selector Simpset of the theory (rewrite_read).
  In the order of the names of the declarations; of one declaration the fields first, in the
  order of fields_of*)
fun values_headed_by thy c =
  let
    val fields =
      maps #2 (these (Option.map Symtab.dest (Symtab.lookup (Value_Reads.get thy) c)));
    val rewrites =
      Symtab.lookup_list (selector_values thy) c
      |> sort (Term_Ord.fast_term_ord o apply2 #1) |> map_filter (rewrite_read thy);
  in sort_by #declared (fields @ rewrites) end;

(*the right side of an equation of rewrites for t, a constant applied to a structure term as the
  selector Simpset writes it: of an equation on an instance under views, not of a rule on every
  structure.  It is beta-eta normal, as the values of value_of_equation are*)
fun value_by_rewrites ctxt t =
  (case (Term.head_of t, selector_heads ctxt) of
    (Const (c, _), SOME {rules, ...}) =>
      let
        val thy = Proof_Context.theory_of ctxt;
        fun on_instance (lhs, _) =
          is_some (instance_below_views thy (#2 (Term.dest_comb lhs)));
      in
        Symtab.lookup_list rules c |> map_filter value_of_equation |> filter on_instance
        |> get_first (Option.map (Envir.beta_eta_contract o #1) o Pattern.match_rew thy t)
      end
  | _ => NONE);


(** names of one structure **)

(*the parts of a structure t of the view of p: t and what the views of its major chain make of
  it, then the parts of each view with a qualifier, in the order of children*)
fun parts_of thy p t =
  (t :: up_major_chain thy t) @
    maps (fn (_, (View_Child {views, parent, ...}, _)) =>
        parts_of thy parent (view_at thy p views t)
      | _ => []) (children thy p);

(*the parts of t, a structure of the view of p, without repetition, each with the first part that
  has its type and its fields: the parts of a variable structure, the fields read to the end
  (read_values) and compared up to eta, then t in its place*)
fun first_parts thy p t =
  let
    val ctxt = Proof_Context.init_global thy;
    val S = Free ("S", fastype_of t);
    fun fields u =
      let val q = concept_of_structure thy u in
        map_index (fn (j, _) => Envir.beta_eta_contract (read_values ctxt (read_field thy q j u)))
          (flat_fields thy q)
      end;
    val parts =
      parts_of thy p S |> distinct (op aconv) |> map (fn u => (u, (fastype_of u, fields u)));
    fun same ((T, ls), (T', ls')) = T = T' andalso eq_list (op aconv) (ls, ls');
    fun first key = #1 (the (find_first (fn (_, key') => same (key, key')) parts));
  in map (fn (u, key) => apply2 (subst_free [(S, t)]) (u, first key)) parts end;

(*of the declaration name, the values that are structures: of fields with arguments, as the
  table of values has them, also those that do not unfold, and of the equations of rewrites and
  the like (rewrite_read): c part ?x1 ... ?xn with its value, each applied to variables in place of
  the arguments that eta-contraction took off the value*)
fun structure_values thy name =
  let
    val fields =
      Symtab.fold (fn (_, by_declared) => append (Symtab.lookup_list by_declared name))
        (Value_Reads.get thy) [];
    val rewrites =
      Symtab.fold (append o map_filter (rewrite_read thy) o #2) (selector_values thy) []
      |> filter (fn {declared, ...} => declared = name);
    fun applied ({value, bound, const, part, ...}: value_read) =
      let
        val lhs = list_comb (const $ part, bound);
        val (Ts, U) = strip_type (fastype_of value);
        val xs = vars_apart [lhs, value] (map (pair "x") Ts);
      in
        if is_some (owner_of_type thy U)
        then SOME (list_comb (lhs, xs), list_comb (value, xs)) else NONE
      end;
  in map_filter applied (fields @ rewrites) end;

(*Pairs (u, u') of two names of one structure, the parameters, S and the type variables
  schematic.  Of an instance: each part u of it with what a source gives for the first part
  that has the fields of u and for which a source gives something.  Of a concept: each part u
  below one of its own views with a qualifier that has the fields of an earlier part, u' the
  first such part; the two are equal where concept S holds; and the projection equations of its own
  views whose right side is no part of S.  Then those of structure_values*)
fun equal_parts thy name =
  (case get_instance_entry thy name of
    SOME {const, concept, params, sources, ...} =>
      let
        val x = list_comb (const, params);
        val firsts = first_parts thy concept x;
        val given =
          map (fn {path, term, ...}: stored source_of => (apply_views thy path x, term)) sources;
        (*what the sources give for u: for u itself, else for the part of which u is a view*)
        fun given_for u =
          (case AList.lookup (op aconv) given u of
            SOME t => SOME t
          | NONE =>
              (case u of
                f $ w => if u aconv x then NONE else Option.map (fn t => f $ t) (given_for w)
              | _ => NONE));
        fun of_first u' =
          get_first (fn (u, u'') => if u'' aconv u' then given_for u else NONE) firsts;
      in
        map_filter (fn (u, u') => Option.map (pair u) (of_first u')) firsts
        |> map (apply2 Logic.varify_global)
      end
  | NONE =>
      let
        val {args, scheme, views, ...} = the_entry thy name;
        val S = Free ("S", scheme);
        val own = map #name views;
        val firsts = first_parts thy (map TFree args, name) S;
        val parts = map #1 firsts;
        fun below_own (Const (c, _) $ w) = w aconv S andalso member (op =) own c orelse below_own w
          | below_own _ = false;
        (*the projection equations at S whose right side is no part of S; first_parts gives the
          others*)
        fun view_pairs ({const, projection_equations, ...}: view_entry) =
          projection_equations
          |> map (fn (N, projection_eq) =>
              let val u = apply_views thy N (const $ S) in (u, view_term thy u projection_eq) end)
          |> filter_out (member (op aconv) parts o #2);
      in
        (firsts |> filter (fn (u, u') => not (u aconv u') andalso below_own u)) @
        maps view_pairs views
        |> map (apply2 Logic.varify_global)
      end) @ structure_values thy name;


(** the simprocs **)

(*a named field on a structure is its value there; so is a field that is a function, on a
  structure and the arguments of the function, where the value begins with a pattern; views of
  a view are what its header gives them as, on an instance too; other views of an
  instance are their source*)
fun selector_proc ctxt ct =
  let
    val thy = Proof_Context.theory_of ctxt;
    val t = Thm.term_of ct;
  in
    (case strip_comb t of
      (Const (c, _), [_]) =>
        (case get_kind thy c of
          SOME (Field_Sel _) => select ctxt ct
        | SOME (View_Const _) =>
            (case projection_equation ctxt ct of
              SOME th => SOME (mk_meta_eq th)
            | NONE => Option.map mk_meta_eq (source_equation_cterm ctxt ct))
        | _ => NONE)
    | (Const (c, _), _ :: _ :: _) =>
        (case get_kind thy c of
          SOME (Field_Sel _) => select_applied ctxt ct
        | _ => NONE)
    | _ => NONE)
  end;

fun const_of thy c = Const (c, Logic.unvarifyT_global (Sign.the_const_type thy c));

(*the constant c applied to n arguments*)
fun applied_to thy c n =
  let val f = const_of thy c in
    list_comb (f,
      take n (binder_types (fastype_of f))
      |> map_index (fn (k, T) => Free ("x" ^ string_of_int k, T)))
  end;

(*the numbers of arguments on which a constant has its simproc by its kind: for a named field
  and a view one, the structure, and for a field that is a function also all arguments of the
  function*)
fun kind_arities thy c =
  (case get_kind thy c of
    SOME (Field_Sel _) =>
      (case field_arity thy c of
        0 => [1]
      | n => [1, n + 1])
  | SOME (View_Const _) => [1]
  | _ => []);

(*where an equation of the selector simproc comes from: a clause of the declaration of an
  instance, at its position; an instance, the member that another continues and takes the source
  or the value over from; the header of a concept*)
datatype rewrite_origin =
  Comes_From_Clause of string * Position.T | Comes_From_Instance of string |
  Comes_From_Concept of string;

(*the step of the selector simproc at the head of t, the head applied to its first arguments
  alone included: its equation and where that comes from.  A field comes from the first view on
  the way whose header gives it or gives its path another name, else from the instance that the
  way ends at*)
fun rewrite_at_head ctxt t =
  let
    val thy = Proof_Context.theory_of ctxt;
    val (head, args) = strip_comb t;
    val name_of = dest_Const_name o Term.head_of;
    val of_view = Comes_From_Concept o the o view_concept thy;
    fun of_source x ({origin, term, ...}: stored source_of) =
      (case origin of
        From_Clause pos => Comes_From_Clause (name_of x, pos)
      | From_Major_Clause pos => Comes_From_Clause (name_of x, pos)
      | From_Member => Comes_From_Instance (name_of (below_major_views thy term))
      | Made v => of_view v);
    (*field k of w*)
    fun of_field k w =
      (case (w, dest_head thy w) of
        (_, SOME (Instance_Head {sources, value_positions, ...}, _, _)) =>
          (case nth value_positions k of
            SOME pos => Comes_From_Clause (name_of w, pos)
          | NONE =>
              of_source w
                (the (find_first (fn {origin = From_Member, ...} => true | _ => false) sources)))
      | (_ $ s, SOME (Major_Head _, _, _)) => of_field k s
      | (Const (v, _) $ s, SOME (View_Head {qualifier, parent, slots, ...}, _, _)) =>
          (case nth slots k of
            Field_Slot j =>
              if field_path thy (concept_of_structure thy s) j =
                qualifier :: field_path thy parent k
              then of_field j s
              else of_view v
          | Given _ => of_view v)
      | _ => raise Fail "rewrite_at_head: a field that nothing gives");
    fun origin c u =
      (case get_kind thy c of
        SOME (Field_Sel k) => of_field k (hd args)
      | _ =>
          (case projection_equation_at thy u of
            SOME (v, _) => of_view v
          | NONE =>
              (case the (source_at thy u) of
                (x, At_Views source) => of_source x source
              | (x, Of_Whole source) => of_source x source)));
    fun step c n =
      if n > length args then NONE
      else
        let val u = list_comb (head, take n args)
        in selector_proc ctxt (Thm.cterm_of ctxt u) |> Option.map (fn th => (th, origin c u)) end;
  in (case head of Const (c, _) => get_first (step c) (kind_arities thy c) | _ => NONE) end;

(*the simproc on these left sides, in the simpset and in the selector Simpset*)
fun add_selector_simproc name lhss context =
  let
    val proc =
      Simplifier.make_simproc (Context.proof_of context)
        {name = name, kind = Simplifier.Simproc, lhss = lhss, proc = K selector_proc,
         identifier = []};
  in
    context
    |> Simplifier.map_simpset (Simplifier.add_proc proc)
    |> map_selector_simpset_own name (Simplifier.add_proc proc)
  end;

(*rewrite rules in the simpset and in the selector Simpset*)
fun add_selector_simps ths context =
  context
  |> Simplifier.map_simpset (Simplifier.add_simps ths)
  |> map_selector_simpset (Simplifier.add_simps ths);


(** simp rules in the writing that simp gives **)

(*a structure whose head below the views of major parents is a view with a
  qualifier*)
fun on_view thy w =
  (case dest_head thy (below_major_views thy w) of
    SOME (View_Head _, _, _) => true
  | _ => false);

(*The concept equations (concept_equations), the equations of this layer that need no context
  and are fixed before a term with their left side can be written: the projection equation of a
  view; the value of a field on a view with a qualifier.  Whether t is where the selector simproc
  looks for one of the two, by the theory alone.  Not a field applied to further arguments, which
  the simproc reduces at constructor arguments*)
fun concept_equation_redex thy t =
  (case t of
    Const (c, _) $ w =>
      (case get_kind thy c of
        SOME (View_Const _) => is_some (projection_equation_at thy t)
      | SOME (Field_Sel _) => on_view thy w
      | _ => false)
  | _ => false);

(*the step of the selector simproc, where concept_equation_redex holds*)
fun concept_equation_step ctxt ct =
  if concept_equation_redex (Proof_Context.theory_of ctxt) (Thm.term_of ct)
  then selector_proc ctxt ct
  else NONE;

(*Whether a step may apply in t where at says that the selector simproc looks for it, a test that
  costs little: at holds at a subterm, at a field only where skeleton_value gives a value or the
  subterm has loose bound variables, which a skeleton cannot take.  The test of select for a value
  that begins with a pattern needs a context and is not made: such a field passes, which costs only
  a walk that changes nothing.  Inner subterms first, so that a field above a redex of a projection
  equation is not looked up*)
fun has_redex at thy =
  let
    fun redex (t as Const (c, _) $ _) =
          at thy t andalso
          (not (is_field thy c) orelse loose_bvar (t, 0) orelse is_some (skeleton_value thy t))
      | redex _ = false;
    fun ex (t as u $ v) = ex u orelse ex v orelse redex t
      | ex (Abs (_, _, b)) = ex b
      | ex _ = false;
  in ex end;

(*whether the step of concept_equation_conv may apply in t*)
val has_concept_equation_redex = has_redex concept_equation_redex;

val has_beta_redex = Term.exists_subterm (fn Abs _ $ _ => true | _ => false);

(*a simproc with step at each constant with a selector simproc, on the left sides with the numbers
  of arguments that arities gives for it; none where the theory has no such constant*)
fun step_simproc name arities step thy =
  let
    fun add_lhss (c, _) =
      (case arities thy c of
        [] => I
      | ns =>
          let val T = Sign.the_const_type thy c in
            fold (fn n =>
                cons (list_comb (Const (c, T),
                  map_index (fn (i, U) => Var (("x", i), U)) (take n (binder_types T)))))
              ns
          end);
  in
    Simplifier.cert_simproc thy
      {name = name, kind = Simplifier.Simproc, lhss = Symtab.fold add_lhss (Kinds.get thy) [],
       proc = Morphism.entity (K step), identifier = []}
  end;

(*the step at a constant with a selector simproc (kind_arities) applied to one argument, the only
  terms where concept_equation_redex holds.  A field applied to further arguments needs no left side
  of its own: simp rewrites its function part, the field on the structure, first*)
val concept_equation_simproc =
  step_simproc "Concept_Type.concept_equation_step"
    (fn thy => fn c => if null (kind_arities thy c) then [] else [1]) concept_equation_step;

(*the simpset of concept_equation_conv without the congruence rules of a context: HOL_basic_ss,
  whose subgoaler and solvers rewrite the conditions of the congruence rules, with the step of the
  theory (concept_equation_simproc)*)
fun concept_equation_base thy =
  (*simp_trace off: it would trace every left side added*)
  Simplifier.simpset_map (Config.put Simplifier.simp_trace false (Proof_Context.init_global thy))
    (Simplifier.add_proc (concept_equation_simproc thy)) HOL_basic_ss;

(*The source that the selector simproc takes at t, a view of an instance, where no request is in
  force: one that the user's simp uses (in_simp, the switch).  By the theory alone, as
  source_equation_cterm finds it*)
fun switched_source thy t =
  (case source_at thy t of
    SOME (_, At_Views (source as {in_simp = true, ...})) => SOME source
  | SOME (_, Of_Whole (source as {in_simp = true, ...})) => SOME source
  | _ => NONE);

(*whether the equation of a source has premises concept _, as where the instance has conditions*)
fun conditional_source ({equation, ...}: stored source_of) =
  not (Logic.no_prems (stored_prop equation));

(*Whether t is where the selector simproc looks for a step of normalized_rules, by the theory
  alone: where concept_equation_redex holds; at a field that switched_field opens; at a view with
  a source that the user's simp uses (switched_source).  Unless conditional, only a step that may
  come without premises: at a source whose equation has premises, only where concept holds by the
  hidden field at the instance or at the view, which is how at_source drops the premise concept x*)
fun step_at conditional thy t =
  (case t of
    Const (c, _) $ w =>
      (case get_kind thy c of
        SOME (View_Const _) =>
          is_some (projection_equation_at thy t) orelse
            (case switched_source thy t of
              SOME source =>
                conditional orelse not (conditional_source source) orelse
                holds_by_hidden_field thy t orelse
                holds_by_hidden_field thy (#2 (strip_views thy t))
            | NONE => false)
      | SOME (Field_Sel _) => on_view thy w orelse switched_field thy t
      | _ => false)
  | _ => false);

val normalize_at = step_at true;

(*whether a step of normalized_rules may apply in t*)
val has_normalize_redex = has_redex normalize_at;

(*whether a step of normalized_rules without premises may apply in t, or beta: where neither
  does, the rewriting of normalized_rules outside a walk leaves t as it is*)
fun unconditional_change thy t = has_redex (step_at false) thy t orelse has_beta_redex t;

(*a conditional view: t a view of an instance with a source that the user's simp uses, whose
  equation has premises, and no projection equation, which the selector simproc takes first*)
fun conditional_view_at thy t =
  (case t of
    Const (c, _) $ _ =>
      is_some (view_concept thy c) andalso is_none (projection_equation_at thy t) andalso
      (case switched_source thy t of
        SOME source => conditional_source source
      | NONE => false)
  | _ => false);

(*whether a conditional view occurs in t, by the theory alone*)
fun has_conditional_view thy =
  let
    fun ex (t as u $ v) = conditional_view_at thy t orelse ex u orelse ex v
      | ex (Abs (_, _, b)) = ex b
      | ex _ = false;
  in ex end;

(*whether normalize_step takes the steps that have premises: in a walk of normalized_rules*)
structure Conditional_Steps = Proof_Data
(
  type T = bool;
  fun init _ = false;
);

(*The step of the selector simproc at ct, where normalize_at holds at the head of ct applied to
  its first argument: read by the switch alone, with no request in force.  One without premises;
  where Conditional_Steps holds, one with premises concept _ too*)
fun normalize_step ctxt ct =
  (case strip_comb (Thm.term_of ct) of
    (f, w :: _) =>
      if normalize_at (Proof_Context.theory_of ctxt) (f $ w) then
        (case selector_proc (no_request ctxt) ct of
          SOME th => if Thm.no_prems th orelse Conditional_Steps.get ctxt then SOME th else NONE
        | NONE => NONE)
      else NONE
  | _ => NONE);

(*the step on the terms where the selector simprocs look (kind_arities)*)
val normalize_simproc = step_simproc "Concept_Type.normalize_step" kind_arities normalize_step;

(*the simpset of normalized_rules without the congruence rules of a context: that of
  concept_equation_base, with normalize_step in place of the step of the concept equations, and
  with condition_subgoaler, which a walk asks to close the conditions of the steps with premises*)
fun normalize_base thy =
  Simplifier.simpset_map (Config.put Simplifier.simp_trace false (Proof_Context.init_global thy))
    (Simplifier.add_proc (normalize_simproc thy) #>
      Simplifier.set_subgoaler condition_subgoaler) HOL_basic_ss;

(*a base, made when first asked for, and the simpset made last from it with congruence rules
  (simpset_with_congs), with those rules*)
type step_simpsets = {base: simpset lazy, last: (thm list * simpset) option Synchronized.var};

(*For the theory named, the simpsets of concept_equation_conv (concept_equation_base) and of
  normalized_rules (normalize_base).  The bases are made again where a constant is registered
  and for a theory whose parents have different bases; the simpset made last is kept for each
  theory apart, as Code keeps its data*)
structure Concept_Equation_Simpsets = Theory_Data
(
  type T = {theory: string, equation: step_simpsets, normalize: step_simpsets} option;
  val empty = NONE;
  fun merge (data1 as SOME {equation = e1, ...}, SOME {equation = e2, ...}) =
        if pointer_eq (#base e1, #base e2) then data1 else NONE
    | merge _ = NONE;
);

(*the simpsets for thy: the bases given, none made from them yet*)
fun put_concept_equation_simpsets (equation, normalize) thy =
  let fun simpsets name base : step_simpsets = {base = base, last = Synchronized.var name NONE} in
    Concept_Equation_Simpsets.put
      (SOME {theory = Context.theory_long_name thy,
        equation = simpsets "Concept_Type.concept_equation_simpset" equation,
        normalize = simpsets "Concept_Type.normalize_simpset" normalize}) thy
  end;

(*the same, the bases made from thy*)
fun new_concept_equation_simpsets thy =
  put_concept_equation_simpsets
    (Lazy.lazy (fn () => concept_equation_base thy), Lazy.lazy (fn () => normalize_base thy)) thy;

val _ =
  Theory.setup (Theory.at_begin (fn thy =>
    (case Concept_Equation_Simpsets.get thy of
      SOME {theory, equation, normalize} =>
        if theory = Context.theory_long_name thy then NONE
        else SOME (put_concept_equation_simpsets (#base equation, #base normalize) thy)
    | NONE => SOME (new_concept_equation_simpsets thy))));

(*what a constant is to this package, with the simproc where its kind gives it one*)
fun register c kind thy =
  let
    val thy' = Kinds.map (Symtab.update (c, kind)) thy;
    val thy'' = new_concept_equation_simpsets thy';
  in
    (case kind_arities thy' c of
      [] => thy''
    | arities =>
        thy'' |> Context.theory_map (add_selector_simproc c (map (applied_to thy' c) arities)))
  end;

val _ = Theory.setup (register concept_const Predicate);

(*The simpset made from the base of the simpsets which picks (Concept_Equation_Simpsets) with the
  congruence rules of the simpset of ctxt that leave an argument as it is (not rewrites_all_args):
  the branches of if and case.  Those of the context where a rule is declared stand for those
  where simp uses or deletes it; otherwise simp del warns "Rewrite rule not in simpset" and the
  rule stays.  Congruence procedures and extended congruence rules are not taken.
  Made again only where these congruence rules are not the same as for the simpset made last in
  the theory.  A congruence rule must be the same theorem: one with the same statement may come
  from an unrelated theory (a theory checked again), where simp cannot use it.  base: the base
  where the theory has no simpsets of its own*)
fun simpset_with_congs which base ctxt =
  let
    val thy = Proof_Context.theory_of ctxt;
    val congs =
      filter_out rewrites_all_args (map #2 (Simplifier.dest_congs (Simplifier.simpset_of ctxt)));
    fun made base = Simplifier.simpset_map ctxt (fold Simplifier.add_eqcong congs) base;
  in
    (case Concept_Equation_Simpsets.get thy of
      SOME data =>
        let
          val {base, last}: step_simpsets = which data;
          fun fits (congs', _) = eq_list pointer_eq (congs, congs');
        in
          (case Option.mapPartial (Option.filter fits) (Synchronized.value last) of
            SOME (_, ss) => ss
          | NONE =>
              let val ss = made (Lazy.force base)
              in Synchronized.change last (K (SOME (congs, ss))); ss end)
        end
    | NONE => made (base thy))
  end;

(*the simpset of concept_equation_conv in ctxt*)
val concept_equation_simpset = simpset_with_congs #equation concept_equation_base;

(*the simpset of normalized_rules in ctxt*)
val normalize_simpset = simpset_with_congs #normalize normalize_base;

(*ct rewritten by simp in the context that prepare makes of ctxt, with a step whose places has
  finds, as simp rewrites with the selector simproc: bottom-up to the end, beta redexes contracted
  on the way, the branches of if and case left as they are.  A term where the step or a beta step
  applies is eta-contracted first; a term where neither applies is returned as it is, without a run
  of simp*)
fun step_conv has prepare ctxt ct =
  let val t = Thm.term_of ct in
    if has (Proof_Context.theory_of ctxt) t orelse has_beta_redex t
    then Simplifier.rewrite (prepare ctxt) ct
    else Conv.all_conv ct
  end;

(*ct rewritten by the step alone (concept_equation_simpset)*)
val concept_equation_conv =
  step_conv has_concept_equation_redex
    (fn ctxt => Simplifier.put_simpset (concept_equation_simpset ctxt) ctxt);

(*ct rewritten by normalize_step, in ctxt as normalize_context or walk_context makes it*)
val normalize_conv = step_conv has_normalize_redex I;

(*ctxt with the simpset of normalized_rules (normalize_simpset), the steps without premises
  alone*)
fun normalize_context ctxt =
  ctxt
  |> Simplifier.put_simpset (normalize_simpset ctxt)
  |> Conditional_Steps.put false;

(*ctxt with the simpset of normalized_rules and the steps with premises too: their conditions
  closed by condition_subgoaler and the solvers of ctxt, with the premises of the simplifier of
  ctxt*)
fun walk_context ctxt =
  ctxt
  |> Simplifier.put_simpset (normalize_simpset ctxt)
  |> Simplifier.put_solvers (Simplifier.solvers ctxt)
  |> Simplifier.add_prems (Simplifier.prems_of ctxt)
  |> Conditional_Steps.put true;

(*whether normalize_conv, rewriting t as a whole, leaves t itself as it is: the head of t is
  a variable or a constant at which normalize_at never holds, so that neither the step nor
  beta applies at t or at a function part of t, whatever its arguments become*)
fun root_kept thy t =
  (case Term.head_of t of
    (*a constant without a selector simproc, hence where normalize_at never holds*)
    Const (c, _) => null (kind_arities thy c)
  | Abs _ => false
  | _ => true);

(*a side of a rule as simp has rewritten a term where it tries its rules: a beta redex at the
  root contracted, the proper subterms by normalize_conv, the side itself kept.  Where
  root_kept holds, normalize_conv on the whole side, so that simp applies the congruence rule
  of its head as well (an if or a case at the root); else on each part of the root apart, then
  again where a beta redex is at the root, which can bring a term where normalize_at holds
  below it*)
fun side_conv ctxt ct =
  (case Thm.term_of ct of
    Abs _ $ _ => (Thm.beta_conversion false then_conv side_conv ctxt) ct
  | t =>
      if root_kept (Proof_Context.theory_of ctxt) t then normalize_conv ctxt ct
      else
        (Conv.sub_conv normalize_conv ctxt then_conv
          (fn ct' =>
            (case Thm.term_of ct' of
              Abs _ $ _ => side_conv ctxt ct'
            | _ => Conv.all_conv ct'))) ct);

val normalize_handler_name = "concept_normalize";

(*The walk of rules that have the same premises: their variables fixed, their premises assumed
  by assume one after the other, as Simplifier.asm_lr_simplify assumes them, and the two sides of
  each by side_conv in walk_context, so that a step with premises is taken where the context
  proves its condition; the rules go through premises_in_turn as one theorem, their premises and
  the conjunction of their conclusions.  The premises reach the solvers alone: they make no
  rewrite rule.  They are held where held_if_needed asks for them, without a table of the concept
  cache, which would span their going in (4.11 of the plan of the cache), and without this
  handler, whose rules of them would be dropped.  The simpset of ctxt stays that of
  the call and the contextual simpset, as put_selector_simpset keeps them*)
fun walked assume ctxt rules =
  let
    val {context = ctxt1, freeze, thaw_thm, ...} = fix_schematics ctxt (map Thm.prop_of rules);
    val ctxt2 =
      ctxt1 |> note_call_simpset (Simplifier.simpset_of ctxt1) |> keep_contextual_simpset;
    val frozen = map freeze rules;
    val cprems = Thm.cprems_of (hd frozen);
    val asms = map Thm.assume cprems;
    val joined =
      Conjunction.intr_balanced (map (fn rule => Drule.implies_elim_list rule asms) frozen)
      |> Drule.implies_intr_list cprems;
    val walked =
      premises_in_turn
        {hold = fn prem => assume [prem], ready = K I, premise = K Conv.all_conv,
         conclusion = fn ctxt' =>
          Conjunction.convs (Conv.binop_conv (side_conv (walk_context ctxt')))}
        (fn () =>
          ctxt2
          |> Simplifier.del_mksimps_handler normalize_handler_name
          |> Concept.put_slot Concept.No_Table)
        ctxt2 joined;
  in
    Conjunction.elim_balanced (length frozen) (Drule.implies_elim_list walked asms)
    |> map (Drule.implies_intr_list cprems #> thaw_thm)
  end;

(*a theorem with a hypothesis that is no assumption of the context: a premise that the
  simplifier has assumed, not a fact of the proof*)
fun assumed_by_simplifier ctxt th =
  (case Thm.hyps_of th of
    [] => false
  | hyps =>
      let val assms = map Thm.term_of (Assumption.all_assms_of ctxt)
      in exists (fn h => not (member (op aconv) assms h)) hyps end);

(*what normalized_rules does with a rule: keeps it, rewrites it by the steps without premises
  (then walks it where that brings a conditional view), or walks it*)
datatype rule_plan = Keep | Pass | Walk;

(*The rules that the mksimps function makes of a theorem, each side of each rule by side_conv:
  that is the form that simp has given a term when it tries its rules there, since it rewrites
  the subterms first and tries the rules before the selector simproc.  So a left side meets a
  goal that simp has rewritten, also where simp leaves the branches of if and case as they are
  written until the condition is decided; a right side is what simp would rewrite it to.  The
  steps are those of the selector simproc without premises, by the switch (normalize_step).  A
  rule that a walk may take is walked (walked) where a conditional view occurs in its conclusion
  (has_conditional_view), or in what the steps without premises make of it, so that steps with
  premises are taken where ctxt proves their condition under the premises of the rule, which
  assume assumes: a rule with premises, and one without that has no schematic variables; neither
  where it is made of a premise that the simplifier assumed, which simp simplifies itself except
  under (no_asm_simp).  None where nothing changes, without a run of simp where no rule is walked
  and no step without premises applies (unconditional_change).  A rule whose two sides become one
  term states what the equations of this layer give: it stays as it is written.  A rule of which
  the simpset takes nothing as it is written (Simplifier.mk_rrules without this handler), such as
  one that a condition of its own gives, stays as it is written, so that the simpset leaves it
  out as it does without the handler*)
fun normalized_rules assume ctxt th =
  let val thy = Proof_Context.theory_of ctxt in
    if not (has_normalize_redex thy (Thm.concl_of th)) then NONE
    else
      let
        val rules = #1 (Simplifier.get_mksimps_context ctxt th ctxt);
        fun is_eq rule =
          (case Thm.concl_of rule of
            Const (\<^const_name>\<open>Pure.eq\<close>, _) $ _ $ _ => true
          | _ => false);
        fun may_walk rule =
          not (assumed_by_simplifier ctxt rule) andalso
            (not (Thm.no_prems rule) orelse Term.maxidx_of_term (Thm.prop_of rule) < 0);
        fun conditional rule = has_conditional_view thy (Thm.concl_of rule);
        fun plan rule =
          if not (is_eq rule) then Keep
          else if may_walk rule andalso conditional rule then Walk
          else if unconditional_change thy (Thm.concl_of rule) then Pass
          else Keep;
        val without =
          Lazy.lazy (fn () => Simplifier.del_mksimps_handler normalize_handler_name ctxt);
        fun says_nothing rule =
          not (Thm.no_prems rule) andalso null (Simplifier.mk_rrules (Lazy.force without) rule);
        fun plan' rule =
          (case plan rule of Keep => Keep | p => if says_nothing rule then Keep else p);
        val plans = map plan' rules;
      in
        if forall (fn Keep => true | _ => false) plans then NONE
        else
          let
            val ctxt' = Lazy.lazy (fn () => normalize_context ctxt);
            (*a rule: NONE where it is walked, else what the steps without premises make of it*)
            fun first_pass (rule, Keep) = SOME rule
              | first_pass (_, Walk) = NONE
              | first_pass (rule, Pass) =
                  let
                    val rule' =
                      Conv.fconv_rule
                        (Conv.concl_conv ~1 (Conv.binop_conv (side_conv (Lazy.force ctxt')))) rule;
                  in if may_walk rule andalso conditional rule' then NONE else SOME rule' end;
            val passed = map first_pass (rules ~~ plans);
            (*the rules walked, by their numbers, each group with the same premises walked once:
              rules of one theorem have several premises of their own only where the mksimps
              function splits a bounded quantifier (Ball)*)
            val walked_rules =
              map_index I (rules ~~ passed)
              |> map_filter (fn (i, (rule, NONE)) => SOME (i, rule) | _ => NONE)
              |> partition_eq (eq_list (op aconv) o apply2 (Thm.prems_of o #2))
              |> maps (fn group => map #1 group ~~ walked assume ctxt (map #2 group));
            fun normal (i, (rule, pass)) =
              let
                val rule' =
                  (case pass of
                    SOME rule' => rule'
                  | NONE => the (AList.lookup (op =) walked_rules i));
              in
                if is_eq rule' andalso op aconv (Logic.dest_equals (Thm.concl_of rule'))
                then rule else rule'
              end;
            val rules' = map_index normal (rules ~~ passed);
          in
            if eq_list Thm.eq_thm_prop (rules, rules') then NONE
            else SOME (rules', ctxt)
          end
      end
  end;

(*The handler of normalized_rules, the premises of a rule assumed by assume; concept_fact.ML
  puts it in the simpset of the theory.  In the simpset only: in the selector Simpset it would
  rewrite the rules of that simpset by themselves.  Not kept by clear_simpset: without the
  selector simproc, as in simp only:, a rule meets the goal as written.  It also gets every
  premise that simp assumes, at every call of simp, and facts that use an assumption of their
  context; those that assumption destruction takes apart reach it through the handler
  "concept", which gives the rules of the handlers after it: hence the priority below that of
  "concept"*)
fun normalize_handler assume =
  (normalize_handler_name,
    Simplifier.make_mksimps_handler
     {patterns =
       [HOLogic.mk_Trueprop (Free ("P", HOLogic.boolT)),
        Logic.mk_equals (Free ("x", TFree ("'a", [])), Free ("y", TFree ("'a", [])))],
      priority = ~2, kept_by_clear_simpset = false, handler = normalized_rules assume});


(** text that reads back **)

(*the schematic mode, whatever the mode of the context: a schematic variable that the context
  binds, such as ?thesis, is read as its binding, any other as the term's own*)
val schematic_mode = Proof_Context.set_mode Proof_Context.mode_schematic;

(*the text of t by a printer of Roundtrip_Syntax, which read_text reads back to t in this
  context; but a variable of t that the context binds would be read as its binding, so such
  variables get indexes that neither the context binds nor t has.  NONE: no text reads back*)
fun text_of string_of ctxt t =
  let
    val binds = Variable.binds_of ctxt;
    val idx = Vartab.fold (Integer.max o #2 o #1) binds (Term.maxidx_of_term t) + 1;
    fun apart (u as Var ((x, i), T)) =
          if Vartab.defined binds (x, i) then Var ((x, idx + i), T) else u
      | apart u = u;
  in Option.map #2 (string_of (schematic_mode ctxt) (Term.map_aterms apart t)) end;

(*what a text of text_of, or one that a user writes, reads to: by the reader of Roundtrip_Syntax,
  else by the system's, whose error is the one reported*)
fun read_text roundtrip system ctxt text =
  (case roundtrip (schematic_mode ctxt) text of
    SOME t => t
  | NONE => system (schematic_mode ctxt) text);


(** selector equations by name **)

(*the equation that the selector simprocs give on t, with its premises concept _; else that
  between an instance and a source of its own type*)
fun selector_equation ctxt t =
  let val ct = Thm.cterm_of ctxt t in
    (case selector_proc ctxt ct of
      SOME th => SOME (HOLogic.mk_obj_eq th)
    | NONE => source_equation_cterm ctxt ct)
  end;

(*the equation named by a term, its right side rewritten by the selector Simpset, so that a
  field read in several steps is one equation; the variables that the context does not fix
  are schematic*)
fun named_equation ctxt t =
  let
    val ctxt' = Proof_Context.augment t ctxt;
    fun onward th =
      Conv.fconv_rule (Conv.concl_conv (Thm.nprems_of th)
        (HOLogic.Trueprop_conv (Conv.arg_conv (selector_conv ctxt')))) th;
  in
    (case selector_equation ctxt' t of
      SOME th => Drule.zero_var_indexes (singleton (Variable.export ctxt' ctxt) (onward th))
    | NONE => error ("No selector equation for " ^ quote (Syntax.string_of_term ctxt t)))
  end;

(*the structure t of a fact ... ==> C t or ... ==> C t = _*)
fun fact_structure thy th =
  let
    fun argument (_ $ t) = if is_some (owner_of_type thy (fastype_of t)) then SOME t else NONE
      | argument _ = NONE;
  in
    (case try (HOLogic.dest_Trueprop o Thm.concl_of) th of
      SOME (Const (\<^const_name>\<open>HOL.eq\<close>, _) $ lhs $ _) =>
        if fastype_of lhs = HOLogic.boolT then argument lhs else NONE
    | SOME t => argument t
    | NONE => NONE)
  end;

(*f t as Isabelle reads an application: an f that does not fit t is a type error*)
fun applied ctxt f t =
  Syntax.check_term (Proof_Context.set_mode Proof_Context.mode_pattern ctxt)
    (Term.map_types Type_Infer.paramify_vars f $ t);

(*on a fact C t the equation of the given selector on t; in [[...]] that of the given term, which
  is read as read_text reads it, so that the trigger's names read back*)
val _ =
  Theory.setup
    (Attrib.define_global \<^binding>\<open>concept_selector\<close>
      (fn src =>
        Attrib.attribute_syntax
          (Scan.lift (Parse.input Parse.embedded) >> (fn source =>
            Thm.rule_attribute [] (fn context => fn th =>
              let
                val ctxt = Context.proof_of context;
                val thy = Proof_Context.theory_of ctxt;
                val text = Syntax.implode_input source;
              in
                if Thm.is_dummy th then
                  named_equation ctxt
                    (read_text Roundtrip_Syntax.read_term Syntax.read_term ctxt text)
                else
                  (case fact_structure thy th of
                    SOME t =>
                      named_equation ctxt
                        (applied ctxt (Proof_Context.read_term_pattern ctxt text) t)
                  | NONE =>
                      error ("Not a concept fact: " ^
                        quote (Syntax.string_of_term ctxt (Thm.prop_of th)) ^
                        Position.here (#2 (Token.name_of_src src)) ^ "\n" ^
                        "The expected form is \"C t\", such as \"group int.group\""))
              end)))
          src)
      "the equation of a selector on a structure" #> snd);


(** the fact trigger of Sledgehammer **)

fun has_simproc ctxt c = not (null (kind_arities (Proof_Context.theory_of ctxt) c));

(*the entries of the selector Simpset (with_heads) whose left side may match t, a term with a
  constant at its head, or that head applied to the first arguments of t: the simplifier rewrites
  the function part of an application.  Read off the constant at the head with its type, and the
  left side with Term.could_unify on t cut to as many arguments, every constant of the left side
  being in the cut term, at an instance of its type there*)
fun entries_at thy heads t =
  (case Term.strip_comb t of
    (h as Const (c, T), args) =>
      Symtab.lookup_list heads c |> filter (fn (U, _, (lhs, k)) =>
        Sign.typ_instance thy (T, U) andalso
        let val u = list_comb (h, take k args) in
          Term.could_unify (lhs, u) andalso
          forall (within thy (Term.add_consts u [])) (Term.add_consts lhs [])
        end)
  | _ => []);

(*f folded over the terms with a constant at their head that a rewrite of t, a beta-normal term,
  may start at: under abstractions, each application with a constant at its head, then its
  arguments*)
fun fold_constant_heads f (Abs (_, _, t)) = fold_constant_heads f t
  | fold_constant_heads f t =
      let val (h, args) = Term.strip_comb t
      in (if is_Const h then f t else I) #> fold (fold_constant_heads f) args end;

(*False only where no entry of the selector Simpset rewrites t at its head (at t, or at its head
  applied to its first arguments), its arguments being as they stand.  A view at the head: the
  theory has neither a source nor a projection equation for t, by the lookups of the selector
  simproc itself (where it has a source, the rewrite still waits for the premises of the source
  equation: that counts as may), and no other entry has a left side that may match there.  Any
  other head: no entry has a left side that may match there.  True where some left side has no
  constant at its head*)
fun may_rewrite_at_head ctxt t =
  (case (selector_heads ctxt, Term.head_of t) of
    (NONE, _) => true
  | (SOME {heads, ...}, Const (c, _)) =>
      let
        val thy = Proof_Context.theory_of ctxt;
        val is_view = (case get_kind thy c of SOME (View_Const _) => true | _ => false);
      in
        entries_at thy heads t |> exists (fn (_, origin, _) =>
          not (is_view andalso origin = Selector_Simproc)) orelse
        is_view andalso (is_some (source_at thy t) orelse is_some (projection_equation_at thy t))
      end
  | (SOME _, _) => false);

(*False only where what the selector Simpset makes of t does not depend on the context.  That is:
  no instance constant of t has a source, whose equation has premises; and at no term of
  fold_constant_heads on t beta-normalized, as simp has it, may a left side match, as
  may_rewrite_at_head reads it, of a rewrite rule with premises, of a procedure other than the
  selector simprocs, which may read the context, or of a congruence rule under which the
  simplifier assumes, since what it assumes of t may become a rule with premises.  True where
  some left side has no constant at its head*)
fun may_depend_on_context ctxt t =
  (case selector_heads ctxt of
    NONE => true
  | SOME {heads, ...} =>
      let
        val thy = Proof_Context.theory_of ctxt;
        fun dependent (Rule {premises}) = premises
          | dependent Selector_Simproc = false
          | dependent (Procedure _) = true
          | dependent (Congruence {assumes}) = assumes;
      in
        t |> Term.exists_Const (fn (c, _) =>
          (case get_instance_entry thy c of
            SOME {sources, ...} => not (null sources)
          | NONE => false)) orelse
        fold_constant_heads cons (Envir.beta_norm t) [] |> exists (fn u =>
          exists (dependent o #2) (entries_at thy heads u))
      end);

(*a structure term as the selector Simpset writes it, as the search rewrites the one of a goal*)
fun selector_form ctxt u =
  if may_rewrite ctxt u then
    let val {context, fix, thaw, ...} = fix_schematics ctxt [u] in
      selector_conv context (Thm.cterm_of context (fix u))
      |> Thm.rhs_of |> Thm.term_of |> thaw |> Envir.beta_eta_contract
    end
  else u;

(*Whether the skeleton of a structure term is a variable: the term is neither an instance
  applied to all its parameters nor a view applied to one structure.  It is asked through
  dest_head, by which skeleton and the selector simprocs take a structure term apart: so a
  free or schematic variable, a constant that is no instance, an application of such a
  constant, and an instance applied to another number of arguments than it has parameters*)
fun skeleton_is_variable thy t = is_none (dest_head thy t);

fun is_instance ctxt = is_some o get_instance_entry (Proof_Context.theory_of ctxt);

(*Sledgehammer uses free variables for subgoal parameters.  Make those not fixed by the
  context schematic at the same fresh index i throughout the goal.*)
fun schematic_params ctxt i =
  Term.map_aterms
    (fn a as Free (x, T) => if Variable.is_fixed ctxt x then a else Var ((x, i), T) | a => a);

(*Fold over the subterms other than abstractions that satisfy pred, making their loose
  bound variables schematic above the index of the subgoal parameters.*)
fun fold_goal_subterms ctxt pred f ts =
  let
    val i = fold Term.maxidx_term ts ~1 + 1;
    val params = schematic_params ctxt i;
    fun schematic Ts =
      params #> curry subst_bounds (map_index (fn (k, (x, T)) => Var ((x, i + k + 1), T)) Ts);
    fun at Ts u = if pred u then f (schematic Ts u) else I;
    fun walk Ts (u as t $ a) = at Ts u #> walk Ts t #> walk Ts a
      | walk Ts (Abs (x, T, b)) = walk ((x, T) :: Ts) b
      | walk Ts u = at Ts u;
  in fold (walk []) ts end;

(*the applications in the terms of a goal on which a selector simproc may give an equation, and
  the instances; the terms in their order, in each an application before its parts*)
fun redexes ctxt ts =
  let
    fun interesting (u as _ $ _) =
          (case Term.head_of u of
            Const (c, _) => has_simproc ctxt c orelse is_instance ctxt c
          | _ => false)
      | interesting (Const (c, _)) = is_instance ctxt c
      | interesting _ = false;
  in rev (fold_goal_subterms ctxt interesting cons ts []) end;

(*for the constants that became relevant: a constant with a simproc applied to an instance or a
  view, the arguments of these schematic; and such an instance alone*)
fun pairs ctxt news rels =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun inner c =
      (case head_of thy c of
        NONE => NONE
      | SOME head =>
          let
            val f = Logic.varify_global (const_of thy c);
            val names =
              (case head of
                Instance_Head {params, ...} => map (#1 o dest_Free) params
              | _ => ["S"]);
            val Ts = take (length names) (binder_types (fastype_of f));
          in SOME (c, list_comb (f, map2 (fn x => fn T => Var ((x, 0), T)) names Ts)) end);
    val inners = map_filter inner rels;
    val new = member (op =) news;
    fun pair f (c, w) =
      if new f orelse new c
      then (SOME (app thy (const_of thy f) w) handle Type.TYPE_MATCH => NONE)
      else NONE;
  in
    maps (fn f => map_filter (pair f) inners) (filter (has_simproc ctxt) rels) @
    map_filter (fn (c, w) => if new c andalso is_instance ctxt c then SOME w else NONE) inners
  end;

(*an equation as a candidate of MePo by a name that reads back to it*)
fun named_candidate name th =
  {name = K name, thm = Lazy.value th, prop = Thm.prop_of th,
   stature = (ATP_Problem_Generate.Global, ATP_Problem_Generate.Simp), apart = NONE};

(*the name x.f of t, the read of a field of an instance x that has a name (named_fields), with
  its theorem, where the context has a fact of that name: the name of x as a fact name with the
  path f of the field*)
fun field_fact ctxt t =
  let val thy = Proof_Context.theory_of ctxt in
    (case instance_field thy t of
      SOME (inst as {concept, ...}, x, j, _) =>
        (case field_fact_name thy inst j of
          SOME fact =>
            if read_field thy concept j x aconv t andalso
              Facts.defined (Proof_Context.facts_of_fact ctxt fact) fact
            then
              let val text = #2 (Proof_Context.markup_extern_fact ctxt fact) in
                (case try (Sledgehammer_Util.thms_of_name ctxt) text of
                  SOME [th] => SOME (text, th)
                | _ => NONE)
              end
            else NONE
        | NONE => NONE)
    | NONE => NONE)
  end;

(*a term as a candidate of MePo: by the name x.f of field_fact, where concept_selector gives no
  equation on the term or the same theorem, up to the names of its schematic variables; else by
  concept_selector, where a text of the term reads back and the name written with it denotes an
  equation*)
fun candidate ctxt t =
  let
    val by_selector =
      text_of Roundtrip_Syntax.string_of_term ctxt t |> Option.mapPartial (fn text =>
        let val name = "[[concept_selector " ^ Symbol_Pos.quote_string_qq text ^ "]]" in
          (case try (Sledgehammer_Util.thms_of_name ctxt) name of
            SOME [th] => SOME (name, th)
          | _ => NONE)
        end);
    val chosen =
      (case (field_fact ctxt t, by_selector) of
        (SOME named, NONE) => SOME named
      | (SOME (named as (_, th)), SOME (selected as (_, th'))) =>
          SOME (if Thm.equiv_thm (Proof_Context.theory_of ctxt) (th, th') then named else selected)
      | (NONE, selected) => selected);
  in Option.map (uncurry named_candidate) chosen end;

val _ =
  Theory.setup (Context.theory_map (Sledgehammer_MePo.add_trigger "concept_selector"
    (fn {ctxt, hyp_ts, concl_t, new_consts, rel_consts, accepted, ...} =>
      if exists (fn c => has_simproc ctxt c orelse is_instance ctxt c) new_consts then
        (*the terms of the goal before the first round; the pairs in every round.  Each term
          once up to the names of its variables, the first as written*)
        ((if null accepted then redexes ctxt (concl_t :: hyp_ts) else []) @
          pairs ctxt new_consts (Symtab.keys rel_consts))
        |> distinct (op aconv o apply2 Sledgehammer_Fact.normalize_vars)
        |> map_filter (candidate ctxt)
      else [])));


(** sealed definitions **)

(*a binding that no input can reach: a fresh scope that no naming has entered*)
fun hidden b = Binding.restricted (SOME (true, Binding.new_scope ())) (Binding.concealed b);

(*inside the segment of names of a concept that holds what exposes its representation*)
val inside = Binding.qualify_name true (Binding.name "representation");

(*the sealed definition of the constant declared with binding x: in that segment after x's
  qualifiers, so that it is no user name and no other sealed name*)
fun sealed_def x =
  hidden
    (Binding.qualify_name true (Binding.map_name (K "representation") x)
      (Binding.name_of x ^ "_def"));

(*the constant x :: T and its sealed definition x == rhs, under the current naming*)
fun define_sealed (x, T) rhs =
  Sign.declare_const_global ((x, T), NoSyn)
  #-> (fn c => Global_Theory.add_def (sealed_def x, Logic.mk_equals (c, rhs)) #>> pair c);


(** declaring a concept **)

(*an item of a header after the major parent: a field, or a parent with a qualifier and its
  where clauses, each a path with positions and the source of its right-hand side*)
datatype item =
  Field of binding * typ
| View of {qualifier: binding, parent: parent, where_: ((string * Position.T) list * string) list};

fun item_types (Field (_, T)) = [T]
  | item_types (View {parent = (Ts, _), ...}) = Ts;

(*the views of major parents are registered as coercions*)
val major_view_coercions =
  Config.declare_bool ("concept_major_view_coercions", \<^here>) (K true);


(* types *)

(*the representation of a type, a typedef over a balanced tuple of the first component and the
  fields: only the declaration of the type knows it*)
local

val layerT = Balanced_Tree.make HOLogic.mk_prodT;
val mk_layer = Balanced_Tree.make HOLogic.mk_prod;

in

(*concept b with a type of its own, entered: the fields are named or anonymous (empty binding);
  a named field is the constant C.f; items as in the entry*)
fun add_type b args parent bfields items thy0 =
  let
    val name = Sign.full_name thy0 b;
    val qualified = Sign.qualified_path true b;
    val Ts = map snd bfields;
    val firstT = (case parent of NONE => HOLogic.boolT | SOME p => value_type thy0 p);
    (*the fields of the major parent come before those of this type*)
    val inherited = (case parent of NONE => 0 | SOME p => length (flat_fields thy0 p));
    val n = length Ts + 1;
    val repT = layerT (firstT :: Ts);

    (* the type *)
    val {Rep_name = Rb, Abs_name = Ab, type_definition_name = Tb} = Typedef.default_bindings b;
    val ((tyco, ({Rep_name, Abs_name, ...},
        {Abs_inverse, Rep_inverse, Abs_cases, Rep_cases, Abs_induct, Rep_induct, ...})), thy1) =
      thy0
      |> Typedef.add_typedef_global {overloaded = false} (b, args, NoSyn) (HOLogic.mk_UNIV repT)
        (SOME {Rep_name = hidden Rb, Abs_name = hidden Ab, type_definition_name = hidden Tb})
        (fn ctxt => resolve_tac ctxt @{thms UNIV_witness} 1);
    (*typedef registers its cases and induct rules with Induct: take them out again*)
    val thy1 = thy1
      |> Context.theory_map
       (fold (Thm.attribute_declaration Induct.cases_del) [Abs_cases, Rep_cases] #>
        fold (Thm.attribute_declaration Induct.induct_del) [Abs_induct, Rep_induct]);
    val T = Type (tyco, map TFree args);
    val abs = Const (Abs_name, repT --> T);
    val rep = Const (Rep_name, T --> repT);
    val r = Free ("r", T) and r' = Free ("r'", T);
    val xs = map_index (fn (i, U) => Free ("x" ^ string_of_int i, U)) (firstT :: Ts);

    (* the constructor *)
    val ((constructor, constructor_def), thy2) = thy1
      |> qualified
      |> define_sealed (hidden (inside "constructor"), (firstT :: Ts) ---> T)
          (fold_rev lambda xs (abs $ mk_layer xs))
      ||> Sign.restore_naming thy1;
    val projs = Balanced_Tree.dest (fn t => (HOLogic.mk_fst t, HOLogic.mk_snd t)) n (rep $ r);

    (* the view of the major parent, and an accessor constant for each field, with their sealed
      definitions; the accessors of the anonymous fields are hidden *)
    val (view, thy3) =
      (case parent of
        NONE => (NONE, thy2)
      | SOME (_, P) =>
          thy2
          |> qualified
          |> define_sealed (Binding.name (Long_Name.base_name P), T --> firstT)
              (lambda r (hd projs))
          |>> SOME
          ||> Sign.restore_naming thy2);
    (*the composite names: for each chain of two or more views up the major chain, named as its
      outermost view, an abbreviation that reading expands in every mode, that of an
      abbreviation too, and printing never folds*)
    val thy3 =
      (case (parent, view) of
        (SOME _, SOME (v, _)) =>
          thy3
          |> qualified
          |> fold (fn u =>
              Sign.add_abbrev Print_Mode.internal
                (Binding.name (chain_name u), Logic.varify_types_global (lambda r u))
              #-> (fn (c, _) => register (dest_Const_name c) Composite_Name))
            (up_major_chain thy3 (v $ r))
          |> Sign.restore_naming thy3
      | _ => thy3);
    val bindings =
      map_index (fn (i, (x, _)) =>
        if Binding.is_empty x then hidden (inside ("leaf" ^ string_of_int i)) else x) bfields;
    val (accs_defs, thy4) = thy3
      |> qualified
      |> fold_map (fn (x, (proj, U)) => define_sealed (x, T --> U) (lambda r proj))
        (bindings ~~ (tl projs ~~ Ts))
      ||> Sign.restore_naming thy3;
    val (accs, acc_defs) = split_list accs_defs;

    (* the instance of the class: the predicate reads the hidden field, through the view of the
      major parent where there is one *)
    val concept_rhs =
      (case view of NONE => hd projs | SOME (v, _) => mk_concept (v $ r));
    val (concept_def, thy5) = thy4
      |> Class.instantiation ([tyco], args, \<^sort>\<open>concept\<close>)
      |> `(fn lthy => Syntax.check_term lthy (mk_prop_eq (mk_concept r, concept_rhs)))
      |-> (fn eq =>
        Specification.definition {verbose = false} NONE [] []
          ((hidden (Binding.name ("concept_" ^ Binding.name_of b ^ "_def")), []), eq))
      |> (fn ((_, (_, th)), lthy) =>
        Class.prove_instantiation_exit_result Morphism.thm
          (fn ctxt => fn _ => Class.intro_classes_tac ctxt []) th lthy);
    val thy5 = Sign.hide_const true (Axclass.param_of_inst thy5 (concept_const, tyco)) thy5;

    (*what reads the first component, and its definition first == %r. ...*)
    val (first, first_def) =
      (case view of
        NONE =>
          (Const (concept_const, T --> HOLogic.boolT), Drule.abs_def (mk_meta_eq concept_def))
      | SOME (v, def) => (v, def));

    (*The theorems are derived from the definitions by inference: the representation leaves
      this function in no theorem's statement*)
    val cert = Thm.global_cterm_of thy5;
    val beta = Thm.beta_conversion true;
    val [fst_eq, snd_eq, collapse_eq, abs_inverse, rep_inverse] =
      map mk_meta_eq
        (@{thms fst_conv snd_conv prod.collapse} @ [Abs_inverse OF @{thms UNIV_I}, Rep_inverse]);
    fun projection select p =
      Thm.apply (cert (select (HOLogic.dest_prodT (Thm.typ_of_cterm p)))) p;
    val fst_of = projection (fn (A, B) => \<^Const>\<open>fst A B\<close>);
    val snd_of = projection (fn (A, B) => \<^Const>\<open>snd A B\<close>);
    (*c t == b[t], by c == %r. b*)
    fun unfolded def = Conv.fun_conv (Conv.rewr_conv def) then_conv beta;
    (*the constructor on its arguments == Abs on their tuple*)
    fun head_conv conv ct =
      (case Thm.term_of ct of _ $ _ => Conv.fun_conv (head_conv conv) ct | _ => conv ct);
    val constructed = head_conv (Conv.rewr_conv constructor_def) then_conv beta;
    (*an equation over the variables xs as a theorem of the theory.  All variables are generalized
      in one pass: Drule.export_without_context takes them one at a time, at a cost of the square
      of their number for each equation*)
    val export =
      Thm.adjust_maxidx_thm ~1 #>
      Thm.generalize (Names.make_set (map #1 args), Names.make_set (map (#1 o dest_Free) xs)) 0 #>
      Thm.strip_shyps #>
      Thm.close_derivation \<^here>;

    (* what first and the accessors read of the constructor on its arguments *)
    val whole = list_comb (constructor, xs);
    val reads =
      let
        (*from p == a pair: the projection of p == that component of the pair*)
        fun component select rule th =
          (Conv.arg_conv (K th) then_conv Conv.rewr_conv rule) (select (Thm.lhs_of th));
        val tuple =
          (Conv.arg_conv constructed then_conv Conv.rewr_conv abs_inverse) (cert (rep $ whole));
        (*each projection of the representation == its component, taken apart as the tuple
          was made*)
        val components =
          Balanced_Tree.dest
            (fn th => (component fst_of fst_eq th, component snd_of snd_eq th)) n tuple;
      in
        @{map 3} (fn def => fn acc => Thm.transitive (unfolded def (cert (acc $ whole))))
          (first_def :: acc_defs) (first :: accs) components
      end;
    val convs = map export reads;

    (* surjectivity: every value is the constructor on what first and the accessors read of it *)
    val surjective_at_r =
      let
        (*from l == fst p and l' == snd p: (l, l') == p*)
        fun paired (left, right) =
          let
            val (A, B) = apply2 (Thm.typ_of_cterm o Thm.rhs_of) (left, right);
            val pair =
              Thm.combination (Drule.arg_cong_rule (cert (HOLogic.pair_const A B)) left) right;
          in Thm.transitive pair (Conv.rewr_conv collapse_eq (Thm.rhs_of pair)) end;
        (*the tuple of the projections of the representation == the representation, put
          together as the tuple was made*)
        val collapsed =
          Balanced_Tree.dest (fn p => (fst_of p, snd_of p)) n (cert (rep $ r))
          |> map Thm.reflexive |> Balanced_Tree.make paired;
        val applied =
          fold2 (fn def => fn acc => fn th => Thm.combination th (unfolded def (cert (acc $ r))))
            (first_def :: acc_defs) (first :: accs) (Thm.reflexive (cert constructor));
        fun then_at conv th = Thm.transitive th (conv (Thm.rhs_of th));
      in
        applied
        |> then_at constructed
        |> then_at (Conv.arg_conv (K collapsed))
        |> then_at (Conv.rewr_conv rep_inverse)
      end;

    (* equality: equal first components and equal fields give equal values *)
    val equality =
      let
        val prems = map (fn acc => cert (mk_prop_eq (acc $ r, acc $ r'))) (first :: accs);
        val surjective_at_r' =
          Thm.forall_elim (cert r') (Thm.forall_intr (cert r) surjective_at_r);
        val same =
          fold (fn prem => fn th => Thm.combination th (mk_meta_eq (Thm.assume prem))) prems
            (Thm.reflexive (cert constructor));
      in
        Thm.transitive (Thm.symmetric surjective_at_r) (Thm.transitive same surjective_at_r')
        |> HOLogic.mk_obj_eq
        |> fold_rev Thm.implies_intr prems
        |> Drule.export_without_context
      end;

    val fields = map2 (fn ((x, U), acc) => fn conv =>
        {name = if Binding.is_empty x then NONE else SOME (dest_Const_name acc), typ = U,
         acc = acc, conv = store conv})
      (bfields ~~ accs) (tl convs);
    (*what the predicate reads of the constructor on its arguments: the hidden field, or the
      predicate of the major parent's value*)
    val concept_conv =
      (case view of
        NONE => hd convs
      | SOME _ =>
          (Conv.rewr_conv (mk_meta_eq concept_def) then_conv Conv.arg_conv (K (hd reads)))
            (cert (mk_concept whole))
          |> export);
    val layer: layer =
     {tyco = tyco, constructor = constructor, first = first, first_conv = store (hd convs),
      concept_conv = store concept_conv, fields = fields, equality = store equality};
    (*the view of the major parent keeps the hidden field*)
    val major =
      (case (parent, view) of
        (SOME p, SOME (v, _)) =>
          SOME {name = dest_Const_name v, parent = p,
            concept_eq = store (concept_def RS @{thm sym})}
      | _ => NONE);
  in
    thy5
    (*code generation: the constructor; what first and the accessors read of it, and the
      predicate through the view of the major parent, are code equations.  Those of the
      constructor are given as meta equations: Code runs the simplifier on the whole of any other*)
    |> Code.declare_datatype_global [dest_Const constructor]
    |> Code.declare_default_eqns_global
      (map (rpair true) (convs @ (if is_some view then [concept_def] else [])))
    |> put_entry {name = name, args = args, parent = parent, owner = name, layer = SOME layer,
        scheme = T, major = major, views = [], items = items}
    |> register (dest_Const_name constructor) (Constructor name)
    |> fold (fn (k, {name = x, acc, ...}: field) =>
          register (dest_Const_name acc)
            (if is_some x then Field_Sel (inherited + k) else Anon_Sel (inherited + k)))
        (map_index I fields)
    (*the view of the major parent: concept (C.P ?S) is rewritten to concept ?S*)
    |> (case view of
        SOME (v, _) =>
          register (dest_Const_name v) (View_Const {concept = name, major = true}) #>
          Context.theory_map (add_selector_simps [concept_def RS @{thm sym}]) #>
          Config.get_global thy5 major_view_coercions ?
            Context.theory_map (Subtyping.add_coercion v)
      | NONE => I)
  end;

end;


(* equality as users see it *)

(*for a concept that owns a type, whose views are defined: concept ?x ==> concept ?y ==> what
  stands for each field along the major chain agrees, the root's first ==> ?x = ?y.  A named
  field stands for itself, an anonymous one is compared by the view holding it as a whole*)
fun add_equality name thy =
  (case the_entry thy name of
    {layer = SOME _, args, scheme = T, ...} =>
      let
        val p = (map TFree args, name);
        val x = Free ("x", T) and y = Free ("y", T);
        fun same f = mk_prop_eq (f x, f y);
        val fields = flat_fields thy p;
        fun compared (k, {name = SOME _, ...}: flat_field) = read_field thy p k
          | compared (k, _) =
              let val (_, views, _, _) = holder thy p k in view_at thy p views end;
        val hold = map (HOLogic.mk_Trueprop o mk_concept) [x, y];
        val prems = hold @ distinct (op aconv) (map (same o compared) (map_index I fields));
        val th =
          Goal.prove_sorry_global thy ["x", "y"] prems (mk_prop_eq (x, y))
            (fn {context = ctxt, prems = facts} =>
              let
                fun fact prop = the (find_first (fn th => Thm.prop_of th aconv prop) facts);
                (*the accessor of a field agrees on both sides: an anonymous field of both is that
                  field of the view holding it, which agrees*)
                fun agrees k _ =
                  (case nth fields k of
                    {name = SOME _, ...} => SOME (fact (same (read_field thy p k)))
                  | {acc, owner, ...} =>
                      let
                        val (_, views, parent, r) = holder thy p k;
                        fun at z =
                          HOLogic.mk_obj_eq (Thm.symmetric
                            (folded ctxt (Thm.cterm_of ctxt (app_at thy owner acc z))));
                      in
                        SOME
                          (through ctxt (read_field thy parent r) (at x, at y)
                            (fact (same (view_at thy p views))))
                      end);
                val [cx, cy] = map fact hold;
              in resolve_tac ctxt [the (by_fields ctxt agrees (x, y) (cx, cy))] 1 end);
      in put_equality name th thy end
  | _ => thy);


(* checks of the declaration *)

fun check_parent thy cname (Ts, name) =
  let
    val bname = Long_Name.base_name name;
    val args =
      (case get_entry thy name of
        SOME {args, ...} => args
      | NONE => error ("Unknown parent concept " ^ quote bname ^ " in concept " ^ quote cname));
    val _ = length Ts = length args orelse
      error ("Bad number of type arguments for parent concept " ^ quote bname ^ " in concept " ^
        quote cname ^ ": " ^ string_of_int (length Ts) ^ " given, " ^
        string_of_int (length args) ^ " expected");
    val _ = (Ts ~~ args) |> List.app (fn (T, (a, S)) =>
      if Sign.of_sort thy (T, S) then ()
      else
        error ("Ill-sorted type " ^ quote (pretty_parent thy (Ts, name)) ^ " in concept " ^
          quote cname ^ ": " ^ Syntax.string_of_typ_global thy T ^ " does not have sort " ^
          Syntax.string_of_sort_global thy S ^ ", as the type parameter " ^ a ^ " of " ^
          quote bname ^ " requires"));
  in () end;

(*type variables in the declaration of the concept cname that are no type parameters of it*)
fun extra_type_variables_message cname extra =
  "Extra " ^ plural extra "type variable" ^ " " ^ commas (map #1 extra) ^
    " in concept " ^ quote cname ^
    ": every type variable must be a type parameter of the concept";

fun extra_type_variables cname extra = error (extra_type_variables_message cname extra);

(*before any constant is declared*)
fun check_declaration thy b args parent items =
  let
    val cname = Binding.name_of b;
    val name = Sign.full_name thy b;
    val _ = is_none (get_entry thy name) orelse
      error ("Duplicate definition of concept " ^ quote cname);
    val _ = Option.app (check_parent thy cname) parent;
    (*the naming rules, which keep the names on a view apart: its fields, and the names of the
      concepts on its major chain, which paths of where clauses name too*)
    val chain_names =
      (case parent of NONE => [] | SOME p => map (Long_Name.base_name o #2) (major_chain thy p));
    val inherited = (case parent of NONE => [] | SOME p => children thy p);
    val at_concept = quote cname ^ Position.here (Binding.pos_of b);
    val _ = cname <> "others" orelse
      error ("Illegal concept name " ^ at_concept ^ ": this name is reserved");
    val _ = not (member (op =) chain_names cname) orelse
      error ("You cannot name a concept as " ^ at_concept ^ " as this name is reserved for its " ^
        cname ^ " part\nPlease use a different name");
    val _ =
      (case AList.lookup (op =) inherited cname of
        SOME (_, (_, d)) =>
          error ("You cannot name a concept as " ^ at_concept ^
            " as it inherits a component of this name from the concept " ^
            quote (Long_Name.base_name d) ^ "\nPlease use a different name, for example " ^
            quote (cname ^ "_struct"))
      | NONE => ());
    val names = items |> map (fn Field (x, _) => x | View {qualifier, ...} => qualifier);
    val _ = names |> List.app (fn x =>
      let
        val n = Binding.name_of x;
        val at = quote n ^ Position.here (Binding.pos_of x);
      in
        if member (op =) ["others", "\<S>", "ambient", "of_concept", "rewrites"] n then
          error ("Illegal component name " ^ quote n ^ " in concept " ^ quote cname ^
            ": this name is reserved")
        else if n = cname then
          error ("You cannot name a component as " ^ at ^
            " as it is the name of the concept itself\n" ^
            "Please use a different name for one of them, for example " ^
            quote (cname ^ "_struct") ^ " for the concept")
        else if member (op =) chain_names n then
          error ("You cannot name a component as " ^ at ^ " as it clashes with the " ^ n ^
            " concept of " ^ quote cname)
        else ()
      end);
    val dups = duplicates (op =) (map Binding.name_of names);
    val _ = null dups orelse
      error ("Duplicate " ^ plural dups "component" ^ " " ^ commas_quote dups ^ " in concept " ^
        quote cname);
    (*no name inherited along the major chain*)
    val _ = names |> List.app (fn x =>
      (case AList.lookup (op =) inherited (Binding.name_of x) of
        SOME (_, (c, d)) =>
          error ("The name " ^ quote (Binding.name_of x) ^ " is already bound to " ^
            quote (Proof_Context.extern_const (Proof_Context.init_global thy) c) ^
            " in concept " ^ quote (Long_Name.base_name d) ^ "\n" ^
            "Concept " ^ quote cname ^ " inherits this name and cannot define it again\n" ^
            "Please use a different name")
      | NONE => ()));
    val _ = items |> List.app
      (fn View {parent = p, ...} => check_parent thy cname p | Field _ => ());
    (*the type variables of the declaration, in order of appearance*)
    val parent_Ts = (case parent of NONE => [] | SOME (Ts, _) => Ts);
    val tfrees =
      rev (fold (fold Term.add_tfreesT o item_types) items (fold Term.add_tfreesT parent_Ts []));
    val extra = subtract (op =) args tfrees;
    val _ = null extra orelse extra_type_variables cname extra;
  in () end;

(*every type parameter occurs in the type: in the major parent's type arguments or in the type
  of a stored field; one line for those occurring nowhere, one for those occurring only in the
  parents of views (qualifier, parent) that store no field of their type*)
fun check_used cname args parent views bfields =
  let
    val parent_Ts = (case parent of NONE => [] | SOME (Ts, _) => Ts);
    val used = fold Term.add_tfreesT (parent_Ts @ map #2 bfields) [];
    fun occurs_in (_, (Us, _)) a = member (op =) (fold Term.add_tfreesT Us []) a;
    val (nowhere, in_views) =
      List.partition (fn a => not (exists (fn v => occurs_in v a) views))
        (filter_out (member (op =) used) args);
    fun head ps =
      "Unused " ^ plural ps "type parameter" ^ " " ^ commas (map #1 ps) ^ " of concept " ^
        quote cname;
    val nowhere_line =
      if null nowhere then []
      else [head nowhere ^ ": a type parameter must occur in the type of a component"];
    val in_views_line =
      if null in_views then []
      else
        let
          val one = length in_views = 1;
          val qs = views |> filter (fn v => exists (occurs_in v) in_views) |> map #1;
        in
          [head in_views ^ ". Although " ^ commas (map #1 in_views) ^
            (if one then " occurs in " else " occur in ") ^
            (case qs of
              [_] => "the type of the component "
            | _ => "the types of the components ") ^
            commas_quote qs ^ ", every component of " ^ commas_quote qs ^ " that uses " ^
            (if one then "it" else "them") ^ " is assigned by \"where\""]
        end;
    val lines = nowhere_line @ in_views_line;
  in if null lines then () else error (cat_lines lines) end;


(* declare *)

(*the fields of the new type, from the items and per view its stored fields (index in the
  view's parent, field); per view, each stored field's index in the parent with its index among the
  fields of the concept, the next being i*)
fun layer_fields [] _ _ = ([], [])
  | layer_fields (Field (x, T) :: items) ss i =
      layer_fields items ss (i + 1) |>> cons (x, T)
  | layer_fields (View _ :: items) (s :: ss) i =
      let val n = length s in
        layer_fields items ss (i + n)
        |> (fn (fields, anons) =>
          (map (fn (_, {typ, ...}: flat_field) => (Binding.empty, typ)) s @ fields,
           (map #1 s ~~ (i upto i + n - 1)) :: anons))
      end
  | layer_fields (View _ :: _) [] _ = raise Match;

(*t with each variable that a substitution of a reading context has replaced by its value*)
fun substitute substitution =
  Term.map_aterms (fn a as Free (x, _) => the_default a (AList.lookup (op =) substitution x)
    | a => a);

(*the context in which the terms of a header of the concept are read: S, the concept's own
  fields (the named fields of its own layer) and its own views with a qualifier defined so far
  are variables, and so is each of pending; with what the variables that are defined stand for.
  No inherited name is a variable (concept_D_header_steps_interface_2026-12-13.md (e))*)
fun reading_context thy name pending =
  let
    val {args, scheme = sT, ...} = the_entry thy name;
    val p_C = (map TFree args, name);
    val fields =
      flat_fields thy p_C |> map_index I |> map_filter (fn (i, {name = SOME c, typ, owner, ...}) =>
          if owner = name then SOME (Long_Name.base_name c, typ, i) else NONE
        | _ => NONE);
    val defined =
      children thy p_C |> map_filter (fn (x, (View_Child {views, parent, ...}, (_, d))) =>
          if d = name then SOME (x, views, value_type thy parent) else NONE
        | _ => NONE);
    val ctxt0 = Proof_Context.init_global thy |> fold (Variable.declare_typ o TFree) args;
    val ([s_name], ctxt1) = Proof_Context.add_fixes [(Binding.name "\<S>", SOME sT, NoSyn)] ctxt0;
    val S = Free (s_name, sT);
    val (field_names, ctxt2) =
      Proof_Context.add_fixes (map (fn (x, T, _) => (Binding.name x, SOME T, NoSyn)) fields) ctxt1;
    val (defined_names, ctxt3) = Proof_Context.add_fixes
      (map (fn (x, _, T) => (Binding.name x, SOME T, NoSyn)) defined) ctxt2;
    val (pending_names, ctxt) = Proof_Context.add_fixes pending ctxt3;
    val substitution =
      (s_name, S) ::
      map2 (fn x => fn (_, _, i) => (x, read_field thy p_C i S)) field_names fields @
      map2 (fn x => fn (_, views, _) => (x, view_at thy p_C views S)) defined_names defined;
  in {context = ctxt, S = S, substitution = substitution, pending = pending_names} end;

(*the same for a concept that is declared*)
fun header_context thy name =
  let val {context, S, substitution, ...} = reading_context thy name []
  in {context = context, S = S, substitution = substitution} end;

(*lhs = rhs as a theorem of the theory, by the rewrite rules ths and reflexivity; xs and all
  types schematic*)
fun prove_unfolded thy xs lhs rhs ths =
  Goal.prove_sorry_global thy xs [] (mk_prop_eq (lhs, rhs)) (fn {context = ctxt, ...} =>
    rewrite_goals_tac ctxt ths THEN resolve_tac ctxt @{thms refl} 1);

(*concept lhs = constraint and the code equation lhs = value, where def defines the head of lhs
  as a lambda over xs of value, a canonical term of concept p with the hidden field
  constraint*)
fun prove_definitional thy p def xs lhs constraint value =
  let
    val concept_eq =
      prove_unfolded thy xs (mk_concept lhs) constraint
        (def :: map (stored_in thy o #concept_conv o the_layer thy o #2) (chain thy p));
    val code_eq = prove_unfolded thy xs lhs value [def];
  in (concept_eq, code_eq) end;

(*the context in which the where clauses of view k of a header are read: zone D's, given the
  concept's full name, the header's assumptions per clause, parsed and closed, not checked, and
  views 1..k-1, each the name of its variable and its parent concept's full name; only for a view
  with where clauses (concept_D_header_steps_interface_2026-12-13.md (ii))*)
structure Where_Reading =
  Hooks(type arg = {concept: string, assumptions: term list list, views: (string * string) list}
    type state = Proof.context);

(*parse: the header's assumptions per clause, parsed and closed in a context, not checked; only
  Where_Reading sees them*)
fun declare_with_assumptions parse {name = b, args, parent, items, no_type_reuse} thy0 =
  let
    val _ = check_declaration thy0 b args parent items;
    val cname = Binding.name_of b;
    val name = Sign.full_name thy0 b;
    val p_C = (map TFree args, name);

    (* the fields: the items that are fields, and the fields of each view not given by its where
      clauses *)
    val views = map_filter (fn View v => SOME v | Field _ => NONE) items;
    val entriess = views |> map (fn {qualifier, parent = p, where_} =>
      let
        val q = Binding.name_of qualifier;
        val entries =
          resolve_entries thy0 p (no_field_error thy0 cname [q]) (In_Header q) where_;
        val _ = check_twice thy0 p q entries;
      in entries end);
    val storeds = (views ~~ entriess) |> map (fn ({parent = p, ...}, entries) =>
      map_index I (flat_fields thy0 p)
      |> filter_out (member (op =) (maps (map #1 o given_fields thy0 o #3) entries) o #1));
    val inherited = (case parent of NONE => 0 | SOME p => length (flat_fields thy0 p));
    val (bfields, anons) = layer_fields items storeds inherited;
    val _ = check_used cname args parent
      (views |> map (fn {qualifier, parent = p, ...} => (Binding.name_of qualifier, p))) bfields;

    (* the type: one of its own, or the major parent's *)
    val item_names =
      map (fn Field (x, _) => Binding.name_of x | View {qualifier, ...} => Binding.name_of qualifier)
        items;
    val thy1 =
      (case (parent, bfields, no_type_reuse) of
        (SOME (p as (_, P)), [], false) =>
          (*a refinement: its name abbreviates the type of the major parent*)
          let val T = value_type thy0 p in
            thy0
            |> Typedecl.abbrev_global (b, map #1 args, NoSyn) T |> snd
            |> put_entry {name = name, args = args, parent = parent,
                owner = #owner (the_entry thy0 P), layer = NONE, scheme = T, major = NONE,
                views = [], items = item_names}
          end
      | _ => add_type b args parent bfields item_names thy0);
    val {scheme = sT, ...} = the_entry thy1 name;

    (* the context of the right-hand sides: the views of this declaration are not defined yet *)
    val fields_C = flat_fields thy1 p_C;
    val {context = ctxt, S, substitution = base_subst, pending = view_names} =
      reading_context thy1 name
        (views |> map (fn {qualifier, parent = p, ...} =>
          (qualifier, SOME (value_type thy1 p), NoSyn)));
    val s_name = #1 (dest_Free S);
    (*parsed at most once, where the first where clause is read*)
    val assumptions = Lazy.lazy (fn () => parse ctxt);
    (*the context of the where clauses of view idx*)
    fun where_context idx =
      Where_Reading.invoke (Context.Proof ctxt)
        {concept = name, assumptions = Lazy.force assumptions,
         views = take idx (view_names ~~ map (#2 o #parent) views)} ctxt;

    fun read_entry where_ctxt idx qname view_consts (entry as (path, _, given)) =
      let
        val pos = #2 (List.last path);
        val {parent = p_R, ...} = nth views idx;
        val owner = In_Header qname;
        val t = read_given thy1 where_ctxt p_R owner entry;
        val field = component_at owner (map #1 path) pos;
        val _ = Term.add_frees t [] |> List.app (fn (x, _) =>
          (case find_index (fn v => v = x) view_names of
            ~1 =>
              if AList.defined (op =) base_subst x then ()
              else undefined_constant (assignment_of field) x
          | k =>
              if k < idx then ()
              else if k = idx then
                error (assignment_of field ^ " uses " ^ quote qname ^
                  " itself, which is a circular reference")
              else
                let val x' = Binding.name_of (#qualifier (nth views k)) in
                  error (assignment_of field ^ " uses " ^ quote x' ^
                    ", which is not defined yet. Please move " ^ quote x' ^ " before " ^ quote qname)
                end));
        val _ = check_determined where_ctxt sT (assignment_of field) t;
        val subst =
          base_subst @ map2 (fn x => fn c => (x, c $ S)) (take idx view_names) view_consts;
      in (given, substitute subst t) end;

    (*a view with a qualifier rebuilds a value of its parent, whose hidden field is True*)
    fun define_view ((idx, {qualifier, parent = p_R, ...}), (entries, anon)) (view_consts, thy) =
      let
        val qname = Binding.name_of qualifier;
        val read =
          if null entries then []
          else map (read_entry (where_context idx) idx qname view_consts) entries;
        val given = maps (uncurry (given_values thy1)) read;
        (*the fields of the concept, each with every read of it: the header may read a field
          through any view that holds it*)
        val candidates =
          flat (map_index (fn (i, _) => map (rpair (Field_Slot i)) (field_reads thy p_C i S))
            fields_C);
        (*the slots of the view, one for each field of its parent: the field of the concept that it
          reads, up to eta (the reads are eta-short, a value written need not be), or given*)
        val slots =
          map_index (fn (j, _) =>
            (case AList.lookup (op =) given j of
              SOME t => the_default (Given (name, t)) (AList.lookup Envir.aeconv candidates t)
            | NONE => Field_Slot (the (AList.lookup (op =) anon j))))
          (flat_fields thy p_R);
        (*a field of the concept is read by its accessor, an anonymous one too*)
        fun accessed i = let val {acc, owner, ...} = nth fields_C i in app_at thy owner acc S end;
        val values = map (fn Field_Slot i => accessed i | Given (_, t) => t) slots;
        val value = mk_value thy p_R \<^Const>\<open>True\<close> values;
        val ((c, def), thy') = thy
          |> Sign.qualified_path true b
          |> define_sealed (qualifier, sT --> value_type thy p_R) (lambda S value)
          ||> Sign.restore_naming thy;
        val (concept_eq, code_eq) =
          prove_definitional thy' p_R def [s_name] (c $ S) \<^Const>\<open>True\<close> value;
        val cname = dest_Const_name c;
        val view: view_entry =
         {name = cname, qualifier = qname, const = c, parent = p_R, slots = slots,
          def = store (mk_meta_eq code_eq), concept_eq = store concept_eq,
          projection_equations = [], written = 0};
        val thy'' = thy'
          |> Code.declare_default_eqns_global [(code_eq, true)]
          |> add_view view name
          |> register cname (View_Const {concept = name, major = false});
        (*the views below this view that a clause gives as a whole by a term whose hidden field
          is True: such a view is that term.  It is taken by the name that the selector Simpset
          gives it: by the path as the clause has it, the projection equations of the views
          on the path would rewrite the left side first, and this one would never apply.  The
          other names of the views below get projection equations too: the written ones are closed
          as the sources of an instance are, and stored as kept_sources says.  A made one is proved
          by inference along its route, which cannot fail: projection equations have no condition*)
        val ctxt'' = Proof_Context.init_global thy'';
        val written =
          read |> map_filter (fn (Given_View (_, _, views, _), r) =>
              if is_some (concept_holds ctxt'' r) then SOME (normal_path thy'' views, r)
              else NONE
            | _ => NONE)
          |> distinct (eq_fst (op =));
        val closure = closed_sources thy'' (K false) (map (pair ()) written);
        fun equation (Read _, (N, r)) eqs =
              let val nx = apply_views thy'' N (c $ S)
              in eqs @ [instantiate_at ctxt'' lhs_of nx (prove_view thy'' [s_name] (nx, r))] end
          | equation (Pulled (i, N', projection_eq), _) eqs =
              eqs @ [pulled_equation ctxt'' N' projection_eq (nth eqs i)]
          | equation (Moved (i, n, projection_eq), _) eqs =
              eqs @ [moved_equation ctxt'' n projection_eq (nth eqs i)];
        (*simp uses every projection equation; none rests on conditions*)
        val projection_equations =
          kept_sources ctxt'' (c $ S)
            (map (rpair (true, false)) closure ~~ fold equation closure [])
          |> map (fn (((_, (N, _)), _), th) => (N, store (Drule.export_without_context th)));
      in
        (view_consts @ [c],
          put_projection_equations cname (length written, projection_equations) name thy'')
      end;

    val (_, thy2) =
      fold define_view (map_index I views ~~ (entriess ~~ anons)) ([], thy1);
    val thy3 = thy2 |> add_equality name |> add_concept_values name;
  in (the_info thy3 name, thy3) end;

val declare = declare_with_assumptions (K []);


(* the where clauses of a header, from what is stored *)

(*the path naming the view that the views N lead to from the view of p, as resolve walks it: a
  view with a qualifier by its qualifier; views of major parents at the end, or none at all for
  the major parent of a refinement, by the name of the concept they lead to, the nearest one*)
fun view_path thy p N =
  (case
    get_first (fn (x, (View_Child {views, parent, ...}, _)) =>
        if is_prefix (op =) views N then SOME (x, parent, drop (length views) N) else NONE
      | _ => NONE) (children thy p)
   of
    SOME (x, _, []) => [x]
  | SOME (x, p', N') => x :: view_path thy p' N'
  | NONE =>
      let val d = (case N of [] => #2 p | _ => the (major_view thy (List.last N)))
      in [Long_Name.base_name (#2 (the (#parent (the_entry thy d))))] end);

(*the fields of p that the view at path holds, the path reaching it by the views N*)
fun view_fields thy p path N =
  (case resolve thy p (own_slots thy p) (map (rpair Position.none) path) of
    (View_Target (_, slots, views), _) =>
      if views = N then map_filter (fn Field_Slot j => SOME j | Given _ => NONE) slots
      else raise Fail ("view_fields: " ^ implode_path path)
  | _ => raise Fail ("view_fields: " ^ implode_path path));

(*the path naming the view that the views N lead to from the view of p, with the fields of p
  that the view holds*)
fun view_of thy p N =
  let val path = view_path thy p N in (path, view_fields thy p path N) end;

(*The clauses of a value of concept p: one for each of views, a view given as a whole, by its
  path and its fields, with its term, in their order; then one for each field j of p that none of
  them holds and of which value gives a value, in the order of the fields, by field_path*)
fun value_clauses thy p views value =
  let
    val covered = maps (#2 o #1) views;
    val field_clauses =
      map_index I (flat_fields thy p) |> map_filter (fn (j, _) =>
        if member (op =) covered j then NONE
        else Option.map (pair (field_path thy p j)) (value j));
  in map (apfst #1) views @ field_clauses end;

(*field i of the concept p_C (fields_C its fields), at field j of the parent of its view v with a
  qualifier: an anonymous field that v holds first, a field of the parent that no where clause of v
  gives*)
fun not_given thy p_C fields_C v j i =
  is_none (#name (nth fields_C i)) andalso
    (case find_holder thy p_C i of
      SOME (_, views, _, r) => views = [v] andalso r = j
    | NONE => false);

(*The where clauses of the views with a qualifier of concept name, in header order, each view by
  its qualifier; a clause by its path and its value over \<S> of header_context, a field of the
  concept written as read_field reads it.  First one for each view that a clause gives as a whole
  by a term whose hidden field is True, in header order, by the name that the selector Simpset
  gives the view; then one for each other field of the parent that a clause gives, in the order
  of the parent's fields, by field_path.  A field that no clause gives is an anonymous field of the
  concept that the view holds first.  Not stored, so not rebuilt: a view given by a term whose
  hidden field is not True, which comes as a clause for each of its fields; the path written,
  where another path names the same view or field; the term written, where another term reads the
  same field*)
fun where_clauses thy name =
  let
    val {args, views, ...} = the_entry thy name;
    val p_C = (map TFree args, name);
    val fields_C = flat_fields thy p_C;
    val S = #S (header_context thy name);
    fun clauses
        ({name = v, qualifier, const, parent = p, slots, projection_equations, written, ...}:
          view_entry) =
      let
        val given =
          take written projection_equations |> map (fn (N, projection_eq) =>
            (view_of thy p N, view_term thy (apply_views thy N (const $ S)) projection_eq));
        fun value j =
          (case nth slots j of
            Field_Slot i =>
              if not_given thy p_C fields_C v j i then NONE else SOME (read_field thy p_C i S)
          | Given (_, t) => SOME t);
      in (qualifier, value_clauses thy p given value) end;
  in map clauses views end;

(*the qualifiers of the concept's own views with a qualifier that hold a field of their parent that
  no where clause gives, in header order*)
fun views_with_anonymous_fields thy name =
  let
    val {args, views, ...} = the_entry thy name;
    val p_C = (map TFree args, name);
    val fields_C = flat_fields thy p_C;
    fun anonymous ({name = v, slots, ...}: view_entry) =
      exists (fn (j, Field_Slot i) => not_given thy p_C fields_C v j i | _ => false)
        (map_index I slots);
  in views |> filter anonymous |> map #qualifier end;

(*How the where clauses of an instance are printed.  Where_Whole t: a clause gives the
  instance as a whole by t, which gives every value.  Where_Clauses: one clause for each view
  that a clause gives as a whole, by the route the clause writes, in the order written, also
  where two of them share a field; then the other fields by their values (value_clauses); over
  the parameters of the instance*)
datatype instance_where =
  Where_Whole of term
| Where_Clauses of (string list * term) list;

fun instance_where_clauses thy name =
  let
    val {concept = p_D, values, sources, ...} = the (get_instance_entry thy name);
    val written =
      sources |> filter (fn {origin, ...} =>
        (case origin of From_Clause _ => true | From_Major_Clause _ => true | _ => false));
  in
    (case find_first (null o #path) written of
      SOME {term, ...} => Where_Whole term
    | NONE =>
        Where_Clauses
          (value_clauses thy p_D
            (map (fn {path, term, ...} => (view_of thy p_D path, term)) written)
            (SOME o nth values)))
  end;

(*a field or a view with a qualifier of a concept, of its own or along its major chain: its
  short name, its constant, the concept declaring it, what it is of \<S> of header_context; for a
  view, its parent at the concept's types and its where clauses as where_clauses has them, moved
  to that part of \<S>*)
type component =
 {name: string, const: string, concept: string, term: term, parent: parent option,
  where_: (string list * term) list};

(*the components of concept name, those of the root of its major chain first, each concept's in
  header order*)
fun components thy name =
  let
    val p_C = (map TFree (#args (the_entry thy name)), name);
    val S = #S (header_context thy name);
    val kids = children thy p_C;
    fun of_concept (_, d) =
      let
        val {owner, views, items, ...} = the_entry thy d;
        val wheres =
          if null views then []
          else
            let
              val S_d = #S (header_context thy d);
              val t = at_owner thy owner S;
            in map (apsnd (map (apsnd (fn v => app thy (lambda S_d v) t)))) (where_clauses thy d) end;
        fun component x =
          (case the (AList.lookup (op =) kids x) of
            (Field_Child i, (c, _)) =>
              {name = x, const = c, concept = d, term = read_field thy p_C i S, parent = NONE,
               where_ = []}
          | (View_Child {views, parent, ...}, (c, _)) =>
              {name = x, const = c, concept = d, term = view_at thy p_C views S,
               parent = SOME parent, where_ = the (AList.lookup (op =) wheres x)});
      in map component items end;
  in maps of_concept (major_chain thy p_C) end;

(*whether the option no_type_reuse gave a concept its type: it has a major parent and owns a
  type without fields of its own*)
fun no_type_reuse thy name =
  (case the_entry thy name of
    {parent = SOME _, layer = SOME {fields = [], ...}, ...} => true
  | _ => false);


(** instances **)

(* families *)

type covering = {layer: string, member: string, exact: bool};

(*the member providing a view of a family, the view by the concept owning its type; exact: the
  type of the member is that of the view*)
fun covering thy family layer : covering option =
  Symtab.lookup (providers thy family) layer
  |> Option.map (fn {member, ...} =>
      let val {concept = (_, c), ...} = the (get_instance_entry thy member)
      in {layer = layer, member = member, exact = #owner (the_entry thy c) = layer} end);

(*the concepts owning a type along the major chain of a concept, from its own toward the root*)
fun layers_of thy p = rev (map #2 (chain thy p));

(*the concept owning the type of a concept, with the member of the family providing its view*)
fun own_layer thy {family, concept} =
  let val layer = #owner (the_entry thy concept) in (layer, covering thy family layer) end;

(*the first view of the major chain of a concept, from its own toward the root, that the family
  provides*)
fun covered_layer thy {family, concept} =
  get_first (covering thy family)
    (layers_of thy (map TFree (#args (the_entry thy concept)), concept));

(*a member declared in this theory, by its name a.D*)
fun add_member (member as {family, concept, ...}: member) thy =
  map_members
    (Symtab.update
      (member_name family concept, {member = member, theory = Context.theory_base_name thy}))
    thy;

fun get_member thy name =
  Option.map (#member: kept -> member) (Symtab.lookup (#members (Families.get thy)) name);

fun members thy = map (apsnd (#member: kept -> member)) (Symtab.dest (#members (Families.get thy)));


(*the parameters of an instance as a member of its family takes them: each a structure under the
  views to the type of the member's parameter, where there are such views.  Where the member has
  another number of parameters they are left as they are: the types will not fit*)
fun passed_to thy member params =
  let
    val Us = map fastype_of (#params (the (get_instance_entry thy member)));
    fun passed (x, U) =
      (case owner_of_type thy U of
        SOME (C, _) => the_default x (under_views_to thy C x)
      | NONE => x);
  in if length params = length Us then map passed (params ~~ Us) else params end;


(* implications *)

(*th: concept (c ?xs) ==> concept u for the instance c, u the term of a source below the views
  of major parents at its head: it is kept for each such source, whose equation is made again*)
fun add_implication c th thy =
  let
    val inst as {name, const, concept, params, values, value_positions, unfolds, named, premises,
      def, concept_eq, family, sources, whole} = the (get_instance_entry thy c);
    val prop = Thm.prop_of th;
    val u = structure_of prop;
    val (head, args) = strip_comb (premise_structure_of prop);
    (*a stored term of the instance at the types and the arguments of the theorem*)
    val at = instance_term thy inst (fastype_of head) args;
    val x = list_comb (const, params);
    val ctxt = Proof_Context.init_global thy |> Variable.declare_term x;
    val forward = SOME (store th);
    val sources' =
      sources |> map (fn source as {path, term, fields, origin, in_simp, ...} =>
        if Envir.aeconv (below_major_views thy (at term), u)
        then
          {path = path, term = term, fields = fields,
           equation = stored_equation ctxt x path fields forward, forward = forward,
           origin = origin, in_simp = in_simp}
        else source);
  in
    thy |> put_instance
     {name = name, const = const, concept = concept, params = params, values = values,
      value_positions = value_positions, unfolds = unfolds, named = named, premises = premises,
      def = def, concept_eq = concept_eq, family = family, sources = sources', whole = whole}
  end;


(* define *)

(*how the fields of an instance are given: by clauses, each a path and the source of its
  right-hand side, the clause of the path others standing for others = t.  Each clause with
  whether it is transparent: marked (transparent)*)
type wheres = (bool * ((string * Position.T) list * string)) list;

(*an equality to prove, with the values it stands for, as define_instance says*)
type equality =
 {prop: term,
  about:
   {path: string list, stored: {clause: int, route: string list} option,
    given: {clause: int, route: string list}} list};

(*the constant x :: params => D, its value built from the where clauses, its hidden field the
  conjunction of the premises.  A view that a clause gives as a whole has the term of the
  clause as its source.  The view of the major chain that the instance has a source for is
  taken from that source, whose values are compared with the given ones: it is the view of the
  clause walking the major chain alone with the fewest steps, the first written among equal
  ones; else the nearest view of D that the family provides, its source the member
  providing it, on the parameters of the instance.
  The clause others = t gives the fields that nothing else gives; where it gave one and the
  instance has no other source on its major chain, the nearest view all of whose fields are
  stored as they are read of t has the part of t there as its source; a view with a qualifier
  that no source covers, of which it gave a field, has its part of t as its source where all
  its fields are stored as they are read of that part.  Where it gave one beside another source
  on the major chain and every field is stored as it is read of t under the views to the type of
  D, the record keeps x = t as whole, for the proof obligation of x alone.
  In two steps.  The first reads thy and changes nothing: it gives the equalities stored = given
  of the values given to a field that are not found the same as the one stored, each side as
  compared where the selector Simpset changes it by more than beta-eta, else as it stands; both
  as they stand where they are not told apart.  The fields in their order, for one field the
  clauses in theirs, aconv duplicates once, each with the values it stands for in that order:
  the path of the field, and the clause of each value by its number in where_ with the route
  to the field through it; none for the stored one where it is taken over from a member.
  define, given theorems of these in their order, does the rest on the same theory.
  Without define, which the caller passes only when a member of the family provides the view
  of D itself and no clause walks the major chain alone, no constant is made: the given values
  are compared with those of that member, which is returned; the theorems are not used.
  The term returned is the structure that the declaration stands for on its parameters: the new
  constant on them; without define, that member on the parameters as it takes them.
  Which clauses are transparent decides what the user's simp rewrites on the instance.  A source
  of the instance's own type that a clause gives makes it an alias: then that source, and the
  sources of views recognised of the same others = t, are in the user's simp where the clause is
  transparent; any other source always is.  A field unfolds, where its value is taken over from a
  member, as that member's does; where its value is that field read on the term of a source that a
  clause gives, where that clause is transparent for an alias, always for any other source; else
  where some clause that gives it is transparent.
  conditions: what the proof obligation of the declaration assumes, where it assumes something
  (CONCEPT_DESIGN_C_INSTANCE.md 8.1).  assumed: the context that assumes what ctxt does not;
  two values that ctxt does not make the same are compared again there.  given: from
  concept x = its hidden field and concept x, what the two contexts assume, each under concept
  x.  A source that rests on a value agreed so, whose agreement has hypotheses, has the premise
  concept x.  The theorems of the equalities are proved in assumed, without conditions in ctxt;
  each counts as a value agreed under the conditions*)
fun define_instance ctxt
    {family, name = b, define, concept = p_D, params, where_, premises, conditions} thy =
  let
    val xname = Binding.long_name_of b;
    val dname = Long_Name.base_name (#2 p_D);
    val fields_D = flat_fields thy p_D;
    fun is_others (_, ([("others", _)], _)) = true
      | is_others _ = false;
    val (marked_others, marked_clauses) = List.partition is_others where_;
    val clauses = map #2 marked_clauses;
    val others = map #2 marked_others;
    (*the number in where_ of each clause, by its number in read*)
    val numbers = filter_out (is_others o nth where_) (0 upto length where_ - 1);
    (*whether each clause is transparent, by its number in read, and whether others = t is*)
    val marks = map #1 marked_clauses;
    val others_mark = (case marked_others of (mark, _) :: _ => mark | [] => false);
    val _ =
      (case others of
        _ :: ([(_, pos)], _) :: _ =>
          error ("The component \"others\" of " ^ quote xname ^ " is specified twice" ^
            Position.here pos)
      | _ => ());
    val entries =
      resolve_entries thy p_D (no_field_error thy dname []) (Of_Instance xname) clauses;
    val param_names = map (#1 o dest_Free) params;
    val paramTs = map fastype_of params;
    (*how a complaint names a clause: by its field*)
    fun field_of path = quote (implode_path (map #1 path)) ^ Position.here (#2 (List.last path));
    val of_field = assignment_of o field_of;

    (*the type variables of the constant are declared: type inference gives a type left open
      another name*)
    val T = paramTs ---> value_type thy p_D;
    val ctxt = Variable.declare_typ T ctxt;

    (*the right-hand side of a clause uses only the parameters and determines its types*)
    fun uses_parameters clause t =
      Term.add_frees t [] |> List.app (fn (x, _) =>
        if member (op =) param_names x then () else undefined_constant clause x);
    fun checked clause t = (uses_parameters clause t; check_determined ctxt T clause t; t);
    val read =
      map (fn entry as (path, _, _) =>
        (entry, checked (of_field path) (read_given thy ctxt p_D (Of_Instance xname) entry)))
        entries;
    (*the values that the clauses give the fields, in the order written*)
    val given: (int * given_value) list =
      flat (map_index (fn (i, (entry as (path, _, g), t)) =>
        map2 (fn (j, v) => fn (_, sub) =>
          (j,
           {value = v, clause = i, path = path, sub = sub,
            directly = gives_directly thy p_D entry j}))
          (given_values thy g t) (given_fields thy g)) read);

    (*of the clauses walking the major chain alone, the one with the fewest steps, which covers
      the most of the major chain, the first written among equal ones: its number*)
    val major_clause =
      map_index I read |> map_filter (fn (i, ((_, _, Given_View (_, _, _, {major, steps})), _)) =>
          if forall I major then SOME (steps, i) else NONE
        | _ => NONE)
      |> sort (prod_ord int_ord int_ord) |> try hd |> Option.map #2;

    (* the member of the family that the instance continues *)
    fun view layer p = the (at_layer thy layer p);
    fun part layer p = value_type thy (view layer p);
    fun member_at layer ({member, shown, ...}: provider) =
      let
        val src as {const, concept = p_A, params = params_A, values = values_A, ...} =
          the (get_instance_entry thy member);
        val Us = map fastype_of params_A;
        val args = passed_to thy member params;
        (*what is compared: the two members as functions of their parameters, at the view*)
        val T_A = Us ---> part layer p_A;
        val T_D = map fastype_of args ---> part layer p_D;
        fun type_error () =
          let
            val l = Long_Name.base_name layer;
            val print_typ = quote o Syntax.string_of_typ ctxt;
          in
            error (cat_lines
             ["Cannot define " ^ quote xname ^ Position.here (Binding.pos_of b) ^ ": its " ^ l ^
                " part must equal " ^ shown ^ ", but:",
              "  " ^ shown ^ " :: " ^ print_typ T_A,
              "  the " ^ l ^ " part of " ^ xname ^ " :: " ^ print_typ T_D,
              "Please check your type declarations"])
          end;
        val m = matcher thy [(T_A, T_D)] handle Type.TYPE_MATCH => type_error ();
        val count = length (flat_fields thy (view layer p_A));
      in
        {entry = src, layer = layer, term = at_owner thy layer (list_comb (m const, args)),
         values = map_index I (map (instance_subst m src args) (take count values_A))}
      end;
    fun continued () =
      family |> Option.mapPartial (fn f =>
        layers_of thy p_D |> get_first (fn layer =>
          Option.map (member_at layer) (Symtab.lookup (providers thy f) layer)));
    (*a clause walking the major chain alone is the source in place of the member*)
    val provided = if define andalso is_some major_clause then NONE else continued ();
    (*the values that the instance takes over from the member of the family it continues*)
    val inherited = (case provided of SOME {values, ...} => values | NONE => []);
    fun given_to j = map #2 (filter (fn (j', _) => j' = j) given);
    (*the value stored for a field: the one taken over, so that the equation of the source holds
      by the definition; else that of the source clause, for the same reason; else the first
      given directly; else the first that comes through a mapping*)
    fun stored j =
      (case (AList.lookup (op =) inherited j, given_to j) of
        (SOME u, _) => SOME (Inherited u)
      | (NONE, []) => NONE
      | (NONE, vs) =>
          let
            fun of_source ({clause, ...}: given_value) = SOME clause = major_clause;
            val preferred = get_first (fn pred => find_first pred vs) [of_source, #directly];
          in SOME (Written (the_default (hd vs) preferred)) end);

    (*the fields that nothing gives: the approved texts*)
    fun not_specified fields =
      let
        val one = length fields = 1;
        fun line (j, {typ, ...}: flat_field) =
          "  " ^ implode_path (field_path thy p_D j) ^ " :: " ^
            quote (Syntax.string_of_typ ctxt typ);
      in
        (if one then "This component of " else "These components of ") ^ quote xname ^
          Position.here (Binding.pos_of b) ^ (if one then " is" else " are") ^
          " not specified:\n" ^ cat_lines (map line fields)
      end;

    (* others = t: a field that nothing else gives takes the field of t of the same path, where
      the concept of t has such a field; these values are compared with no other.  t is a
      structure whose concept has a field at a path of D, whether or not it gives a field: the
      fields at the paths that the two share.  A type that no annotation makes such a concept's
      is refused before its type variables are asked to be determined *)
    val others_term =
      (case others of
        (path, rhs) :: _ =>
          let
            val clause = of_field path;
            val at as (_, pos) = (map #1 path, #2 (hd path));
            val t = Syntax.read_term ctxt rhs;
            val U = fastype_of t;
            (*the approved texts, with the fields that nothing else gives after them*)
            fun refuse what suffix =
              let val left = filter_out (is_some o stored o #1) (map_index I fields_D) in
                error (cat_lines
                  ((expected ctxt at (Of_Instance xname) what t ^ suffix) ::
                    (if null left then [] else [not_specified left])))
              end;
            val _ = uses_parameters clause t;
          in
            if is_some (owner_of_type thy U) then
              let val shared = same_paths thy p_D t in
                if null shared then
                  refuse ("a concept type that shares a component with " ^ quote dname) ""
                else (check_determined ctxt T clause t; SOME (t, pos, shared))
              end
            else if is_Type U then refuse "a concept type" ""
            else
              (check_determined ctxt T clause t;
               refuse "a concept type" ", which is a type variable")
          end
      | [] => NONE);
    val others_given =
      (case others_term of
        NONE => []
      | SOME (_, pos, shared) =>
          let
            fun fitting (j, v) =
              let val {typ, ...} = nth fields_D j in
                if fastype_of v = typ then (j, v)
                else wrong_type ctxt (field_path thy p_D j, pos) (Of_Instance xname) typ v
              end;
          in map fitting (filter_out (is_some o stored o #1) shared) end);
    fun stored_term j =
      (case stored j of
        SOME (Inherited u) => SOME u
      | SOME (Written {value, ...}) => SOME value
      | NONE => AList.lookup (op =) others_given j);
    (*the position of the clause that gave it, as field_of points at a clause; none where the
      value is taken over from the member*)
    fun value_position j =
      (case stored j of
        SOME (Inherited _) => NONE
      | SOME (Written {path, ...}) => SOME (#2 (List.last path))
      | NONE => Option.map #2 others_term);

    (*two values compared; where they are not the same, again under the conditions, whose result
      stands also where it is not Agree: the equality to prove states the values as rewritten
      there*)
    fun compare t u =
      (case (compare_values ctxt t u, conditions) of
        (result as Agree _, _) => result
      | (_, SOME {assumed = SOME ctxt', ...}) => compare_values ctxt' t u
      | (result, _) => result);
    (*an agreement that rests on what the contexts assume*)
    fun under_conditions th = not (null (Thm.hyps_of th));

    (* every value given to a field is the same as the one stored, else the user proves it *)
    val comparisons =
      given |> map (fn (j, v) => (j, (v, compare (the (stored_term j)) (#value v))));
    (*a value s as compared, by s == t: as it stands where the selector Simpset changes it only by
      beta-eta, so that the user sees it as given; else as rewritten*)
    fun as_compared th =
      if Envir.beta_eta_contract (Thm.term_of (Thm.lhs_of th)) aconv Thm.term_of (Thm.rhs_of th)
      then Thm.reflexive (Thm.lhs_of th) else th;
    (*the clause of a value by its number in where_, and the route to the field through it*)
    fun clause_route ({clause, path, sub, ...}: given_value) =
      {clause = nth numbers clause, route = map #1 path @ sub};
    (*the values that are not found the same as the ones stored, the fields in their order and
      for one field the clauses in theirs: the stored value and the given one, each == itself as
      the equality to prove states it; as they stand where they are not told apart.  With the
      field and the clauses of the two, none for the stored one where it is taken over*)
    val unproved =
      sort (int_ord o apply2 #1) comparisons |> map_filter (fn (j, (v as {value, ...}, result)) =>
        (case result of
          Agree _ => NONE
        | Differ sides => SOME (apply2 as_compared sides)
        | Undecided =>
            SOME (apply2 (Thm.reflexive o Thm.cterm_of ctxt) (the (stored_term j), value)))
        |> Option.map (rpair
          {path = field_path thy p_D j,
           stored = (case stored j of SOME (Written u) => SOME (clause_route u) | _ => NONE),
           given = clause_route v}));
    (*stored = given, the two as stated*)
    val equality = HOLogic.mk_Trueprop o HOLogic.mk_eq o apply2 (Thm.term_of o Thm.rhs_of);
    val equalities =
      map (apfst equality) unproved |> partition_eq (op aconv o apply2 #1)
      |> map (fn group => {prop = #1 (hd group), about = map #2 group});
    (*the equation of a value that is the same as the one stored, but not as it stands*)
    fun agreed_equation (Agree th) = if Thm.is_reflexive th then NONE else SOME th
      | agreed_equation _ = NONE;
    val agreed = map_filter (agreed_equation o #2 o #2) comparisons;
    val missing = filter_out (is_some o stored_term o #1) (map_index I fields_D);
    val _ = null missing orelse error (not_specified missing);
    val values = map_index (the o stored_term o #1) fields_D;
    fun views_to_view Q = map dest_Const_name (the (views_to thy (value_type thy p_D) Q));
    (*where all the values compared agree: the equations of those that are the same, but not
      as they stand*)
    fun all_agree results =
      if forall (fn Agree _ => true | _ => false) results then
        SOME (map_filter agreed_equation results)
      else NONE;
    (*others = t that gave a field, on an instance without another source on its major chain:
      the nearest view of D all of whose fields are stored as they are read of t has the part
      of t there as its source; with the fields of that view*)
    val recognised =
      (case others_term of
        SOME (t, pos, _) =>
          if null others_given orelse is_some major_clause orelse is_some provided then NONE
          else
            let
              (*the views of the major chain that t reaches, the nearest first, up to the root.
                The fields are compared once, at the nearest: a view above it has the first of
                them, read alike*)
              val reached =
                rev (chain thy p_D) |> map_filter (fn p_Q as (_, Q) =>
                  Option.map (pair p_Q) (under_views_to thy Q t));
            in
              (case reached of
                [] => NONE
              | (p_Q, t_Q) :: _ =>
                  let
                    val results =
                      map_index (fn (j, _) =>
                        compare (nth values j) (read_field thy p_Q j t_Q))
                        (flat_fields thy p_Q);
                  in
                    reached |> get_first (fn (p_Q' as (_, Q'), t_Q') =>
                      let val n = length (flat_fields thy p_Q') in
                        take n results |> all_agree
                        |> Option.map (pair ((views_to_view Q', t_Q', From_Clause pos),
                            0 upto n - 1))
                      end)
                  end)
            end
      | NONE => NONE);
    val agreed = agreed @ (case recognised of SOME (_, ths) => ths | NONE => []);
    (*others = t that gave a field, beside another source on the major chain: t under the views
      to the type of D where it has that type and every field of D is stored as it is read of it*)
    val whole_term =
      (case others_term of
        SOME (t, pos, _) =>
          if null others_given orelse is_none major_clause andalso is_none provided then NONE
          else
            (case under_views_to thy (#owner (the_entry thy (#2 p_D))) t of
              SOME t_D =>
                if fastype_of t_D <> value_type thy p_D then NONE
                else
                  map_index (fn (j, _) =>
                    compare (nth values j) (read_field thy p_D j t_D)) fields_D
                  |> all_agree |> Option.map (pair (t_D, pos))
            | NONE => NONE)
      | NONE => NONE);
    val agreed = agreed @ (case whole_term of SOME (_, ths) => ths | NONE => []);
    (*others = t is the source of the whole instance*)
    val alias_by_others =
      (case recognised of SOME (((views, _, _), _), _) => null views | NONE => false);
    (*The views with a source, by the constants of the views that lead to it, each with its
      term and the origin of its values: the view of the member that the instance continues; the
      view of the clause chosen among those walking the major chain alone; each view with a
      qualifier that a clause gives as a whole, by the first such clause; the view
      recognised of others = t.  A clause by the position of the last name of its path, as
      field_of.  Each with the number of its clause in read, whether simp uses it only where
      its clause is transparent, as a source of an alias: one of the instance's own type that a
      clause gives, and the views recognised of the same others = t; and whether it rests on a
      value agreed under conditions: one that its clause gives, or one of others = t compared
      when it was recognised.  A value that the user proves the same counts as agreed under
      conditions, whether or not its proof uses them*)
    fun clause_under i =
      comparisons |> exists (fn (_, ({clause, ...}: given_value, result)) =>
        clause = i andalso (case result of Agree th => under_conditions th | _ => true));
    val sourced =
      (case provided of
        SOME {layer, term, ...} =>
          [((views_to_view layer, term, From_Member), (NONE, false, false))]
      | NONE => []) @
      (map_index I read
        |> map_filter (fn (i, ((path, _, Given_View (_, _, views, {major, ...})), t)) =>
            let val pos = #2 (List.last path) in
              if SOME i = major_clause then
                SOME ((views, t, From_Major_Clause pos), (SOME i, null views, clause_under i))
              else if not (List.last major) then
                SOME ((views, t, From_Clause pos), (SOME i, false, clause_under i))
              else NONE
            end
          | _ => NONE)) @
      the_list (Option.map (fn (((views, t, origin), _), ths) =>
        ((views, t, origin), (NONE, null views, exists under_conditions ths))) recognised)
      |> distinct (fn (((views, _, _), _), ((views', _, _), _)) => views = views');
    (*others = t that gave a field of a view with a qualifier, also beside a source of the major
      chain: where no source covers the view (one whose path is not empty and leads to it, a
      clause that gives it as a whole among them), its header fixes none of its fields to a
      value, and every field of it is stored as it is read of C.q t, C declaring the view, C.q t
      is its source, as if q = "C.q t" were written; with the fields of D in the view.  Views
      inside views are not reached*)
    val recognised_views =
      (case others_term of
        NONE => []
      | SOME (t, pos, _) =>
          children thy p_D |> map_filter
            (fn (_, (View_Child {views, parent, slots}, (c, C))) =>
                let
                  (*the fields of D in the slots of the view's parent; used only where every
                    slot holds one, so that a position here is the index of a slot*)
                  val fields = map_filter (fn Field_Slot j => SOME j | Given _ => NONE) slots;
                  val covered =
                    sourced |> exists (fn ((views', _, _), _) =>
                      not (null views') andalso is_prefix (op =) views' views);
                in
                  if length fields < length slots orelse covered orelse
                    not (exists (AList.defined (op =) others_given) fields)
                  then NONE
                  else
                    under_views_to thy (#owner (the_entry thy C)) t
                    |> Option.mapPartial (fn t_C =>
                      let val K = apply_views thy [c] t_C in
                        map_index (fn (r, j) =>
                          compare (nth values j) (read_field thy parent r K)) fields
                        |> all_agree |> Option.map (pair ((views, K, From_Clause pos), fields))
                      end)
                end
              | _ => NONE));
    val agreed = agreed @ maps #2 recognised_views;
    val sourced =
      sourced @
      map (fn ((source, _), ths) => (source, (NONE, alias_by_others, exists under_conditions ths)))
        recognised_views;
    (*whether the user's simp uses a source of sourced: a source of an alias where its clause
      is transparent, any other always*)
    fun in_simp (_, (clause, alias, _)) =
      not alias orelse (case clause of SOME i => nth marks i | NONE => others_mark);
    (*the fields of the views of others = t that are sources*)
    val others_fields = maps (#2 o #1) (the_list recognised @ recognised_views);
    (*whether a field unfolds*)
    fun unfolds j =
      (case stored j of
        SOME (Inherited _) => nth (#unfolds (#entry (the provided))) j
      | SOME (Written {clause = i, ...}) =>
          (case find_first (fn (_, (clause, _, _)) => clause = SOME i) sourced of
            SOME (_, (_, alias, _)) => not alias orelse nth marks i
          | NONE => exists (fn {clause, ...} => nth marks clause) (given_to j))
      | NONE =>
          not alias_by_others andalso member (op =) others_fields j orelse others_mark);
    (* the constant and its sealed definition; ths: the equalities proved, in their order *)
    fun defined ths thy =
      let
        val constraint = mk_constraint premises;
        val value = mk_value thy p_D constraint values;
        val ((c, def), thy1) = define_sealed (b, T) (fold_rev lambda params value) thy;
        val cname = dest_Const_name c;
        val lhs = list_comb (c, params);
        val (concept_eq, code_eq) =
          prove_definitional thy1 p_D def param_names lhs constraint value;
        val value_positions = map_index (value_position o #1) fields_D;
        fun entry sources whole names : instance_entry =
         {name = cname, const = c, concept = p_D, params = params, values = values,
          value_positions = value_positions, unfolds = map_index (unfolds o #1) fields_D,
          named = names, premises = premises, def = store (mk_meta_eq code_eq),
          concept_eq = store concept_eq, family = family, sources = sources, whole = whole};
        (*the instance is entered first: that it agrees with its sources is read of it*)
        val thy2 = put_instance (entry [] NONE []) thy1;
        val ctxt2 = Proof_Context.init_global thy2 |> Variable.declare_term lhs;
        (*a value that the user proved the same as the one stored: stored == given, through the
          equality as stated*)
        fun agreement (sides as (l, r)) =
          let
            val proved =
              the (AList.lookup (op aconv) (map #prop equalities ~~ ths) (equality sides));
            val stated =
              Thm.cterm_of ctxt (Logic.mk_equals (apply2 (Thm.term_of o Thm.rhs_of) sides));
          in
            Thm.transitive l
              (Thm.transitive (stating stated (mk_meta_eq proved)) (Thm.symmetric r))
          end;
        val agreed = agreed @ map (agreement o #1) unproved;
        (*the values agreed; one agreed under conditions under concept x in their place, which
          gives them*)
        val agreed' =
          (case conditions of
            SOME {given, ...} =>
              let
                val gives =
                  given (hidden_at ctxt2 lhs concept_eq)
                    (Thm.assume (Thm.cterm_of ctxt2 (HOLogic.mk_Trueprop (mk_concept lhs))));
                fun on_x g th =
                  if member (op aconv) (Thm.hyps_of th) (Thm.prop_of g)
                  then Thm.implies_elim (Thm.implies_intr (Thm.cprop_of g) th) g else th;
              in map (fold on_x gives o Thm.transfer thy1) agreed end
          | NONE => map (Thm.transfer thy1) agreed);
        (*the sources that the clauses and the family give, then those that projection equations
          make of them, those made of the sources as an alias last, on terms; those kept are chosen
          on the terms, and their equations are proved together and stored.  Each with whether
          the user's simp uses it, whether it is a source of the instance as an alias, and
          whether it rests on a value agreed under conditions; a made one as the one it is made
          of*)
        val all_sources =
          closed_sources thy2 (fn (_, (_, alias, _)) => alias)
            (sourced |> map (fn s as ((views, t, origin), (_, alias, under)) =>
              ((origin, (in_simp s, alias, under)), (views, t))));
        val all_simps =
          fold (fn (way, _) => fn simps =>
            simps @
             [(case way of
                Read (_, simp) => simp
              | Pulled (i, _, _) => nth simps i
              | Moved (i, _, _) => nth simps i)])
            all_sources [];
        fun proved closure positions =
          prove_sources ctxt2 lhs agreed'
            (closure |> map (fn (way, (views, t)) =>
              (way, (apply_views thy2 views lhs, t))))
            positions
          |> map (store o Drule.export_without_context);
        (*each with its position in the closure*)
        val kept =
          kept_sources ctxt2 lhs
            (map_index (fn (i, (source, (in_simp, alias, under))) =>
              ((source, (in_simp, under)), (i, alias)))
              (all_sources ~~ all_simps));
        (*each with its equation: forward being NONE and ctxt2 assuming no implication, it has
          no hypothesis*)
        val sources =
          kept ~~
            proved (map (apfst (map_read #1)) all_sources)
              (map (fn (((_, (views, _)), (_, under)), (i, _)) =>
                (i, under andalso not (null views))) kept)
          |> map (fn ((((way, (views, t)), (in_simp, _)), _), th) =>
            let
              (*the view c of the projection equation N (c ?S) = r that made it*)
              fun made projection_eq =
                Made (hd (#1 (strip_views thy2 (lhs_of (Thm.prop_of projection_eq)))));
            in
              {path = views, term = t, fields = th,
               equation = stored_equation ctxt2 lhs views th NONE, forward = NONE,
               origin =
                (case way of
                  Read (origin, _) => origin
                | Pulled (_, _, projection_eq) => made projection_eq
                | Moved (_, _, projection_eq) => made projection_eq),
               in_simp = in_simp}: stored source_of
            end);
        (*A field has a name unless its value is taken over from the member, or a source kept
          that is no source of the instance as an alias leads to it: simp rewrites the views
          to that source first, whichever clauses are transparent*)
        val part_paths =
          kept |> map_filter (fn (((_, (views, _)), _), (_, alias)) =>
            if alias orelse null views then NONE else SOME views);
        fun has_name j =
          is_some (nth value_positions j) andalso
          let val views = #1 (strip_views thy2 (#2 (Term.dest_comb (read_field thy2 p_D j lhs))))
          in not (exists (fn path => is_prefix (op =) path views) part_paths) end;
        val whole =
          whole_term |> Option.map (fn ((t, pos), _) =>
            let
              val origin = From_Clause pos;
              val fields = the_single (proved [(Read origin, ([], t))] [(0, false)]);
            in
              {path = [], term = t, fields = fields,
               equation = stored_equation ctxt2 lhs [] fields NONE, forward = NONE,
               origin = origin, in_simp = false}
            end);
        val instance = entry sources whole (map_index (has_name o #1) fields_D);
        (*this member provides the views of its major chain that nothing provides yet*)
        val provider: provider =
         {member = cname, shown = xname, theory = Context.theory_base_name thy,
          pos = Binding.pos_of b, layers = layers_of thy p_D};
        fun provide f =
          map_providers (Symtab.map_default (f, Symtab.empty)
            (fold (fn layer => Symtab.default (layer, provider)) (#layers provider)));
      in
        ({instance = instance_of thy2 instance, term = lhs},
          thy2
          (*a global instance without parameters is computable*)
          |> null params ? Code.declare_default_eqns_global [(code_eq, true)]
          |> put_instance instance
          |> add_instance_values instance
          |> (case family of SOME f => provide f | NONE => I))
      end;
  in
    {equalities = equalities,
     define =
      if define then defined
      else
        fn _ => fn thy =>
          let val {entry, term, ...} = the provided
          in ({instance = instance_of thy entry, term = term}, thy) end}
  end;

end;
