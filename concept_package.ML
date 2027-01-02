(*  Title:      concept_package.ML

The command concept: its header, the predicate of a concept with its rules, and the named target
of its block.  The facts that concept_instance proves of an instance constant are kept here, with
those of the concepts: the type layer knows no predicate but concept.
*)

(*Facts in their global forms: theorems made global, each with the attributes that evaluate
  left for it, whose arguments have left the context with it.  Made by transform and export
  alone, each of which takes the theorems and the arguments from one source: transform moves
  both by one morphism; export moves both out of one block that assumes A, the arguments by
  morphism.  Stored and declared by store and declare alone*)
signature CONCEPT_GLOBAL_FACTS =
sig
  type T
  (*the morphism by which a fact and the arguments of its attributes leave a context that
    assumes A.  A fact with no hyps leaves as it is, its fixed variables made schematic: a caller
    may export its theorems by its own means first*)
  val leaving: Proof.context -> term option -> {export: morphism, as_it_is: morphism} -> morphism
  val transform: morphism -> Attrib.fact list -> T
  (*from the working context of a block that assumes A to the theory*)
  val morphism: term option -> local_theory -> morphism
  (*the facts of a block that assumes A: their local forms, for the caller, and their global
    forms*)
  val export: term option -> Attrib.fact list -> local_theory ->
    (Attrib.fact list * T) * local_theory
  (*the premises that leaving puts in front of a fact that exists already in a context that
    assumes A; NONE where it leaves as a result*)
  val existing_premises: term option -> thm -> cterm list option
  (*the assumptions that export makes premises of a result, in order*)
  val result_premises: local_theory -> cterm list
  (*from the working context to a level, of a block that assumes A, that keeps local forms*)
  val to_level: term option -> local_theory -> Proof.context -> morphism
  (*facts whose attributes go on to the consumes of their stored form, as in store*)
  val concept_consumes: Attrib.fact list -> Attrib.fact list
  val dest: T -> Attrib.fact list
  val store: string -> T -> theory -> (string * thm list) list * theory
  val declare: string -> T -> Proof.context -> Proof.context
end;

signature CONCEPT_PACKAGE =
sig
  type clause = (string * Position.T) list * string
  type item =
   {name: binding, typ: string, mixfix: mixfix, where_: (Position.T * clause list) option}
  datatype header_element =
    Assumes of (Attrib.binding * (string * string list) list) list *
      (binding * string option * mixfix) list * (indexname * string) list |
    Abbrevs of (indexname * string) list
  type header =
   {no_type_reuse: bool, args: (string * string option) list, name: binding,
    major: string option, items: item list, elements: header_element list}
  val name: binding parser
  val path: (string * Position.T) list parser
  val header: header parser
  val dest_written: theory -> typ -> Concept_Type.parent option
  val bad_syntax: string -> string list -> Position.T -> string
  val cut_with: (Position.T -> string) -> 'a parser -> 'a parser
  val check_assumption_names: (binding * string list) list -> unit
  val conjoined_concept_facts: Proof.context -> term -> term list
  datatype kind =
    Major of string | View of string * string | Edge of string * string list | Plain
  type component = {kind: kind, name: Thm_Name.T option, rule: thm}
  type concept =
   {name: string, def: thm, components: component list, construction: thm,
    header_assumes: Attrib.fact list, header_rules: thm list}
  type entailment = {distance: int, entailment: thm}
  val get_concept: theory -> string -> concept option
  val the_concept: theory -> string -> concept
  (*the name space of the concepts, as Locale.locale_space is that of the locales*)
  val concept_space: theory -> Name_Space.T
  (*the name of an assumption as a complaint has it: quoted, with its position*)
  val quoted_name: binding -> string
  val header_assumes: theory -> string -> Attrib.fact list
  val header_rules: theory -> string -> thm list
  val entailment: theory -> string -> string -> entailment option
  (*... ==> concept u for a theorem ... ==> C t, u being t below the views of major parents*)
  val concept_below: Proof.context -> thm -> thm
  val ancestor_names: theory -> string -> string list
  (*the entailments as the search reads them, those of the definitions with those that the user
    registers by their propositions (30 of CONCEPT_DESIGN_B_REASONING.md)*)
  val entailment_in_search: theory -> string -> string ->
    {distance: int, entailment: thm lazy} option
  (*those of them that the user registered, from the first concept to the second, each with the
    name of its registration*)
  val registered_in_search: theory -> string -> string -> {thm: thm, name: Thm_Name.T} list
  (*those that the user registered by which the search gets this concept from another*)
  val registered_to: theory -> string -> {thm: thm, name: Thm_Name.T} list
  val rows_in_search: theory -> string -> string list
  (*the closure of the registered entailments: a change of them gives a value that is not
    pointer_eq to the old one*)
  val registered_closure: theory -> {distance: int, path: term list} Symtab.table Symtab.table
  val is_registered_entailment: theory -> term -> bool
  val register_entailment: term -> thm -> theory -> theory
  val delete_entailment: term -> theory -> theory
  val view_rules: theory -> string -> {rule: thm, concept: string, views: string list} list
  val view_facts: theory -> string -> (binding * thm) list
  val presupposed: theory -> term -> (string * term) list
  val major_kind: theory -> string -> kind
  val edge_of_kind: theory -> kind -> (string * string list) option
  val parent_edges: theory -> string -> (string * string list) list
  type step = string * string * string list
  val along_parent_edges: (term -> bool) -> theory -> string * term ->
    (string * term * step list) list
  val by_steps: theory -> step list -> thm -> thm
  val concepts_given: theory -> string -> string list
  val gives_concept: theory -> string -> string -> bool
  val along_parent_edges_to: theory -> string -> string * term -> (string * term * step list) list
  val below_views: theory -> term -> term list
  val given_along_parent_edges: (string -> string list) -> theory -> string * term -> term ->
    string list
  val gives_along_parent_edges: theory -> string * term -> string * term -> bool
  val steps_in_search: theory -> string * term -> term -> (string * step list) list
  val along_parent_edges_in_search: (term -> bool) -> theory -> string * term ->
    (string * term * step list) list
  val given_in_search: theory -> string * term -> term -> string list
  val dest_fact: theory -> term -> (string * string * term) option
  (*the parent edge that a proposition about the structure is: its concept and views*)
  val dest_edge: theory -> term -> term -> (string * string list) option
  val fill_concept_premise: Proof.context -> int -> thm -> thm -> thm option
  val refuse_fill: Proof.context -> {first: bool} -> Position.T -> int -> thm -> thm -> unit
  val no_concept_premise: Proof.context -> thm -> 'a
  val atomize: Proof.context -> binding -> term -> term * thm
  val holds: string -> term -> term
  val conjuncts: int -> thm -> thm list
  type instance_facts = {destructions: (string * thm) list, of_concept: thm}
  val add_instance_facts: string -> instance_facts -> theory -> theory
  val instance_facts: theory -> string -> instance_facts option
  val ambient_of: theory -> string -> thm option
  val check_reserved_name: string -> string list -> binding -> unit
  val item_rules: string
  val note_fact: string -> binding -> thm list -> theory -> theory
  structure Declared: HOOKS where type arg = string and type state = theory
  structure Block_Printed: HOOKS where type arg = local_theory and type state = Pretty.T list
  val name_hint: thm -> Thm_Name.T
  val save_hint: thm -> thm -> thm
  val evaluate: Proof.context -> Attrib.fact list -> Attrib.fact list list
  val as_stored: Attrib.fact list -> (string * thm list) list -> Attrib.fact list
  val shift_consumes: int -> thm -> thm
  structure Global_Facts: CONCEPT_GLOBAL_FACTS
  type noted = {concept: string, kind: string, facts: Attrib.fact list}
  structure Noted: HOOKS where type arg = noted and type state = local_theory
  val auto_extraction: bool Config.T
  structure Header_Symbols: HOOKS
    where type arg =
      {concept: string, fields: (binding * typ * mixfix) list, qualifiers: binding list}
    and type state = theory
  structure For_Variables: HOOKS
    where type arg = Proof.context * string * (binding * string option * mixfix) list
    and type state = unit
  structure Header_Reading: HOOKS
    where type arg = {concept: string}
    and type state = Proof.context * (binding * term list) list list
  structure Header_Checked: HOOKS
    where type arg =
      {context: Proof.context, concept: string, S: term, assumptions: (binding * term list) list}
    and type state = unit
  structure Clause_Refused: HOOKS
    where type arg = Proof.context * term list and type state = string
  type read_assumption =
   {name: binding, undeclared: string list list, unused_for: string list list,
    added: Token.src list}
  val declare': (Proof.context -> binding -> term list -> Token.src list) -> header -> theory ->
    (concept * read_assumption list) * theory
  val declare: header -> theory -> concept * theory
  datatype place = In_Concept of string | In_Instance of string | Outside
  val place_of: Proof.context -> place
  val record_prefix: string -> string list -> theory -> theory
  val recorded_prefixes: theory -> string -> string list
  val parent_chain: theory -> string -> string list
  val qualifiers: theory -> string -> string list
  datatype whose =
      Concept_Block of {concept: string, axiom: binding, prop: term}
    | Instance_Context of {instance: string, axiom: binding, rule: thm}
  type block =
   {whose: whose, path: string list, name: string, fixes: (string * typ) list,
    chain: theory -> string list, errors: {global_interpretation: string, sublocale: string}}
  type defined = {whose: whose, binding: binding, mixfix: mixfix, lhs: term}
  structure Defined: HOOKS where type arg = defined and type state = local_theory
  val concept_block: theory -> string -> block
  val target: block -> Named_Target.other_target
  val check_concept: theory -> xstring * Position.T -> string
  val check_constant: string -> binding -> Proof.context -> unit
  val printed_const: Proof.context -> string -> string
  val strict_mode: bool Config.T
  val check_fact_name: string -> binding -> Proof.context -> unit
  val check_instance_name: binding -> Proof.context -> unit
  val check_family_name: binding -> Proof.context -> unit
  val block_of: Proof.context -> string option
  val block_abbrevs: Proof.context -> (indexname * term) list
  val on_level: Context.generic -> bool
  val coming_premises: Proof.context -> thm -> cterm list option
  val put_coming_premises: cterm list -> Proof.context -> Proof.context
  val pretty_constant: theory -> string -> Pretty.T
  val pretty_constants: theory -> header -> Pretty.T
end;

structure Concept_Package: CONCEPT_PACKAGE =
struct

(** the header **)

(* syntax *)

(*a where clause: the segments of its path, and its right-hand side*)
type clause = (string * Position.T) list * string;

(*what follows = in a header: the major parent, a type, if any; then named items, each a field
  or a parent with a qualifier, which only its type tells apart; then assumes and abbrevs in
  writing order.  An assumes has the variables of its for and the term bindings of its where,
  which hold in its propositions only*)
type item =
 {name: binding, typ: string, mixfix: mixfix, where_: (Position.T * clause list) option};
datatype header_element =
  Assumes of (Attrib.binding * (string * string list) list) list *
    (binding * string option * mixfix) list * (indexname * string) list |
  Abbrevs of (indexname * string) list;
type header =
 {no_type_reuse: bool, args: (string * string option) list, name: binding,
  major: string option, items: item list, elements: header_element list};

(*the assumptions of the assumes among the elements of a header, in order*)
fun assumptions_of elems = maps (fn Assumes (asms, _, _) => asms | Abbrevs _ => []) elems;

(*the approved text of a command, at a position: the lines of its correct use after the first*)
fun bad_syntax command example pos =
  cat_lines
    (("Bad syntax" ^ Position.here pos ^ ". The correct syntax of " ^ command ^ " is:") ::
      example);

(*a parser whose failure is final, with a text at the first token that it was given: that of
  the smallest construct that cannot be read, or the token after the end of what can*)
fun cut_with text parser =
  Scan.!! (fn (toks: Token.T list, _) => fn () =>
    text (case toks of tok :: _ => Token.pos_of tok | [] => Position.none)) parser;

val concept_syntax =
  bad_syntax "concept"
   ["  concept 'a ordered_group = \"'a group\"",
    "    + ord: \"'a order\" where carrier = carrier",
    "    + norm :: \"'a \<Rightarrow> real\"",
    "    + assumes mono: \"x \<sqsubseteq>\<^bsub>ord\<^esub> y \<Longrightarrow> x * z \<sqsubseteq>\<^bsub>ord\<^esub> y * z\"",
    "    + assumes nonneg: \"0 \<le> norm x\" and zero: \"norm x = 0 \<longleftrightarrow> x = \<one>\" for x",
    "    + abbrevs ?sq = \"\<lambda>x. x * x\"",
    "    + assumes square: \"norm (?sq x) \<le> ?n + ?n\" for x where ?n = \"norm x\"",
    "The parent has no name; every component and every assumption has one"];

fun cut parser = cut_with concept_syntax parser;

(*a name without qualifier*)
val name =
  Parse.binding :|-- (fn b =>
    if Binding.is_empty b orelse Long_Name.is_qualified (Binding.name_of b) then Scan.fail
    else Scan.succeed b);

(*the segments of a path of identifiers, each with its position*)
val path =
  Parse.position (Parse.short_ident || Parse.long_ident) >> (fn (s, pos) =>
    let
      fun segments [] = []
        | segments syms =
            let val (seg, rest) = chop_prefix (fn (s, _) => s <> ".") syms in
              (Symbol_Pos.content seg, Position.range_position (Symbol_Pos.range seg)) ::
                segments (drop 1 rest)
            end;
    in segments (Symbol_Pos.explode (s, pos)) end);

val clause: clause parser = path --| Parse.$$$ "=" -- cut Parse.term;

val item: item parser =
  name --| (Parse.$$$ ":" || Parse.$$$ "::") -- cut Parse.typ -- Parse.opt_mixfix --
    Scan.option (Parse.position Parse.where_ -- cut (Scan.repeat1 clause))
  >> (fn (((b, T), mx), wh) =>
    {name = b, typ = T, mixfix = mx, where_ = Option.map (apfst #2) wh});

val assumption = name -- Parse.opt_attribs --| Parse.$$$ ":" -- cut (Scan.repeat1 Parse.propp);

(*each assumption is cut on its own: the one after "and" too.  The for and the where end the
  clause: an "and" after them joins variables, as in assume ... for, or term bindings*)
val assumes =
  Parse.$$$ "assumes" |-- Parse.and_list1 (cut assumption) -- Parse.for_fixes --
    Scan.optional (Parse.where_ |-- cut Parse_Spec.abbrevs) [] >> (Assumes o Scan.triple1);

val abbrevs = Parse.$$$ "abbrevs" |-- cut Parse_Spec.abbrevs >> Abbrevs;

(*the option no_type_reuse in parentheses before the type parameters: "(" followed by anything
  but a type variable.  It is read as a name and not a keyword, so that another word in its
  place is bad syntax*)
val no_type_reuse =
  Scan.optional
    (Parse.$$$ "(" -- Scan.ahead (Scan.one (not o Token.is_kind Token.Type_Ident)) |--
      cut (Parse.name :|-- (fn x => if x = "no_type_reuse" then Scan.succeed true else Scan.fail)
        --| Parse.$$$ ")"))
    false;

val header: header parser =
  no_type_reuse -- cut Parse.type_args_constrained -- cut name --| cut (Parse.$$$ "=") --
  cut (item >> (fn it => (NONE, [it])) || Parse.typ >> (fn T => (SOME T, []))) --
  Scan.repeat (Parse.$$$ "+" |-- item) --
  Scan.repeat (Parse.$$$ "+" |-- cut (assumes || abbrevs))
  >> (fn (((((no_reuse, args), b), (major, first)), items), elems) =>
    {no_type_reuse = no_reuse, args = args, name = b, major = major, items = first @ items,
     elements = elems});


(* types *)

(*the concept that a type as it is written names, with its type arguments: a type abbreviation
  that is expanded would name the concept owning the type*)
fun dest_written thy (Type (c, Ts)) =
      if is_some (Concept_Type.get_info thy c) then SOME (Ts, c) else NONE
  | dest_written _ _ = NONE;

(*the concept's full name, its own fields, each with its type and the mixfix that the parser
  has, and its own qualifiers in the order of the header, before the type exists: zone D, whose
  file is loaded after this one, registers the templates and the name keys
  (concept_D_header_steps_interface_2026-12-13.md (i))*)
structure Header_Symbols =
  Hooks(type arg =
      {concept: string, fields: (binding * typ * mixfix) list, qualifiers: binding list}
    type state = theory);

(*the type of a concept from the items of its header: the first parent without a name is the
  major parent, a named item is a parent with a qualifier when its type names a concept, else a
  field.  parse: the assumptions of the header, for the where clauses
  (Concept_Type.declare_with_assumptions)*)
fun declare_type parse ({no_type_reuse, args, name = b, major, items, ...}: header) thy =
  let
    val ctxt0 = Proof_Context.init_global thy;
    val args' = map (apsnd (Typedecl.read_constraint ctxt0)) args;
    val ctxt = fold (Variable.declare_typ o TFree) args' ctxt0;
    val expand = Proof_Context.cert_typ ctxt;
    (*read together, as record reads its fields: a sort written in one type holds in all*)
    val (major_T, item_Ts) =
      Syntax.read_typs (Type.set_mode Type.mode_abbrev ctxt) (the_list major @ map #typ items)
      |> chop (length (the_list major));
    val parent =
      (case major_T of
        [T] =>
          (case dest_written thy T of
            SOME (Ts, c) => SOME (map expand Ts, c)
          | NONE =>
              error ("The parent type " ^ quote (Syntax.string_of_typ ctxt T) ^ " of concept " ^
                quote (Binding.name_of b) ^ " must be a concept type, such as \"'a group\""))
      | _ => NONE);
    val items' =
      (items ~~ item_Ts) |> map (fn ({name = x, mixfix, where_, ...}, T) =>
        (case (dest_written thy T, where_) of
          (SOME (Ts, c), _) =>
            if Mixfix.is_empty mixfix then
              Concept_Type.View
               {qualifier = x, parent = (map expand Ts, c), where_ = these (Option.map #2 where_)}
            else error (concept_syntax (Mixfix.pos_of mixfix))
        | (NONE, NONE) =>
            (case mixfix of
              Structure _ => error (concept_syntax (Mixfix.pos_of mixfix))
            | _ => Concept_Type.Field (x, expand T))
        | (NONE, SOME (pos, _)) => error (concept_syntax pos)));
    val fields =
      (items ~~ items') |> map_filter (fn ({mixfix, ...}: item, Concept_Type.Field (x, T)) =>
          SOME (x, T, mixfix)
        | _ => NONE);
    val qualifiers =
      map_filter (fn Concept_Type.View {qualifier, ...} => SOME qualifier | _ => NONE) items';
    (*the sorts of the type parameters that the types determine*)
    val Ts = maps #1 (the_list parent) @ maps Concept_Type.item_types items';
    val ctxt' = fold Variable.declare_typ Ts ctxt;
    val args'' = map (Proof_Context.check_tfree ctxt') args';
  in
    thy
    |> Header_Symbols.invoke (Context.Theory thy)
      {concept = Sign.full_name thy b, fields = fields, qualifiers = qualifiers}
    |> Concept_Type.declare_with_assumptions parse
      {name = b, args = args'', parent = parent, items = items', no_type_reuse = no_type_reuse}
  end;


(* assumptions *)

(*the name of an assumption as a complaint has it: quoted, with its position*)
fun quoted_name (a: binding) = quote (Binding.name_of a) ^ Position.here (Binding.pos_of a);

(*the name of the assumption a is that of the assumption first, which says the propositions
  props as they are written*)
fun name_used_twice a first props =
  error ("The name " ^ quoted_name a ^ " is already used by another assumption" ^
    Position.here (Binding.pos_of first) ^ ": " ^ commas (map quote props));

(*the names of assumptions in their order, each with the propositions that it says as they
  are written: the first name that comes again is refused, with the assumption that used it
  first*)
fun check_assumption_names (named: (binding * string list) list) =
  ignore
    (fold (fn (a, props) => fn seen =>
      (case AList.lookup (op =) seen (Binding.name_of a) of
        SOME (first, props') => name_used_twice a first props'
      | NONE => (Binding.name_of a, (a, props)) :: seen)) named []);

(*the conjuncts of a premise that is a conjunction, nested ones flattened, that are each a
  concept predicate applied to a term, in their order; none for any other premise.  Nothing
  under a quantifier or an implication is looked at*)
fun conjoined_concept_facts ctxt prem =
  (case HOLogic.conjuncts (Object_Logic.drop_judgment ctxt prem) of
    [_] => []
  | conjuncts => filter (Concept.is_concept_prop ctxt) conjuncts);

(*what flex mode warns of is an error: a choice of the user (CONCEPT_FACT_ENTRY_PLAN.md 3.6),
  read here and in concept_reasoner.ML*)
val strict_mode = Attrib.setup_config_bool \<^binding>\<open>concept_strict_mode\<close> (K false);

(*the approved text where the propositions of the assumption a, parsed and without constraints,
  have concept facts inside a conjunction (CONCEPT_DESIGN_D_NOTATION.md 3.2, 12.3): a warning, an
  error in strict mode.  The facts are printed as parsed, without the uncheck phases, which
  expect a checked term*)
fun check_conjoined ctxt a props =
  (case distinct (op aconv) (maps (conjoined_concept_facts ctxt) props) of
    [] => ()
  | facts =>
      let
        val strict = Config.get ctxt strict_mode;
        val print = quote o Pretty.string_of o Syntax.unparse_term ctxt;
        val (subject, rest) =
          (case facts of
            [_] =>
              ("The concept fact ",
                " be an assumption of its own, but in assumption " ^ quoted_name a ^
                  " it appears inside a conjunction")
          | _ =>
              ("The concept facts ",
                " each be an assumption of their own, but in assumption " ^ quoted_name a ^
                  " they appear inside a conjunction"));
      in
        (if strict then error else warning)
          (subject ^ Concept_Type.commas_and (map print facts) ^
            (if strict then " must" else " should") ^ rest)
      end);

(*the variables of a for as written, with the keyword as written, before they are fixed: zone D,
  whose file is loaded after this one, refuses (structure) and \<index> on them
  (CONCEPT_DESIGN_A_DECLARATION.md 1.4; CONCEPT_DESIGN_D_NOTATION.md 2.11)*)
structure For_Variables =
  Hooks(type arg = Proof.context * string * (binding * string option * mixfix) list
    type state = unit);

(*the context in which the clauses are checked, with the assumptions per clause, each by its
  name with its propositions, parsed and closed, not checked: zone D's, given the concept's full
  name, which hands back the same shape with some propositions in their checked form
  (concept_D_header_steps_interface_2026-12-13.md (iii))*)
structure Header_Reading =
  Hooks(type arg = {concept: string}
    type state = Proof.context * (binding * term list) list list);

(*the assumptions as define gets them, with the context that Header_Reading gave: each by its
  name with its propositions, checked, closed and over the structure S, in the order of the
  header.  Zone D compares them with its reading of the header (CONCEPT_DESIGN_D_NOTATION.md 6,
  12.3)*)
structure Header_Checked =
  Hooks(type arg =
      {context: Proof.context, concept: string, S: term, assumptions: (binding * term list) list}
    type state = unit);

(*the message of the refusal of a clause that its check has read, with the context of that check
  and the propositions as given to it: zone D adds what it says of structures left unmarked
  (CONCEPT_DESIGN_D_NOTATION.md 9.5)*)
structure Clause_Refused = Hooks(type arg = Proof.context * term list type state = string);

(*the variables of a for fixed as in a proof body (Variable.focus_params): a variable of the for
  hides a name of the header, as \<And> does*)
fun fix_for vars ctxt =
  ctxt
  |> Variable.set_body true
  |> Proof_Context.add_fixes_cmd vars
  ||> Variable.restore_body ctxt;

(*A group of term bindings sees the preceding groups, not itself.  Expand inherited bindings at
  each use, after inserting the still untyped local terms.  The bindings of the where of an
  assumes stand for their texts in its propositions: they are read nowhere else, and no later
  element sees them.  Of each assumes, its clause with the parser of its propositions, given the
  context with the variables of its for; then the groups of the abbrevs*)
fun parse_abbrevs preliminary ctxt inherited elems =
  let
    val inherited' = map (apsnd Term.close_schematic_term) inherited;
    val expand = Expression.expand_abbrevs inherited';
    (*Before the views exist, skip a proposition that does not parse, or that uses a right-hand
      side that does not parse; the final pass reports the error.  A parse error is ERROR, or
      EXCEPTIONS where every parse tree fails to decode or, among several, to check
      (Syntax_Phases.parse_term)*)
    fun available read x =
      if preliminary then (SOME (read x) handle ERROR _ => NONE | Exn.EXCEPTIONS _ => NONE)
      else SOME (read x);
    fun subst (env, []) t = SOME (Term.subst_Vars env t)
      | subst (env, missing) t =
          if exists (member (op =) missing) (Term.add_var_names t []) then NONE
          else SOME (Term.subst_Vars env t);
    fun bind (xi, NONE) (env, missing) = (env, insert (op =) xi missing)
      | bind (xi, SOME t) (env, missing) =
          (AList.update (op =) (xi, t) env, remove (op =) xi missing);
    (*a dummy would be another variable at each use*)
    fun no_dummies t =
      Term.no_dummy_patterns t handle TERM _ => error "Illegal dummy pattern(s) in term";
    fun parse_group ctxt' bs state =
      let
        val parsing =
          Expression.parse_context (Proof_Context.set_mode Proof_Context.mode_schematic ctxt')
            (#1 state @ inherited');
        val parse = Syntax.parse_term parsing #> no_dummies;
        val ts = map (apsnd (available parse #> Option.mapPartial (subst state))) bs;
      in (map_filter (fn (xi, t) => Option.map (pair xi) t) ts, fold bind ts state) end;
    fun step (Abbrevs bs) (groups, state) =
          let val (group, state') = parse_group ctxt bs state
          in ([], (group :: groups, state')) end
      | step (Assumes (asms, vars, bs)) (st as (_, state)) =
          let
            (*disambiguation checks each parse tree with the bindings written in
              (Expression.parse_context); the check after substitution rejects unbound
              schematic variables*)
            fun read ctxt' =
              let
                val (_, state' as (env, _)) = parse_group ctxt' bs state;
                val parsing = Expression.parse_context ctxt' (env @ inherited');
              in available (Syntax.parse_prop parsing) #> Option.mapPartial (subst state')
                #> Option.map expand #> the_list end;
          in ([(read, (asms, vars))], st) end;
    val (uses, (groups, _)) = fold_maps step elems ([], ([], []));
  in (uses, rev groups) end;

(*an assumes clause parsed in ctxt with the variables of its for fixed: each proposition parsed
  as read says (parse_abbrevs) and closed over its undeclared variables on its own*)
fun parse_clause ctxt read
    ((assumes, vars):
      (Attrib.binding * (string * string list) list) list *
        (binding * string option * mixfix) list) =
  let
    val _ = For_Variables.invoke (Context.Proof ctxt) (ctxt, "for", vars) ();
    val (xs, clause_ctxt) = fix_for vars ctxt;
    val parse = read clause_ctxt;
    val parsed = map (maps (parse o #1) o #2) assumes;
    val closed =
      (map o map) (Specification.close_form clause_ctxt [] [])
        (Specification.dummy_frees clause_ctxt [] parsed);
  in {fixed = xs, context = clause_ctxt, parsed = parsed, closed = closed} end;

(*the assumptions as closed propositions over the structure S alone, in the order of the
  header, with the context in which they are checked: there S, the fields and the parents
  with a qualifier are variables; and the groups of the abbrevs among elems, over S too.
  elems: the elements of the header, with the sources of the attributes checked.  inherited:
  the term bindings that the block of the major parent sees, over S (inherited_abbrevs).
  Every clause is parsed in the context of the header (parse_clause) before any is checked;
  each is checked, as Header_Reading hands its propositions back, in the context that
  Header_Reading gives, with the variables of its for fixed again.  Those of a clause are
  checked together, then each is closed over the variables of the for.  The arguments of the
  attributes are read in the context that Header_Reading gives (define).  With each
  assumption, per proposition, the variables that the command closed by itself and those of
  the for that do not occur in it (read_assumption).  Header_Checked is told the result*)
fun read_assumptions thy name inherited elems =
  let
    val cname = Long_Name.base_name name;
    val {context = ctxt, S, substitution} = Concept_Type.header_context thy name;
    val asms = assumptions_of elems;
    val _ = asms |> List.app (fn (_, props) =>
      if forall (null o #2) props then () else error "Illegal term bindings in context element");
    val _ =
      check_assumption_names
        (asms |> map (fn (a, props) =>
          (#1 a, map (Input.string_of o Syntax.read_input o #1) props)));
    (*a type variable that is no type parameter: written, or left by type inference*)
    val determined = Term.add_tfreesT (fastype_of S) [];
    val export = Concept_Type.substitute substitution;
    val (uses, groups) = parse_abbrevs false ctxt inherited elems;
    val clauses = map #2 uses;
    (*a clause parsed: the variables of its for, its closed propositions, and the type variables
      that the user wrote, in the propositions and in the for*)
    fun parse read (clause as (assumes, _)) =
      let
        val {fixed = xs, context = clause_ctxt, parsed, closed} =
          parse_clause ctxt read clause;
        (*per proposition, the free variables that the user wrote*)
        val written_frees =
          (map o map) (fn prop => Variable.add_free_names clause_ctxt prop []) parsed;
        (*the concept has no predicate yet: its name would be closed as a variable*)
        val _ = (assumes ~~ written_frees) |> List.app (fn ((a, _), frees) =>
          if exists (fn names => member (op =) names cname) frees
          then
            error ("The assumption " ^ quoted_name (#1 a) ^ " uses " ^ quote cname ^
              " itself, which is a circular reference")
          else ());
        val _ = (assumes ~~ parsed) |> List.app (fn ((a, _), props) =>
          check_conjoined clause_ctxt (#1 a) (map Type.strip_constraints props));
        val written =
          filter (String.isPrefix "'")
            (fold Term.add_tfree_namesT (map_filter (Variable.default_type clause_ctxt) xs)
              ((fold o fold) Term.add_tfree_names parsed []));
      in (xs, closed, written, written_frees) end;
    val parsed_clauses = map (uncurry parse) uses;
    val (checking_ctxt, assumptions) =
      Header_Reading.invoke (Context.Proof ctxt) {concept = name}
        (ctxt,
          map2 (fn (assumes, _) => fn (_, closed, _, _) =>
              map2 (fn (a, _) => pair (#1 a)) assumes closed)
            clauses parsed_clauses);
    val header_ctxt = fold Variable.bind_abbrev inherited checking_ctxt;
    val checked_groups = Expression.check_abbrevs header_ctxt groups;
    fun read_clause ((assumes, vars), ((xs0, closed, written, written_frees), asms)) =
      let
        (*the for fixed again, not visible: parse_clause has reported its variables*)
        val (xs, clause_ctxt) =
          checking_ctxt
          |> Context_Position.set_visible false
          |> fix_for vars
          ||> Context_Position.restore_visible checking_ctxt;
        (*the variables of the for by their names in this context*)
        val rename =
          Term.map_aterms (fn a as Free (x, T) =>
              (case AList.lookup (op =) (xs0 ~~ xs) x of
                SOME x' => Free (x', T)
              | NONE => a)
            | a => a);
        (*each proposition is a statement of its own (CONCEPT_DESIGN_A_DECLARATION.md 2.2)*)
        val check_ctxt = Proof_Context.separate_statements clause_ctxt;
        val parsed = map rename (maps #2 asms);
        val checked = Syntax.check_props check_ctxt parsed;
        (*the variables of the for with the types that the check gave them, each bound by the
          name that the user wrote (Proof.gen_assume)*)
        val params =
          #1 (fold_map Proof_Context.inferred_param xs
            (fold Variable.declare_term checked clause_ctxt));
        val close = Logic.close_prop (map (Binding.name_of o #1) vars ~~ map Free params) [];
        val propss = unflat closed (map close checked);
        fun refuse msg =
          error (Clause_Refused.invoke (Context.Proof check_ctxt) (check_ctxt, parsed) msg);
        val _ = (assumes ~~ propss) |> List.app (fn ((a, _), props) =>
          props |> List.app (fn prop =>
            (case subtract (op =) determined (Term.add_tfrees prop []) of
              [] => ()
            | extra =>
                refuse
                  (case filter (member (op =) written o #1) extra of
                    [] =>
                      "The assumption " ^ quoted_name (#1 a) ^ " " ^
                        Undetermined_Types.message checking_ctxt
                          (Undetermined_Types.to_annotate determined prop)
                  | named => Concept_Type.extra_type_variables_message cname named))));
        (*per proposition: the variables that the command closed by itself, the head binders of
          the checked proposition that bind a name the user wrote: those of the close, since
          the user's own outermost \<And> binds its name everywhere, but in the text that a where
          inserted, and a dummy's name is internal; the check has dropped those that the
          notation reads (zone D).  And the variables of the for, by the names that the user
          wrote, that do not occur in it*)
        val for_names = xs ~~ map (Binding.name_of o #1) vars;
        fun read_variables frees prop =
          let val occurring = Term.add_free_names prop [] in
            (distinct (op =) (filter (member (op =) frees) (map #1 (Term.strip_all_vars prop))),
             map_filter (fn (x, b) => if member (op =) occurring x then NONE else SOME b)
              for_names)
          end;
        val (undeclared, unused_for) =
          split_list (map2 read_variables (flat written_frees) checked);
      in
        map2 (fn (a, _) => fn (props, (undeclared, unused_for)) =>
            ((a, map export props), {undeclared = undeclared, unused_for = unused_for}))
          assumes (propss ~~ (unflat closed undeclared ~~ unflat closed unused_for))
      end;
    val read = maps read_clause (clauses ~~ (parsed_clauses ~~ assumptions));
    val _ =
      Header_Checked.invoke (Context.Proof checking_ctxt)
        {context = checking_ctxt, concept = name, S = S,
         assumptions = map (fn (((b, _), props), _) => (b, props)) read} ();
  in
    ({context = header_ctxt, S = S, substitution = substitution},
      (map o map o apsnd) export checked_groups, read)
  end;


(** concepts **)

val dest_fact = Concept_Type.dest_fact;

(*a proposition D u about the structure S, for a concept D other than the base, u being S under
  views of major parents: D with the constants of the views, the one applied first at the head*)
fun dest_edge thy S prop =
  (case dest_fact thy prop of
    SOME (D, _, t) =>
      let val (views, u) = Concept_Type.strip_major_views thy t in
        if u aconv S andalso D <> Concept_Type.base_name thy
        then SOME (D, map dest_Const_name views)
        else NONE
      end
  | NONE => NONE);

(*what a conjunct of the predicate's definition says.
  Major: this concept holds of the structure: the major parent of a concept without a type of
    its own, or the predicate concept, for a concept without a major parent;
  View: this concept holds of this view of the structure, by its constant: the view of a parent
    with a qualifier, or that of the major parent of a concept with a type of its own;
  Edge: an assumption D u: this concept holds of the structure under these views of major
    parents, the one applied first at the head; of the structure itself where there is none;
  Plain: any other assumption*)
datatype kind =
  Major of string
| View of string * string
| Edge of string * string list
| Plain;

(*the kind of the major component of concept name, Major or View: the major parent's view where
  the concept has a type of its own, else the major parent itself; without a major parent the
  base*)
fun major_kind thy name =
  (case Concept_Type.the_info thy name of
    {parent = NONE, ...} => Major (Concept_Type.base_name thy)
  | {parent = SOME (_, P), views = {name = c, qualifier = NONE, ...} :: _, ...} => View (c, P)
  | {parent = SOME (_, P), ...} => Major P);

(*The records with their theorems as 'thm: theorems as they are handed out, or as the data of
  a theory keep them, without their theory (Concept_Type.stored), so that looking a record up
  costs nothing for the theorems in it.
  name: the theorem of the fact where the declaration stores the rule, as the attributes of its
  assumption leave it; none for the rule to the base; rule: C ?S ==> ...*)
type 'thm component_of = {kind: kind, name: Thm_Name.T option, rule: 'thm};
type component = thm component_of;

(*def: C ?S == ...; components in the order of the definition; construction: ... ==> C ?S;
  header_assumes: the facts of the assumptions of the header that keep attributes, as Noted has
  the facts of a block: the theorems as the theory has them, each with the attributes that were
  left for it; header_rules: the rules C ?S ==> A == True that the declaration put into the
  simpset for assumptions (define), each with the name of its assumption*)
type 'thm concept_of =
  {name: string, def: 'thm, components: 'thm component_of list, construction: 'thm,
   header_assumes: (Attrib.binding * ('thm list * Token.src list) list) list,
   header_rules: 'thm list};
type concept = thm concept_of;

(*from a concept to an ancestor: the number of steps, and C ?S ==> A ?S*)
type 'thm entailment_of = {distance: int, entailment: 'thm};
type entailment = thm entailment_of;

fun map_concept f
    ({name, def, components, construction, header_assumes, header_rules}: 'a concept_of)
    : 'b concept_of =
  {name = name, def = f def,
   components = components |> map (fn {kind, name, rule} =>
     {kind = kind, name = name, rule = f rule}),
   construction = f construction,
   header_assumes = Attrib.map_thms f header_assumes, header_rules = map f header_rules};

fun map_entailment f ({distance, entailment}: 'a entailment_of) : 'b entailment_of =
  {distance = distance, entailment = f entailment};

(*an entailment C ?S ==> D ?S at every type of C that the user registers (30 of
  CONCEPT_DESIGN_B_REASONING.md): the concepts of its premise and of its conclusion, the
  theorem, and its name hint at the registration (name_hint)*)
type registered_entailment =
  {premise: string, conclusion: string, entailment: Concept_Type.stored, name: Thm_Name.T};

(*a concept and its ancestors in the table of entailments, each with the distance to it*)
fun with_ancestors (entailments: Concept_Type.stored entailment_of Symtab.table Symtab.table)
    name =
  (name, 0) ::
    map (apsnd #distance) (these (Option.map Symtab.dest (Symtab.lookup entailments name)));

(*The closure of the registered entailments (30 of CONCEPT_DESIGN_B_REASONING.md), from the
  concept X of the premise of each: the concepts that X entails on one structure through one of
  them or more, each with the least distance and its path, the propositions of the registered
  entailments along it.  A path starts with one from X; before each further one, and after the
  last, a definitional segment goes from a concept to itself or an ancestor, at the distance of
  the table; a registered entailment counts 1.  Among paths of one distance, the first by the
  sequence of the concepts of their registered entailments.  No pair from X to X, none to the
  base, the one concept without ancestors in the table.  A shortest path repeats no concept, so
  cycles end*)
fun close entailments (registered: registered_entailment Termtab.table) =
  let
    val by_premise =
      Termtab.fold (fn (prop, {premise, conclusion, ...}) =>
        Symtab.cons_list (premise, (conclusion, prop))) registered Symtab.empty;
    (*a path: its distance, the concepts of its registered entailments, and their propositions
      in reverse.  The paths that go on from it by a registered entailment from P, P its end or
      an ancestor of its end at the distance d, each with the concept that it reaches*)
    fun further (distance, concepts, props) (P, d) =
      Symtab.lookup_list by_premise P |> map (fn (Y, prop) =>
        ((distance + d + 1, concepts @ [P, Y], prop :: props), Y));
    fun path_ord ((d, concepts, _), (d', concepts', _)) =
      prod_ord int_ord (dict_ord string_ord) ((d, concepts), (d', concepts'));
    val in_order = sort (fn ((path, _), (path', _)) => path_ord (path, path'));
    (*the least path to each concept that a registered entailment reaches, Dijkstra's way: the
      least of those not taken first*)
    fun settle settled [] = settled
      | settle settled ((path, Y) :: paths) =
          if Symtab.defined settled Y then settle settled paths
          else
            settle (Symtab.update (Y, path) settled)
              (in_order (paths @ maps (further path) (with_ancestors entailments Y)));
    fun least path path' = if path_ord (path', path) = LESS then path' else path;
    fun pairs X =
      Symtab.fold (fn (Y, (distance, concepts, props)) =>
          with_ancestors entailments Y |> fold (fn (C, d) =>
            if C = X orelse not (Symtab.defined entailments C) then I
            else
              let val path = (distance + d, concepts, props)
              in Symtab.map_default (C, path) (least path) end))
        (settle Symtab.empty (in_order (further (0, [], []) (X, 0)))) Symtab.empty
      |> Symtab.map (K (fn (distance, _, props) => {distance = distance, path = rev props}));
  in Symtab.map (K o pairs) by_premise end;

(*prefixes: by the name of a concept or an instance, the prefixes under which its declaration,
  its blocks and the import store, each with the number of ancestors of the theory.  given: by
  the name of a concept, the concepts of the concept facts that a fact of it gives along parent
  edges (concepts_given), itself included; made where the concept is declared, which is right
  since the edges of a concept are written there alone and do not change.  registered: the
  entailments that the user registers, by the propositions by which they are registered.
  closure: theirs (close), made again where they change, and at a merge unless the merged ones
  have the propositions of one side, whose closure it keeps, as at almost every merge: side 1's
  where side 2 adds none, as Table.join then returns the table of side 1, else side 2's where the
  merged table is of the size of that of side 2; the closure reads only the propositions and
  their concepts.  No declaration of a concept changes it, since the ancestors of a concept are
  fixed where it is declared*)
structure Data = Theory_Data
(
  type T =
   {concepts: Concept_Type.stored concept_of Name_Space.table,
    entailments: Concept_Type.stored entailment_of Symtab.table Symtab.table,
    prefixes: (int * string) list Symtab.table,
    given: Symset.T Symtab.table,
    registered: registered_entailment Termtab.table,
    closure: {distance: int, path: term list} Symtab.table Symtab.table};
  val empty =
   {concepts = Name_Space.empty_table "concept", entailments = Symtab.empty,
    prefixes = Symtab.empty, given = Symtab.empty, registered = Termtab.empty,
    closure = Symtab.empty};
  fun merge
     ({concepts, entailments, prefixes, given, registered, closure},
      {concepts = concepts', entailments = entailments', prefixes = prefixes', given = given',
       registered = registered', closure = closure'}) =
    let
      val entailments'' = Symtab.merge (K true) (entailments, entailments');
      val registered'' = Termtab.merge (K true) (registered, registered');
    in
     {concepts = Name_Space.merge_tables (concepts, concepts'),
      entailments = entailments'',
      prefixes = Symtab.merge_list (op =) (prefixes, prefixes'),
      given = Symtab.merge (K true) (given, given'),
      registered = registered'',
      closure =
        if pointer_eq (registered'', registered) then closure
        else if Termtab.size registered'' = Termtab.size registered' then closure'
        else close entailments'' registered''}
    end;
);

val unnamed = Binding.name "unnamed";

(*a block stores its facts under its path, added to the naming of the theory; that of a concept
  is the base name of the concept*)
val block_naming = fold Name_Space.mandatory_path;

fun concept_path name = [Long_Name.base_name name];

(*the prefix of these names, with the number of ancestors of the theory; for a theory with its
  own naming, not that of a block*)
fun block_prefix thy path =
  (length (Context.ancestors_of thy),
    Long_Name.qualifier (Name_Space.full_name (block_naming path (Sign.naming_of thy)) unnamed));

(*that a concept, an instance, a block of one, or the import of named copies there stores under
  the prefix of a path in this theory, for the lookup chain of its blocks*)
fun record_prefix name path thy =
  thy |> Data.map (fn {concepts, entailments, prefixes, given, registered, closure} =>
    {concepts = concepts, entailments = entailments,
     prefixes = Symtab.insert_list (op =) (name, block_prefix thy path) prefixes, given = given,
     registered = registered, closure = closure});

(*a concept as it is stored: its theorems are taken where they are used*)
fun stored_concept thy = Name_Space.lookup (#concepts (Data.get thy));

fun concept_space thy = Name_Space.space_of_table (#concepts (Data.get thy));

fun the_stored_concept thy name =
  (case stored_concept thy name of
    SOME concept => concept
  | NONE => error ("Unknown concept " ^ quote name));

fun get_concept thy name =
  stored_concept thy name |> Option.map (map_concept (Concept_Type.stored_in thy));

fun the_concept thy name = map_concept (Concept_Type.stored_in thy) (the_stored_concept thy name);

fun header_assumes thy name =
  Attrib.map_thms (Concept_Type.stored_in thy) (#header_assumes (the_stored_concept thy name));

fun header_rules thy name =
  map (Concept_Type.stored_in thy) (#header_rules (the_stored_concept thy name));

(*the ancestors of a concept, the base included*)
fun ancestors thy name =
  these (Option.map Symtab.dest (Symtab.lookup (#entailments (Data.get thy)) name))
  |> map (apsnd (map_entailment (Concept_Type.stored_in thy)));

(*their names, without taking their theorems*)
fun ancestor_names thy name =
  these (Option.map Symtab.keys (Symtab.lookup (#entailments (Data.get thy)) name));

fun entailment thy name ancestor =
  Symtab.lookup (#entailments (Data.get thy)) name
  |> Option.mapPartial (fn tab => Symtab.lookup tab ancestor)
  |> Option.map (map_entailment (Concept_Type.stored_in thy));

(*every concept gives the predicate concept, and a view of a major parent keeps the hidden field*)
fun concept_below ctxt th =
  let
    val thy = Proof_Context.theory_of ctxt;
    val base = Concept_Type.base_name thy;
    val (C, _, _) = the (dest_fact thy (Thm.concl_of th));
  in
    (if C = base then th else th RS #entailment (the (entailment thy C base)))
    |> Conv.fconv_rule
        (Conv.concl_conv ~1
          (HOLogic.Trueprop_conv (Concept_Type.concept_below_views_conv ctxt)))
  end;


(* entailments as the search reads them *)

(*N and those of its ancestors that the closure has pairs from, each with the distance from N and
  its pairs; none where the closure is empty*)
fun closure_sources thy N =
  let val {entailments, closure, ...} = Data.get thy in
    if Symtab.is_empty closure then []
    else
      with_ancestors entailments N |> map_filter (fn (X, d) =>
        Option.map (fn pairs => (X, d, pairs)) (Symtab.lookup closure X))
  end;

(*the theorem N ?S ==> C ?S along a path of the closure from N: each registered entailment after
  the definitional segment to its premise, and last the segment to C*)
fun path_entailment thy N C path =
  let
    val {registered, ...} = Data.get thy;
    fun segment A B = if A = B then [] else [#entailment (the (entailment thy A B))];
    val (last, ths) =
      fold (fn prop => fn (A, ths) =>
          let val {premise, conclusion, entailment = th, ...} = the (Termtab.lookup registered prop)
          in (conclusion, ths @ segment A premise @ [Concept_Type.stored_in thy th]) end)
        path (N, []);
  in foldl1 (op RS) (ths @ segment last C) end;

(*The entailment of N to C as the search reads it (30 of CONCEPT_DESIGN_B_REASONING.md): the
  least of that of the definitions and those through the closure, from N to itself or by the
  definitions to an ancestor X, then by the pair (X, C), the distances added; at one distance
  that of the definitions first, then the least X.  None from N to N.  path_in_search: the
  distance and the path of one through the closure, none where that of the definitions is
  taken*)
fun path_in_search thy N C =
  let
    val through_closure =
      if N = C then []
      else
        closure_sources thy N |> map_filter (fn (X, d, pairs) =>
          Symtab.lookup pairs C |> Option.map (fn {distance, path} => ((d + distance, X), path)));
  in
    (case sort (prod_ord int_ord string_ord o apply2 #1) through_closure of
      ((distance, _), path) :: _ =>
        if (case entailment thy N C of SOME {distance = d, ...} => d <= distance | NONE => false)
        then NONE else SOME (distance, path)
    | [] => NONE)
  end;

(*the theorem of a path is made where it is used*)
fun entailment_in_search thy N C =
  (case path_in_search thy N C of
    SOME (distance, path) =>
      SOME {distance = distance, entailment = Lazy.lazy (fn () => path_entailment thy N C path)}
  | NONE => Option.map (map_entailment Lazy.value) (entailment thy N C));

(*a registered entailment as it was registered*)
fun as_registered thy ({entailment = th, name, ...}: registered_entailment) =
  {thm = Concept_Type.stored_in thy th, name = name};

(*the registered entailments along that path, in its order*)
fun registered_in_search thy N C =
  these (Option.map #2 (path_in_search thy N C))
  |> map (as_registered thy o the o Termtab.lookup (#registered (Data.get thy)));

(*the registered entailments by which the search gets C, each where it is on the path from the
  concept of its premise to C, in the order of their propositions*)
fun registered_to thy C =
  Termtab.fold_rev (fn (prop, r as {premise, ...}) =>
      (case path_in_search thy premise C of
        SOME (_, path) => member (op aconv) path prop ? cons (as_registered thy r)
      | NONE => I))
    (#registered (Data.get thy)) [];

(*the concepts other than N to which entailment_in_search gives an entailment of N, by the same
  enumeration: the ancestors of N, then the concepts of the pairs of closure_sources*)
fun rows_in_search thy N =
  (case closure_sources thy N of
    [] => ancestor_names thy N
  | sources =>
      distinct (op =) (ancestor_names thy N @ maps (Symtab.keys o #3) sources)
      |> remove (op =) N);

val registered_closure = #closure o Data.get;

(*the registered entailments changed by f, their closure made again where they change*)
fun map_registered f =
  Data.map (fn {concepts, entailments, prefixes, given, registered, closure} =>
    let val registered' = f registered in
      {concepts = concepts, entailments = entailments, prefixes = prefixes, given = given,
       registered = registered',
       closure =
        if pointer_eq (registered', registered) then closure
        else close entailments registered'}
    end);

(*whether the user registers an entailment by this proposition*)
fun is_registered_entailment thy = Termtab.defined (#registered (Data.get thy));

(*the name hint of a theorem; empty where it has none*)
fun name_hint th =
  if Thm.has_name_hint th then Thm.get_name_hint th else Thm_Name.empty;

(*An entailment C ?S ==> D ?S at every type of C that the user registers (30 of
  CONCEPT_DESIGN_B_REASONING.md), by the proposition prop by which the caller knows it.  Its
  name is the name hint of th*)
fun register_entailment prop th thy =
  let val concept_of = #1 o the o dest_fact thy in
    thy |> map_registered (Termtab.update (prop,
      {premise = concept_of (Thm.prem_of th 1), conclusion = concept_of (Thm.concl_of th),
       entailment = Concept_Type.store th, name = name_hint th}))
  end;

fun delete_entailment prop = map_registered (Termtab.delete_safe prop);


(* parent edges *)

(*the concept facts that a structure term presupposes by its head, as the concept with the
  structure, layer by layer down its views: for a view of w that the concept C declares, C w;
  for an instance term, its declared concept*)
fun presupposed thy t =
  let
    fun instance () =
      (case strip_comb t of
        (Const (c, _), args) =>
          (case Concept_Type.get_instance thy c of
            SOME {concept = (_, D), params, ...} =>
              if length args = length params then [(D, t)] else []
          | NONE => [])
      | _ => []);
  in
    (case t of
      Const (c, _) $ w =>
        (case Concept_Type.view_concept thy c of
          SOME C => (C, w) :: presupposed thy w
        | NONE => instance ())
    | _ => instance ())
  end;

(*the concept that a conjunct concludes of the structure under views, with the constants of the
  views, the one applied first at the head: for a view, and for an assumption under views of
  major parents; none for a conjunct on the structure itself*)
fun on_views (View (v, P)) = SOME (P, [v])
  | on_views (Edge (D, views as _ :: _)) = SOME (D, views)
  | on_views _ = NONE;

(*what the rules of a concept conclude of its structure under views, without the rules*)
fun under_views thy name =
  these (Option.map #components (stored_concept thy name)) |> map_filter (on_views o #kind);

(*the rules of a concept C that conclude of its structure under views, C ?S ==> D (V ?S): those
  of its views, that of its major parent included, and those of its assumptions under views of
  major parents.  concept: D; views: the constants of V, the one applied first at the head.
  These are the rules that along_parent_edges walks*)
fun view_rules thy name =
  these (Option.map #components (stored_concept thy name)) |> map_filter (fn {kind, rule, ...} =>
    on_views kind |> Option.map (fn (D, views) =>
      {rule = Concept_Type.stored_in thy rule, concept = D, views = views}));

(*the facts concept (C.q ?S) of the views of a concept C with a qualifier q, each with its name
  q.concept under that of C*)
fun view_facts thy name =
  #views (Concept_Type.the_info thy name) |> map_filter (fn {qualifier, concept_eq, ...} =>
    qualifier |> Option.map (fn q =>
      (Binding.qualify_name true (Binding.name q) "concept",
        Drule.zero_var_indexes (concept_eq RS @{thm eqTrueE}))));

(*the parent edge that a component of this kind gives: none for the base, for a view with a
  qualifier, and for a plain assumption*)
fun edge_of_kind thy kind =
  (case kind of
    Major P => if P = Concept_Type.base_name thy then NONE else SOME (P, [])
  | View (v, P) => if is_some (Concept_Type.major_view thy v) then SOME (P, [v]) else NONE
  | Edge edge => SOME edge
  | Plain => NONE);

(*the parent edges of a concept, each as the concept at its other end with the constants of the
  views that it crosses, the one applied first at the head, none for an edge on the structure
  itself: its major parent, on the structure or under its view, and its assumptions on the
  structure or under views of major parents.  The base is no parent*)
fun parent_edges thy name =
  map_filter (edge_of_kind thy o #kind) (#components (the_stored_concept thy name));

(*the concepts that a concept reaches along parent edges, each before every concept that it
  reaches: by the longest way to each, among equals in the order of the headers.  Parent edges
  only go to concepts declared before, so the ways end*)
fun parent_chain thy name =
  let
    val parents = map #1 o parent_edges thy;
    (*the concepts at the ends of the ways of each length, the length 0 first*)
    fun ways [] = []
      | ways cs = cs @ ways (distinct (op =) (maps parents cs));
  in tl (rev (distinct (op =) (rev (ways [name])))) end;

(*The term bindings that the block of a concept sees, over its structure: its own, then those
  of its parents in the order of the header, the first binding of each name.  Parent edges are
  fixed at declaration.*)
structure Header_Abbrevs = Theory_Data
(
  type T = (indexname * term) list Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.merge (K true);
);

fun specialize_abbrevs _ _ _ [] = []
  | specialize_abbrevs thy C t bs =
      let
        val {owner, scheme, ...} = Concept_Type.the_info thy C;
        val K = the (Concept_Type.under_views_to thy owner t);
        val T = fastype_of K;
      in
        if K aconv Free ("\<S>", scheme) then bs
        else
          let
            val instT = TFrees.make (map (apfst dest_TFree) (Concept_Type.parameters_at thy C T));
            val inst = Frees.make1 (("\<S>", T), K);
          in map (apsnd (Term_Subst.instantiate_frees (instT, inst))) bs end
      end;

fun abbrevs_of thy name t =
  specialize_abbrevs thy name t (Symtab.lookup_list (Header_Abbrevs.get thy) name);

fun inherited_abbrevs thy name =
  if Symtab.is_empty (Header_Abbrevs.get thy) then []
  else
    (case Concept_Type.the_info thy name of
      {parent = SOME (_, P), scheme, ...} => abbrevs_of thy P (Free ("\<S>", scheme))
    | _ => []);

(*The major parent comes first: the block reads a name as the end of the header does.*)
fun store_abbrevs name S own thy =
  let
    fun inherit (P, _) seen =
      seen @ filter_out (AList.defined (op =) seen o fst) (abbrevs_of thy P S);
    val visible = fold inherit (parent_edges thy name) own;
  in if null visible then thy else Header_Abbrevs.map (Symtab.update_new (name, visible)) thy end;

(*whether the concept C reaches A along parent edges and registered entailments: these may form
  cycles, so each concept is visited once*)
fun reaches thy C A =
  let
    val {registered, ...} = Data.get thy;
    fun next X =
      map #1 (parent_edges thy X) @
        Termtab.fold (fn (_, {premise, conclusion, ...}) => premise = X ? cons conclusion)
          registered [];
    fun visit _ [] = false
      | visit seen (X :: Xs) =
          let val new = distinct (op =) (filter_out (Symset.member seen) (next X)) in
            member (op =) new A orelse visit (fold Symset.insert new seen) (Xs @ new)
          end;
  in visit (Symset.make [C]) [C] end;

(*a step along parent edges, (X, D, views): from a concept fact X w to D (V w), V the views,
  the one applied first at the head; without views to D w, D a concept that X gives on one
  structure*)
type step = string * string * string list;

(*The concept facts that the concept fact C t gives along parent edges, itself first, as its
  concept and its structure with the steps that lead to it: on one structure the concepts that C
  gives there, and from each of these what under_views concludes, and so on.  rows: the
  concepts that a concept gives on one structure, itself excluded; enters, follows: the
  concepts and the structures that the walk enters on another structure; it always enters the
  start.  A concept fact met again by no fewer steps is left out with all that it leads to, as
  Locale.roundup leaves out what it has marked: the walk has given that already, from the earlier
  meeting by no more steps, since a view makes the structure larger.  It is told of the terms,
  without a proof, and takes no theorem*)
fun walk rows enters follows thy start =
  let
    (*fewest: for each structure, the fewest steps by which each concept fact on it was met*)
    fun met fewest (A, t) n =
      (case Option.mapPartial (fn tab => Symtab.lookup tab A) (Termtab.lookup fewest t) of
        SOME m => m <= n
      | NONE => false);
    fun enter (A, t, rev_steps) (facts, fewest) =
      let val n = length rev_steps in
        if met fewest (A, t) n then (facts, fewest)
        else
          ((A, t, rev rev_steps) :: facts,
            Termtab.map_default (t, Symtab.empty) (Symtab.update (A, n)) fewest)
          |> fold (fn (D, views) =>
              if enters D then
                let val t' = Concept_Type.apply_views thy views t in
                  if follows t' then from ((A, D, views) :: rev_steps) (D, t') else I
                end
              else I) (under_views thy A)
      end
    and from rev_steps (C, t) =
      fold enter ((C, t, rev_steps) :: map (fn A => (A, t, (C, A, []) :: rev_steps)) (rows C));
  in rev (#1 (from [] start ([], Termtab.empty))) end;

(*each concept fact of a walk once, with the fewest steps that lead to it*)
fun fewest_steps facts =
  facts
  |> sort (int_ord o apply2 (length o #3))
  |> distinct (fn ((D, t, _), (D', t', _)) => D = D' andalso t aconv t');

(*the same by the entailments of the definitions, each concept fact once*)
fun along_parent_edges follows thy =
  fewest_steps o walk (ancestor_names thy) (K true) follows thy;

(*the theorem of a concept fact carried along the steps of along_parent_edges or of
  steps_in_search: a step on one structure by entailment_in_search, which has every entailment
  of the definitions and gives an entailment to every concept of rows_in_search, so it proves
  every step of either*)
fun by_steps thy (steps: step list) =
  fold (fn (X, D, views) => fn th =>
    th RS
      (case views of
        [] => Lazy.force (#entailment (the (entailment_in_search thy X D)))
      | _ =>
          #rule (the (find_first (fn {concept, views = views', ...} =>
            concept = D andalso views' = views) (view_rules thy X))))) steps;

(*the concepts that a fact of a concept gives along parent edges, as a set, by the table given: a
  concept that is not stored (the base) gives itself alone*)
fun given_set given name = the_default (Symset.make [name]) (Symtab.lookup given name);

(*the set of a concept just declared, read through the edges that walk reads with the
  entailments of the definitions: itself with the sets of the concepts at their ends, all
  declared before it.  It follows no registered entailment: the walks that prune by it
  (walk_to) read the definitions alone, and the search's walk (steps_in_search) prunes by
  nothing*)
fun record_given name thy =
  thy |> Data.map (fn {concepts, entailments, prefixes, given, registered, closure} =>
    {concepts = concepts, entailments = entailments, prefixes = prefixes,
     given =
       Symtab.update (name,
         Symset.merges (Symset.make [name] ::
           map (given_set given) (ancestor_names thy name @ map #1 (under_views thy name))))
         given,
     registered = registered, closure = closure});

(*the concepts of the concept facts that a fact of the concept gives along parent edges, on
  whatever structure, itself first: by the entailments of the definitions*)
fun concepts_given thy name =
  name :: remove (op =) name (Symset.dest (given_set (#given (Data.get thy)) name));

(*whether a fact of the concept C gives a concept fact of D along parent edges, by the table
  given*)
fun gives_concept thy C D = Symset.member (given_set (#given (Data.get thy)) C) D;

(*the concept facts of D of a walk from the concept fact C t by the entailments of the
  definitions.  With ancestor_names for rows it reads the edges that gives_concept reads, so it
  enters only concepts that give D*)
fun walk_to thy D follows (start as (C, _)) =
  if gives_concept thy C D then
    walk (ancestor_names thy) (fn E => gives_concept thy E D) follows thy start
    |> filter (fn (E, _, _) => E = D)
  else [];

(*the concept facts of D that the concept fact C t gives along parent edges, as
  along_parent_edges gives them*)
fun along_parent_edges_to thy D = fewest_steps o walk_to thy D (K true);

(*u and the terms below the views at its head, u first*)
fun below_views thy u =
  u :: (case Concept_Type.dest_view thy u of SOME w => below_views thy w | NONE => []);

(*the concepts that the concept fact C t gives of the term u along parent edges, u being t under
  views up to eta, each with the fewest steps that lead to it.  rows: as in walk*)
fun steps_along_parent_edges rows thy (C, t0) u0 =
  let
    val (t, u) = apply2 Envir.eta_contract (t0, u0);
    val on_the_way = member (op aconv) (below_views thy u);
  in
    if on_the_way t then
      fewest_steps (walk rows (K true) on_the_way thy (C, t))
      |> map_filter (fn (D, t', steps) => if t' aconv u then SOME (D, steps) else NONE)
    else []
  end;

(*the same without the steps*)
fun given_along_parent_edges rows thy fact u = map #1 (steps_along_parent_edges rows thy fact u);

(*whether the concept fact C t gives D u along parent edges, by the entailments of the
  definitions; t and u up to eta*)
fun gives_along_parent_edges thy (C, t0) (D, u0) =
  let
    val (t, u) = apply2 Envir.eta_contract (t0, u0);
    val on_the_way = member (op aconv) (below_views thy u);
  in
    on_the_way t andalso exists (fn (_, t', _) => t' aconv u) (walk_to thy D on_the_way (C, t))
  end;

(*the same as the search reads it, for the concept distance of a rule, for the distance kept at
  a premise (5.2 and 5.3 of the search plan) and for a premise that a fact in hand gives (5 of
  the item-rules plan): by rows_in_search, the entailments of the definitions and those that
  the user registers*)
fun steps_in_search thy = steps_along_parent_edges (rows_in_search thy) thy;
fun given_in_search thy fact u = map #1 (steps_in_search thy fact u);

(*the concept facts of along_parent_edges as the search reads them, by rows_in_search*)
fun along_parent_edges_in_search follows thy =
  fewest_steps o walk (rows_in_search thy) (K true) follows thy;

(*The term a premise of the predicate concept reads from the given structure.*)
fun base_premise_term thy s t =
  let
    val below = Concept_Type.below_major_views thy;
    val u = below t;
  in
    (case below s of
      Var (_, T) =>
        (case Concept_Type.owner_of_type thy T of
          SOME (owner, _) => Concept_Type.under_views_to thy owner u
        | NONE => SOME u)
    | _ => SOME u)
  end;

(*Filling a concept premise (2.6 of the declaration plan, 5.3 of the import plan).  rule: its
  premise number i is a concept fact P s; fact: C t, without premises.  The rule with that
  premise filled by what the fact gives on the major chain of t.  For the predicate of a
  concept A: A (V t) along parent edges as the search reads them (steps_in_search), V the views
  of major parents from the type of t to that of A.  For the predicate of all concepts: concept
  u, u the term below the views of major parents at the head of t; where s below such views is
  a variable of the type of a concept, u under the views to that type.  The premise is matched
  against it, so the fact is not instantiated.  by_steps renames the variables of the fact:
  every term read, and the rule's variables kept apart, are of the theorem that fills the
  premise.  None where the fact does not give the premise*)
fun fill_concept_premise ctxt i rule fact =
  let
    val thy = Proof_Context.theory_of ctxt;
    val base = Concept_Type.base_name thy;
    val below = Concept_Type.below_major_views thy;
    val dest = Option.map (fn (C, _, t) => (C, t)) o dest_fact thy;
    (*the rule so instantiated that select of its premise i is obj, its variables kept apart
      from those of obj*)
    fun matched select obj =
      Concept_Type.match_at thy (select o curry Logic.nth_prem i) obj rule
      |> Option.map (fn (env, rule') =>
          Thm.instantiate_beta (Concept_Type.certify ctxt (Concept_Type.instantiation env)) rule');
    (*given is not instantiated: the premise was matched against its proposition, up to eta,
      and given is stated as the premise*)
    fun filled given rule' =
      SOME (Thm.implies_elim (Thm.permute_prems 0 (i - 1) rule')
          (Concept_Type.stating (Thm.cprem_of rule' i) given)
        |> Thm.permute_prems 0 (~ (i - 1)))
      handle THM _ => NONE;
  in
    if Thm.nprems_of fact > 0 orelse Thm.nprems_of rule < i then NONE
    else
      (case (dest (Thm.prem_of rule i), dest (Thm.concl_of fact)) of
        (SOME (A, s), SOME (C, t)) =>
          if A = base then
            let
              val concept_t = if C = base then fact else by_steps thy [(C, base, [])] fact;
              val object = base_premise_term thy s (#2 (the (dest (Thm.concl_of concept_t))));
            in
              object |> Option.mapPartial (matched (below o #2 o the o dest))
              |> Option.mapPartial (fn rule' =>
                  (*the terms of the premise and of the fact agree up to eta*)
                  filled
                    (Concept_Type.concept_at ctxt
                      (Envir.eta_contract (#2 (the (dest (Thm.prem_of rule' i)))))
                      (Conv.fconv_rule Thm.eta_conversion concept_t))
                    rule')
            end
          else if C = base then NONE
          else
            (if A = C then SOME []
             else
              Concept_Type.under_views_to thy (#owner (Concept_Type.the_info thy A)) t
              |> Option.mapPartial (fn u => AList.lookup (op =) (steps_in_search thy (C, t) u) A))
            |> Option.mapPartial (fn steps =>
                let val given = by_steps thy steps fact in
                  (*as matched, on cterms; the transfer makes Thm.match match in the theory of
                    ctxt, as matched does*)
                  Concept_Type.match_at_cterm (fn ct => nth (Drule.strip_imp_prems ct) (i - 1))
                    (Thm.transfer_cterm' ctxt (Thm.cprop_of given)) rule
                  |> Option.mapPartial (filled given o uncurry Thm.instantiate_beta)
                end)
      | _ => NONE)
  end;

(*The approved text for a fact that no step fills premise i of a rule with (2.6 and 10.1 of the
  declaration plan): where both are concept facts, the fact without premises, and the concept of
  the fact is not that of the premise and does not reach it along parent edges and registered
  entailments.  Nothing else is reported here: it is left to OF.  first: as of_concept says it,
  which fills the first concept premise; pos: where the fact is written*)
fun refuse_fill ctxt {first} pos i rule fact =
  let
    val thy = Proof_Context.theory_of ctxt;
    val base = Concept_Type.base_name thy;
    val concept_of = Option.map #1 o dest_fact thy;
  in
    if Thm.nprems_of fact > 0 orelse Thm.nprems_of rule < i then ()
    else
      (case (concept_of (Thm.prem_of rule i), concept_of (Thm.concl_of fact)) of
        (SOME A, SOME C) =>
          if A = base orelse C = A orelse C <> base andalso reaches thy C A
          then ()
          else
            error (quote (Syntax.string_of_term ctxt (Thm.prop_of fact)) ^ Position.here pos ^
              " cannot fill " ^
              (if first then "the rule's first concept premise" else "the premise") ^
              ", which needs a fact of " ^ quote (Long_Name.base_name A) ^
              " or of a descendant of it")
      | _ => ())
  end;

(*the approved text of of_concept for a rule without a concept premise*)
fun no_concept_premise ctxt rule =
  error ("The rule " ^ quote (Syntax.string_of_term ctxt (Thm.prop_of rule)) ^
    " has no concept premise at all");


(* xOF *)

(*The number of premises of the rule that xOF reads the iff of an instance as, one for each
  premise of the instance, or the definition of a concept as, one for each premise of its
  construction rule: a premise that is a conjunction is not split.  None for any other
  theorem*)
fun iff_premise_count ctxt th =
  let
    val thy = Proof_Context.theory_of ctxt;
    val prop = Thm.prop_of th;
    fun definition c =
      Concept.concept_of_predicate thy c
      |> Option.mapPartial (get_concept thy)
      |> Option.mapPartial (fn {def, construction, ...} =>
          if Pattern.matches thy (Thm.prop_of def, prop)
          then SOME (Thm.nprems_of construction) else NONE);
    (*the whole iff of the instance x as concept_instance states it: D (x params) = constraint,
      D the concept of x*)
    fun instance_iff t =
      (case Term.head_of t of
        Const (x, _) =>
          Concept_Type.get_instance thy x
          |> Option.mapPartial (fn {const, concept = (_, D), params, premises, constraint, ...} =>
              let
                val lhs = Concept_Type.holds D (list_comb (const, params));
                val pattern =
                  Logic.varify_global (HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs, constraint)));
              in if Pattern.matches thy (pattern, prop) then SOME (length premises) else NONE end)
      | _ => NONE);
  in
    (case prop of
      Const (\<^const_name>\<open>Pure.eq\<close>, _) $ lhs $ _ =>
        (case Term.head_of lhs of Const (c, _) => definition c | _ => NONE)
    | \<^Const_>\<open>Trueprop for \<open>\<^Const_>\<open>HOL.eq _ for \<open>_ $ t\<close> _\<close>\<close>\<close> => instance_iff t
    | _ => NONE)
  end;

(*a concept premise filled along parent edges, the case tags kept; the approved text where the
  fact is of no descendant of the concept of the premise*)
val _ =
  Theory.setup
   (Context.theory_map
     (Concept.Fill_Premise.add 0 (fn {context, fact, i, pos, ...} => fn rule =>
        (case fill_concept_premise context i rule fact of
          SOME th =>
            raise Concept.Fill_Premise.Success
              (Rule_Attributes.keep_cases context rule
                [(i, Thm.nprems_of th - Thm.nprems_of rule)] th)
        | NONE => (refuse_fill context {first = false} pos i rule fact; rule))) #>
      Concept.Iff_Premise_Count.add 0 (fn (ctxt, th) => fn count =>
        if is_some count then count else iff_premise_count ctxt th)));

(*the approved texts of xOF (10.1): more facts than positions; a fact that does not fill its
  position, the premise as xOF reads the rule*)
fun xof_too_many ctxt {rule, premises, facts} =
  "xOF is given " ^ string_of_int facts ^ (if facts = 1 then " fact" else " facts") ^
  ", but the rule " ^ quote (Syntax.string_of_term ctxt (Thm.prop_of rule)) ^ " takes " ^
  (if premises = 0 then "none" else "at most " ^ string_of_int premises);

fun xof_unfilled ctxt ({read, i, fact, pos, ...}: Rule_Attributes.unfilled) =
  quote (Syntax.string_of_term ctxt (Thm.prop_of fact)) ^ Position.here pos ^
  " cannot fill premise " ^ string_of_int i ^ ", which is " ^
  quote (Syntax.string_of_term ctxt (Thm.prem_of read i));

val xof_params : Rule_Attributes.params =
  {prove_premise = fn _ => fn _ => fn _ => NONE,
   too_many = xof_too_many,
   unfilled = xof_unfilled};

val _ =
  Theory.setup
    (Attrib.setup \<^binding>\<open>xOF\<close>
      (Scan.repeat
        (Scan.lift (Args.$$$ "_") >> K NONE ||
          Scan.lift (Scan.ahead Parse.not_eof) -- Attrib.thm >>
            (fn (tok, th) => SOME (th, Token.pos_of tok))) >>
        (fn args =>
          Thm.rule_attribute (map_filter (Option.map #1) args) (fn context =>
            Rule_Attributes.xOF xof_params (Context.proof_of context) args)))
      "facts filling the premises of a rule by position, concept facts as concepts fill them");

(*a concept with a type of its own has the rule C.equality*)
fun owns_type thy name = #owner (Concept_Type.the_info thy name) = name;

(*a fact by the name that reads it back in the theory*)
fun extern_fact ctxt =
  Name_Space.extern ctxt (Global_Theory.fact_space (Proof_Context.theory_of ctxt));

(*the approved text for the name a, as it is written, of the fact th that the concept has by its
  declaration under the full name*)
fun already_bound ctxt a full_name th =
  error ("The name " ^ quote a ^ " is already bound to the fact " ^ extern_fact ctxt full_name ^
    ": " ^ Thm.string_of_thm ctxt th ^ "\nPlease use a different name");

(*the approved text for a name b, as it is written as the name of what, that is among the
  reserved names*)
fun check_reserved_name what names b =
  if member (op =) names (Binding.name_of b) then
    error ("The name " ^ quote (Binding.name_of b) ^
      " is reserved and cannot be used as the name of " ^ what)
  else ();

(*the name of a fact of every concept, whether bound or not (CONCEPT_ITEM_RULES_PLAN.md 3)*)
val item_rules = "item_rules";

(*the theorems as the fact C.b, bound as C.equality is: under the name of the concept C, at
  its position; kind "", no attributes.  In the theory that declares C*)
fun note_fact name b ths thy =
  let val pos = Name_Space.the_entry_pos (Sign.const_space thy) name in
    thy
    |> Global_Theory.note_thms ""
      ((Binding.qualify true (Long_Name.base_name name) (Binding.new_pos pos b), []), [(ths, [])])
    |> #2
  end;

(*run when a concept is declared, after its data are stored*)
structure Declared = Hooks(type arg = string type state = theory);


(** the facts that are stored **)

(*the entries that partial evaluation makes of each fact, in order: the declarations that it
  splits off, if any, then the entry with the binding of the fact*)
fun regroup facts evaluated =
  let
    fun close entry (pending, groups) =
      if Binding.is_empty (#1 (#1 entry)) then (entry :: pending, groups)
      else ([], rev (entry :: pending) :: groups);
    val ([], groups) = fold close evaluated ([], []);
    fun rebind ((b, _), _) group =
      let val (decls, (_, fact)) = split_last group in decls @ [((b, []), fact)] end;
  in map2 rebind facts (rev groups) end;

(*where the attributes of a result are evaluated before its export (evaluate): the assumptions, as
  stated, that the export puts in front of it, in order; its hyps do not say them yet
  (coming_premises, below)*)
structure Coming_Premises = Proof_Data(type T = cterm list lazy option; fun init _ = NONE);
val put_coming_premises = Coming_Premises.put o SOME o Lazy.value;

(*the attributes once: those that change a theorem act on it, the others stay, for the theorem
  that is stored; the entries of each fact (regroup)*)
fun evaluate ctxt facts =
  facts
  |> map (apfst (apfst (fn b => if Binding.is_empty b then unnamed else b)))
  |> Attrib.partial_evaluation ctxt
  |> regroup facts;

(*the theorems that global_notes gave for facts, each with the attributes that were left for
  it*)
fun as_stored (facts: Attrib.fact list) (stored: (string * thm list) list) : Attrib.fact list =
  map2 (fn (a, thms) => fn (_, ths) =>
      (a, map2 (fn (_, atts) => fn ths' => (ths', atts)) thms (unflat (map #1 thms) ths)))
    facts stored;

(*the name hint of th, where it has one, on a theorem that is made of th: the
  rules of the kernel keep no tags*)
fun save_hint th =
  Thm.has_name_hint th ? Thm.put_name_hint (Thm.get_name_hint th);

(*the variables of the values of attribute arguments from index 0, as those of a stored
  theorem are (Expression.prep_goal)*)
val zero =
  Morphism.morphism "Concept_Package.zero"
   {binding = [], typ = [K (Logic.type_map Term_Subst.zero_var_indexes)],
    term = [K Term_Subst.zero_var_indexes], fact = []};

(*the consumes of a rule counts premises from the front, the concept premises among them: with n
  premises put in front, a count that is there grows by n*)
fun shift_consumes n th =
  if AList.defined (op =) (Thm.get_tags th) "consumes"
  then Rule_Cases.add_consumes n th else th;

(*th' is made of th, as it leaves a context, with premises put in front: those of them that are
  no concept premises are marked for the attributes still to run, whose consumes counts the
  premises of th (Rule_Cases.context_prems)*)
fun mark_in_front ctxt th th' =
  let
    fun marked n =
      1 upto n |> subtract (op =) (Concept.concept_positions ctxt th') |> length;
    val n = Thm.nprems_of th' - Thm.nprems_of th;
  in
    Rule_Cases.put_context_prems (Rule_Cases.context_prems th + (if n = 0 then 0 else marked n)) th'
  end;

(*the same, with the case tags of th, its consumes counting the premises put in front; where th
  carries the tag of forward_format its concept premises go behind its major premises again, the
  tag kept*)
fun put_in_front ctxt th th' =
  th' |> Rule_Cases.save th |> shift_consumes (Thm.nprems_of th' - Thm.nprems_of th)
  |> mark_in_front ctxt th
  |> Rule_Cases.is_forward_format th ? Rule_Cases.in_forward_format ctxt;


(* facts in their global forms *)

structure Global_Facts :> CONCEPT_GLOBAL_FACTS =
struct

datatype T = Global of Attrib.fact list;

(*the attributes of a binding on each of its theorems, as partial evaluation leaves them: store
  and declare apply the same ones, store then concept_consumes*)
fun attributes_on_theorems (facts: Attrib.fact list) : Attrib.fact list =
  facts |> map (fn ((b, more_atts), thms) =>
    ((b, []), map (fn (ths, atts) => (ths, atts @ more_atts)) thms));

fun transform phi = Global o attributes_on_theorems o Attrib.transform_facts phi;

(*A fact that exists already, not a result just proved, as it leaves a context that assumes A:
  none in front where it has no hyps, its hyp where that is A; NONE for any other, which leaves
  as a result proved in that context does.  A fact that is an argument of an attribute is always
  one*)
fun existing_premises A th =
  (case (Thm.chyps_of th, A) of
    ([], _) => SOME []
  | (hyps as h :: _, SOME A') =>
      if forall (fn h' => Thm.term_of h' aconv A') hyps then SOME [h] else NONE
  | _ => NONE);

(*by which a fact and the arguments of its attributes leave the working context of a block that
  assumes A: a fact that existing_premises takes by as_it_is, its premise put in front by
  introduce; any other by export; either way with its case tags and its name.  Everything else
  leaves by standard, the standard morphism*)
fun leaving_by ctxt introduce A {standard, export, as_it_is} =
  Morphism.morphism "Concept_Package.Global_Facts.leaving"
   {binding = [K (Morphism.binding standard)],
    typ = [K (Morphism.typ standard)],
    term = [K (Morphism.term standard)],
    fact = [K (map (fn th =>
      (case existing_premises A th of
        SOME premises => as_it_is (introduce premises th)
      | NONE => export th)
      |> put_in_front ctxt th |> save_hint th))]};

val introduce = fold_rev Thm.implies_intr;

fun leaving ctxt A {export, as_it_is} =
  leaving_by ctxt introduce A
   {standard = export, export = Morphism.thm export, as_it_is = Morphism.thm as_it_is};

(*the same to a level that keeps local forms (notes): it assumes A as well, so a fact that
  existing_premises takes keeps its hyp; as_it_is is export with the assumptions put aside.
  Theorems go as by the standard morphism, which would make contexts for each of them*)
fun to_level A lthy ctxt =
  let
    fun export (inner, outer) =
      singleton (Proof_Context.export inner outer) #> Goal.norm_result outer;
  in
    leaving_by ctxt (K I) A
     {standard = Local_Theory.standard_morphism lthy ctxt,
      export = export (lthy, ctxt),
      as_it_is =
        #1 (Assumption.suspend_result Local_Defs.is_def_assms apply2 (`export) (lthy, ctxt))}
  end;

(*the standard morphism from the working context of a block to the theory, with as_it_is the
  same export with the assumptions put aside*)
fun morphism A lthy =
  leaving lthy A
   {export = Local_Theory.standard_morphism_theory lthy,
    as_it_is =
      #1 (Local_Theory.global_form_result (`Local_Theory.standard_morphism_theory) lthy)}
  |> Morphism.set_context' lthy;

(*the assumptions of lthy that the export of a result makes its premises
  (Generic_Target.thm_definition), in order*)
fun result_premises lthy =
  Local_Defs.export lthy (Proof_Context.init_global (Proof_Context.theory_of lthy))
    Drule.dummy_thm
  |> #1 |> #2 |> map Thm.cprop_of;

(*a theorem of a block to its local and its global form: the stock export makes each
  assumption of the context a premise.  Under the mark of declaring again, a theorem that
  existing_premises takes is stored with that premise, by the same export with the assumptions
  put aside, which only makes the fixed variables schematic; and every theorem keeps its case
  tags and its name, which a fact declared again without a name has no other (the command
  declare).  A result just proved has all the assumptions as hyps or only those it uses, as its
  proof was forked or not; one declared again, whose hyps are kept as they are, gets all of them:
  so on every level the hyps tell it from a theorem that existing_premises takes
  (coming_premises).  A theorem with the tag of forward_format leaves with its concept premises
  behind its major premises again, the assumptions put in front counted by its consumes.
  premises: what result_premises gives, lazy*)
fun export_thm A premises (name_pos, th) lthy =
  let
    fun export th0 = Generic_Target.thm_definition (name_pos, th0);
    fun finish front = apsnd (front lthy th);
  in
    if Local_Theory.redeclaring lthy then
      (case existing_premises A th of
        SOME premises =>
          Local_Theory.global_form_result (export (introduce premises th)) lthy |>> apfst (K th)
      | NONE => export th lthy |>> apfst (K (fold Thm.weaken (Lazy.force premises) th)))
      |>> finish put_in_front
      |>> (fn (local_th, global) =>
        (Global_Theory.name_thm Global_Theory.unofficial2 name_pos local_th, save_hint th global))
    else
      export th lthy
      |>> finish (if Rule_Cases.is_forward_format th then put_in_front else mark_in_front)
  end;

(*the theorems by export_thm, the arguments of the attributes by morphism, both of the same A
  and lthy; the values of the arguments from index 0, as the theorems are (zero)*)
fun export A facts lthy =
  let
    val psi = morphism A lthy;
    val premises = Lazy.lazy (fn () => result_premises lthy);
    val (exported, lthy') =
      (facts, lthy) |-> fold_map (fn (a, thms) => fn lthy1 =>
        let val thms' = Thm_Name.expr (Local_Theory.full_name_pos lthy1 (#1 a)) thms in
          lthy1
          |> fold_map (fn (args, atts) =>
            fold_map (export_thm A premises) args #>> rpair atts) thms'
          |>> pair a
        end);
    val global =
      Attrib.map_thms #2 exported
      |> Attrib.map_facts ((map o map) (Token.transform (psi $> zero)))
      |> attributes_on_theorems;
  in ((Attrib.map_thms #1 exported, Global global), lthy') end;

fun dest (Global facts) = facts;

(*After the attributes: a rule with case names and without consumes gets as its consumes the
  premises in front of its first own premise, or behind those of the unnamed contexts, as the
  methods read it (Rule_Cases.concept_get); Rule_Cases.get would take them for cases.  The mark
  of the unnamed contexts goes: a consumes written later on the fact counts the premises as they
  are.  A copy that an attribute took (named_theorems) keeps the mark*)
val concept_consumes =
  let
    val complete =
      Attrib.internal \<^here> (fn _ => Thm.rule_attribute [] (fn context => fn th =>
        (if AList.defined (op =) (Thm.get_tags th) "case_names" then
           let val k = #consumes (Rule_Cases.concept_get (Context.proof_of context) th)
           in if Rule_Cases.get_consumes th = k then th else Rule_Cases.put_consumes (SOME k) th end
         else th)
        |> Rule_Cases.put_context_prems 0));
  in map (apfst (apsnd (fn atts => atts @ [complete]))) end;

fun store kind (Global facts) = Attrib.global_notes kind (concept_consumes facts);

(*under no name: the name is bound in the theory alone*)
fun declare kind (Global facts) =
  #2 o Attrib.local_notes kind (map (apfst (K Binding.empty_atts)) facts);

end;


(** the facts of instances **)

(*What concept_instance proves of an instance constant c, declared of the concept D.
  destructions: concept (c ?xs) ==> ..., by the names of what they conclude: ambient first where
  there is one, then the conditions of the instance in the order of its declaration;
  of_concept: concept (c ?xs) ==> D (c ?xs)*)
type 'thm instance_facts_of = {destructions: (string * 'thm) list, of_concept: 'thm};
type instance_facts = thm instance_facts_of;

fun map_instance_facts f ({destructions, of_concept}: 'a instance_facts_of)
    : 'b instance_facts_of =
  {destructions = map (apsnd f) destructions, of_concept = f of_concept};

(*by the name of the instance constant*)
structure Instance_Facts = Theory_Data
(
  type T = Concept_Type.stored instance_facts_of Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.merge (K true);
);

(*once for an instance constant, when its proof is finished*)
fun add_instance_facts c facts =
  Instance_Facts.map (Symtab.update_new (c, map_instance_facts Concept_Type.store facts));

fun instance_facts thy c =
  Symtab.lookup (Instance_Facts.get thy) c
  |> Option.map (map_instance_facts (Concept_Type.stored_in thy));

(*the destruction lemma ambient of an instance in a concept, concept (c ?xs) ==> C ?S; none for
  a global instance*)
fun ambient_of thy c =
  (case instance_facts thy c of
    SOME {destructions = ("ambient", ambient) :: _, ...} => SOME ambient
  | _ => NONE);


(** the predicate **)

(*the predicate of a concept is the constant of the concept's name; the predicate concept is
  the operation of the class concept*)
val holds = Concept_Type.holds;

(*the n conjuncts of a right-nested conjunction*)
fun conjuncts 1 th = [th]
  | conjuncts n th =
      let val (th1, th2) = HOLogic.conj_elim th in th1 :: conjuncts (n - 1) th2 end;

(*the entailments of a new concept from the rules to its direct parents, in header order: the
  shorter way wins, among equals the earlier parent*)
fun entailments thy (steps: (string * thm) list) =
  let
    fun step (parent, rule) =
      (parent, {distance = 1, entailment = rule}) ::
      (ancestors thy parent |> map (fn (ancestor, {distance, entailment}) =>
        (ancestor, {distance = distance + 1, entailment = rule RS entailment})));
    fun shorter (e: entailment, e': entailment) = if #distance e' < #distance e then e' else e;
  in
    fold (fn (ancestor, e) => Symtab.map_default (ancestor, e) (fn e' => shorter (e', e)))
      (maps step steps) Symtab.empty
  end;

(*the proposition of the assumption a as a formula of HOL, with the equation between the two*)
fun atomize ctxt a prop =
  let val eq = Object_Logic.atomize ctxt (Thm.cterm_of ctxt prop) in
    (case Thm.term_of (Thm.rhs_of eq) of
      \<^Const_>\<open>Trueprop for t\<close> => (t, eq)
    | _ =>
        error ("The assumption " ^ quoted_name a ^ " is not a formula of HOL: " ^
          quote (Syntax.string_of_term ctxt prop)))
  end;

(*a rule of an assumption, C ?S ==> ..., that has no other premise and the structure in its
  conclusion*)
fun about_structure rule =
  (case Thm.prems_of rule of
    [holds] =>
      let val S' = #2 (dest_comb (HOLogic.dest_Trueprop holds))
      in Term.exists_subterm (fn t => t aconv S') (Thm.concl_of rule) end
  | _ => false);

(*The bindings seen at each assumption: the new ones since the preceding assumption, and the
  last binding of each name for the block*)
fun scope_abbrevs elems groups =
  let
    fun step (Abbrevs _) (rest, pending) = ([], (tl rest, hd rest :: pending))
      | step (Assumes ([], _, _)) st = ([], st)
      | step (Assumes (_ :: asms, _, _)) (rest, pending) =
          (flat (rev pending) :: replicate (length asms) [], (rest, []));
    val (scopes, _) = fold_maps step elems (groups, []);
  in (scopes, fold (AList.update (op =)) (flat groups) []) end;

(*The attributes are evaluated in one context, in header order.  Before a fact with term
  bindings new there (scope_abbrevs), an internal declaration binds them; the entries of these
  declarations are dropped from the result*)
fun evaluate_header ctxt scopes facts =
  let
    fun add ([], fact) = [(true, fact)]
      | add (bs, fact) =
          let
            val bind = Morphism.entity (K (Context.mapping I (fold Variable.bind_abbrev bs)));
            val decl = Attrib.internal_declaration \<^here> bind;
          in [(false, (Binding.empty_atts, decl)), (true, fact)] end;
    val (keep, inputs) = split_list (maps add (scopes ~~ facts));
  in map #2 (filter #1 (keep ~~ evaluate ctxt inputs)) end;

(*the predicate of the declared concept b over the structure S, with its
  definition, its rules and its construction rule.  The context in which the
  header is checked comes with S and with what its variables stand for
  (read_assumptions).  parents: the conjuncts of the parents, the major one
  first, or the predicate concept for a concept without one: the name of the
  fact, none for the rule to the predicate concept; what the conjunct says; the
  conjunct.  assumptions: closed propositions over S.  scopes, bindings: the term
  bindings new at each assumption, and those to store (scope_abbrevs)*)
fun define b {context = header_ctxt, S, substitution} (scopes, bindings)
    (parents: (string option * kind * term) list)
    (assumptions: (Attrib.binding * term list) list) thy =
  let
    val name = Sign.full_name thy b;
    val cname = Binding.name_of b;
    val base = Concept_Type.base_name thy;
    val ctxt = Proof_Context.init_global thy |> Variable.declare_term S;
    val head = holds name S;
    fun full a = Long_Name.append name a;

    (* definition *)

    (*the propositions, each with the theorem of the fact of its assumption that it becomes*)
    val props =
      assumptions |> maps (fn ((a, _), ps) =>
        Thm_Name.make_list (full (Binding.name_of a), ps)
        |> map (fn (thm_name, prop) => (a, thm_name, prop)));
    val atoms = map (fn (a, _, prop) => atomize header_ctxt a prop) props;
    val body = foldr1 HOLogic.mk_conj (map #3 parents @ map #1 atoms);
    val (def, thy1) = thy
      |> Sign.declare_const_global ((b, fastype_of S --> \<^Type>\<open>bool\<close>), NoSyn) |> #2
      |> Global_Theory.add_def (Thm.def_binding b, Logic.mk_equals (head, body))
      (*before any attribute of the header runs: C ?S is a concept premise in every rule stored
        from the header (CONCEPT_DESIGN_A_DECLARATION.md 4.1)*)
      ||> Concept.add_predicate name name;
    val ctxt1 = Proof_Context.init_global thy1 |> Variable.declare_term S;

    (* the context of the header, with the concept assumed of S *)

    val assumption = Thm.cterm_of ctxt1 (HOLogic.mk_Trueprop head);
    (*A term that is read there leaves it at once, as the propositions of the
      header have left it (read_assumptions): in an argument of an attribute
      too, the short name of a field is the field.  Proof_Context.transfer lets
      the context read the predicate, which is declared since.  The check comes
      after the standard ones*)
    val ([holds_S], ctxt2) =
      Proof_Context.transfer thy1 header_ctxt
      |> Context.proof_map
          (Syntax_Phases.term_check 101 "concept_header"
            (K (map (Concept_Type.substitute substitution))))
      |> Assumption.add_assumes [assumption];
    (*What leaves that context for the theory leaves by this one morphism: the
      rules of the components, the facts of the assumptions, the arguments of
      their attributes, each fact as a fact that exists already
      (Global_Facts.leaving).  So a fact that no attribute changes is the rule
      of its component.  A theorem has its variables from index 0, as global
      facts have, and keeps its name hint; the values of the arguments have
      their variables from index 0 too (zero)*)
    val to_theory =
      let
        val thy_ctxt = Proof_Context.init_global thy1;
        val leave =
          Global_Facts.leaving thy_ctxt (SOME (Thm.term_of assumption))
           {export = Proof_Context.export_morphism ctxt2 thy_ctxt,
            as_it_is = Variable.export_morphism ctxt2 thy_ctxt}
          |> Morphism.set_context thy1;
      in
        Morphism.morphism "Concept_Package.define"
         {binding = [K (Morphism.binding leave)],
          typ = [K (Morphism.typ (leave $> zero))],
          term = [K (Morphism.term (leave $> zero))],
          fact = [K (map (fn th =>
            Morphism.thm leave th |> Drule.zero_var_indexes |> save_hint th))]}
        |> Morphism.set_context thy1
      end;

    (* the conjuncts: their local forms, and their rules C ?S ==> ... *)

    val facts = conjuncts (length parents + length atoms) (rewrite_rule ctxt1 [def] holds_S);
    val (parent_facts, atom_facts) = chop (length parents) facts;
    (*the local form of a conjunct, from its statement of the meta level: S
      fixed, C S a hypothesis, the outer quantifiers opened as the notes of a
      block open them*)
    val local_form = Goal.norm_result ctxt2;
    val parent_locals = map local_form parent_facts;
    val assumption_locals =
      map2 (fn (_, eq) => local_form o Thm.equal_elim (Thm.symmetric eq))
        atoms atom_facts;
    val parent_components : component list =
      map2 (fn (a, kind, _) => fn th =>
        {kind = kind, name = Option.map (rpair 0 o full) a,
         rule = Morphism.thm to_theory th})
        parents parent_locals;
    val assumption_components : component list =
      map2 (fn (_, thm_name, prop) => fn th =>
        {kind = (case dest_edge thy1 S prop of SOME e => Edge e | NONE => Plain),
         name = SOME thm_name, rule = Morphism.thm to_theory th})
        props assumption_locals;

    (* construction rule *)

    (*the premises are the conjuncts: each premise, and the conjunct from the premise*)
    val premises =
      map (fn (_, _, conjunct) => (HOLogic.mk_Trueprop conjunct, I)) parents @
      map2 (fn (_, _, prop) => fn (_, eq) => (prop, Thm.equal_elim eq)) props atoms;
    val construction =
      Goal.prove_global thy1 [#1 (dest_Free S)] (map #1 premises) (HOLogic.mk_Trueprop head)
        (*the premises as they are stated: the proof gets them with their outer quantifiers
          opened*)
        (fn {context = ctxt', ...} =>
          rewrite_goals_tac ctxt' [def] THEN
          resolve_tac ctxt'
            [foldr1 (uncurry HOLogic.conj_intr)
              (map (fn (prem, f) => f (Thm.assume (Thm.cterm_of ctxt' prem))) premises)] 1);

    (* facts *)

    (*a theorem under the name of the assumption that it is made of*)
    fun hinted name = fold Thm.put_name_hint (the_list name);
    (*The assumptions first, as their attributes leave them: evaluated as the
      notes of a block are, on the local forms, so that an attribute that
      changes a theorem acts on the assumption as it is written, and the theory
      stores each theorem with the attributes that only declare.  A theorem and
      the arguments of these attributes then leave together: S becomes ?S in
      both*)
    val assumption_facts =
      evaluate_header (put_coming_premises [assumption] ctxt2) scopes
        (map2 (fn ((a, atts), _) => fn ths =>
            ((Binding.qualify true cname a, atts), [(ths, [])]))
          assumptions
          (unflat (map #2 assumptions)
            (map2 (fn {name, ...}: component => hinted name)
              assumption_components assumption_locals)))
      |> flat |> Global_Facts.transform to_theory;
    (*The attributes that are left, once in a context of the theory that is
      dropped: one that refuses the stored theorem only where a user writes it,
      as cong does, says so there; in the theory it would pass without a word*)
    val _ =
      Global_Facts.declare "" assumption_facts
        (Context_Position.not_really (Proof_Context.init_global thy1));
    val (stored, thy3) = thy1 |> Global_Facts.store "" assumption_facts;
    (*An assumption that is no concept fact, has the structure in it and, in its global form,
      has no premise but C ?S: the simplifier proves it wherever it proves C ?S, by
      C ?S ==> assumption == True.  An equation is only proved so: nothing is rewritten by it.
      An assumption of the meta level (==, &&&) is taken as the formula of HOL that the
      definition of the predicate has for it.  Without the structure in it, the rule would be
      tried on every goal of its shape, of any concept or of none.  Where the author has put
      [simp] on a relation, that has made the same rule, its variables as RS leaves them, so
      that the simplifier knows the two as one and simp del of the assumption removes it;
      adding to the simpset of a theory prints nothing about it*)
    val proved_by_simp =
      assumption_components |> map_filter (fn {rule, name, ...}: component =>
        if about_structure rule andalso not (Concept.is_concept_prop ctxt1 (Thm.concl_of rule))
        then
          SOME
            (hinted name
              (Conv.fconv_rule (Conv.concl_conv 1 (Object_Logic.atomize ctxt1)) rule
                RS @{thm Eq_TrueI}))
        else NONE);
    (*the steps on the structure itself: the first, then the edges on it, each by its rule as
      the definition gives it, whatever the attributes of its assumption make of its fact*)
    val edges =
      assumption_components |> map_filter
        (fn {kind = Edge (D, []), rule, ...} => SOME (D, rule) | _ => NONE);
    (*the first step: to the major parent of a concept without a type of its own, which has the
      way on to the predicate concept; else to the predicate concept, one step for a concept
      with a type of its own: through the view of its major parent, which keeps the hidden
      field, where it has one*)
    val first =
      (case hd parent_components of
        {kind = Major P, rule, ...} => (P, rule)
      | {kind = View (_, P), ...} =>
          let
            val to_concept = #entailment (the (entailment thy3 P base));
            val at_S =
              Concept_Type.concept_at ctxt1 S (hd parent_facts RS to_concept);
          in (base, Morphism.thm to_theory (local_form at_S)) end
      | _ => raise Fail "define: the first conjunct is that of no parent");
    val table = entailments thy3 (first :: edges);
    val to_base = #entailment (the (Symtab.lookup table base));
    val equality =
      if owns_type thy3 name then
        Concept_Type.equality thy3 name |> Option.map (fn th =>
          ((Binding.qualify_name true b "equality",
              [Attrib.internal \<^here> (K (Context_Rules.intro_query NONE))]),
            [([th OF [to_base, to_base]], [])]))
      else NONE;
    val parent_notes =
      map2 (fn (a, _, _) => fn {rule, ...}: component =>
        a |> Option.map (fn a' => ((Binding.qualify_name true b a', []), [([rule], [])])))
        parents parent_components;
    (*an assumption with the name of a fact that the concept has anyway*)
    val _ = assumptions |> List.app (fn ((a, _), _) =>
      let val x = Binding.name_of a in
        (case find_first (fn ((a', _), _) => Binding.name_of a' = x)
            (map_filter I parent_notes @ the_list equality) of
          SOME (_, (th :: _, _) :: _) =>
            already_bound (Proof_Context.init_global thy3) x (full x) th
        | _ => ())
      end);
    val concept : concept =
      {name = name, def = def, components = parent_components @ assumption_components,
       construction = construction,
       header_assumes =
         as_stored (Global_Facts.dest assumption_facts) stored
         |> filter (exists (not o null o #2) o #2)
         |> Attrib.map_facts ((map o map) Token.trim_context),
       header_rules = proved_by_simp};
    (*the rules of the parents and equality: theorems of the theory already*)
    val parent_and_equality =
      Global_Facts.transform Morphism.identity (map_filter I parent_notes @ the_list equality);
    val thy4 = thy3
      |> Global_Facts.store "" parent_and_equality |> #2
      |> fold (fn (b', th) => note_fact name b' [th]) (view_facts thy3 name)
      |> Context.theory_map (Simplifier.map_simpset (Simplifier.add_simps proved_by_simp))
      |> (fn thy' => thy' |> Data.map (fn {concepts, entailments, prefixes, given, registered,
            closure} =>
          {concepts =
             #2 (Name_Space.define (Context.Theory thy') true
               (b, map_concept Concept_Type.store concept) concepts),
           entailments =
             Symtab.update (name, Symtab.map (K (map_entailment Concept_Type.store)) table)
               entailments,
           prefixes = prefixes, given = given, registered = registered, closure = closure})
          |> store_abbrevs name S bindings
          |> record_given name
          |> record_prefix name (concept_path name));
  in (concept, Declared.invoke (Context.Theory thy4) name thy4) end;

(*an assumption of a header as declare' read it.  name: its name; undeclared: per proposition,
  the variables that the command closed by itself, the dummies and those of the for apart, in
  the order of their binders, as the checked proposition has them; unused_for: per proposition,
  the variables of the for that do not occur in it; added: the attributes that the caller added*)
type read_assumption =
 {name: binding, undeclared: string list list, unused_for: string list list,
  added: Token.src list};

(*the concept of a header: its type, then its predicate.  ask, after the assumptions are read and
  before their attributes are evaluated: the attributes to add to an assumption, after those
  written, given the context in which the assumptions are checked, the assumption's name and
  its propositions, closed and over S*)
fun declare' ask (header as {name = b, elements, ...}: header) thy =
  let
    (*for the where clauses of the fields, on the theory before the views: a proposition that
      names one of them does not parse there, is skipped (parse_abbrevs), and is none that such
      a where uses; read_assumptions parses it again, where an error is reported.  A trial
      reading, not visible*)
    fun parse ctxt =
      let
        val ctxt' = Context_Position.set_visible false ctxt;
        val inherited = inherited_abbrevs (Proof_Context.theory_of ctxt) (Sign.full_name thy b);
        val (uses, _) = parse_abbrevs true ctxt' inherited elements;
      in map (flat o #closed o uncurry (parse_clause ctxt')) uses end;
    val ({name, parent, views, ...}, thy1) = declare_type parse header thy;
    val check_src = Attrib.check_src (Proof_Context.init_global thy1);
    val elements' = elements |> map
      (fn Assumes (asms, vars, bs) =>
          Assumes ((map o apfst o apsnd o map) check_src asms, vars, bs)
        | elem => elem);
    val (reading as {context = header_ctxt, S, ...}, groups, read) =
      read_assumptions thy1 name (inherited_abbrevs thy1 name) elements';
    val (scopes, bindings) = scope_abbrevs elements groups;
    (*a parent with a qualifier that is the name of a fact of the concept: equality, where the
      concept has a type of its own, and item_rules.  The name of the major parent is refused by
      the type layer*)
    val _ =
      #items header |> List.app (fn {name = x, ...}: item =>
        let val q = Binding.name_of x in
          if (q = "equality" andalso owns_type thy1 name orelse q = item_rules) andalso
            exists (fn {qualifier, ...} => qualifier = SOME q) views
          then
            error ("You cannot name a component as " ^ quote q ^
              Position.here (Binding.pos_of x) ^ " as it is reserved for a fact of the concept " ^
              quote (Binding.name_of b))
          else ()
        end);
    val _ = assumptions_of elements |> List.app (fn ((a, _), _) =>
      check_reserved_name "an assumption" [item_rules] a);
    fun part c = Concept_Type.apply_views thy1 [c] S;
    val major =
      (case major_kind thy1 name of
        kind as View (c, P) => (SOME (Long_Name.base_name P), kind, holds P (part c))
      | kind as Major P => (Option.map (Long_Name.base_name o #2) parent, kind, holds P S)
      | _ => raise Match);
    val qualified =
      views |> map_filter (fn {name = c, qualifier = SOME q, parent = (_, P), ...} =>
          SOME (SOME q, View (c, P), holds P (part c))
        | _ => NONE);
    fun attributes (bs, (((a, srcs), props), {undeclared, unused_for})) ctxt =
      let
        val ctxt' = fold Variable.bind_abbrev bs ctxt;
        val added = ask ctxt' a props;
        val told = {name = a, undeclared = undeclared, unused_for = unused_for, added = added};
      in ((((a, srcs @ map check_src added), props), told), ctxt') end;
    val (assumptions, told) = fold_map attributes (scopes ~~ read) header_ctxt |> fst |> split_list;
  in define b reading (scopes, bindings) (major :: qualified) assumptions thy1 |>> rpair told end;

fun declare header = apfst #1 o declare' (K (K (K []))) header;


(** the block **)

(* the lookup chain *)

(*the prefixes under which the declaration and the blocks of a concept or an instance store, and
  the import its named copies: that of a theory with more ancestors first, so a theory before
  those it imports; then the longer one, so in a theory with its own path what a block stores
  before the copies, which are bound without that path; then by name*)
fun recorded_prefixes thy name =
  Symtab.lookup_list (#prefixes (Data.get thy)) name
  |> sort (prod_ord (rev_order o int_ord)
      (rev_order o int_ord o apply2 Long_Name.count ||| string_ord))
  |> map #2;

(*the prefixes that resolve a short name in a block first: that of the block in this theory,
  then those recorded under its name*)
fun own_prefixes thy path name =
  let val (_, own) = block_prefix thy path
  in own :: remove (op =) own (recorded_prefixes thy name) end;


(* what a block fixes and assumes *)

(*the structure, and that the concept holds of it, with the name of this fact*)
fun elements thy name =
  let val S = Free ("\<S>", #scheme (Concept_Type.the_info thy name)) in
    {S = S, axiom = Binding.name (Long_Name.base_name name ^ "_axiom"),
     assumption = HOLogic.mk_Trueprop (holds name S)}
  end;

(*What is at the bottom of a context: the block of a concept, by the name of the concept; the
  context of an instance, by the name of the instance; neither.  One slot: a context is in one
  of the three.  The target puts the first two (target, below)*)
datatype place = In_Concept of string | In_Instance of string | Outside;

(*Whose block a named target of this package is, by the name of the concept or the instance,
  with the fact of the block, which is taken apart as it comes in, and the assumption on which
  its facts may depend.  Concept_Block: the assumption is the fact prop.  Instance_Context: rule
  is the fact with the assumption as its premise, where there is one; the assumption is not
  taken apart.  axiom: the name of the fact.  What is shown: the assumption, under that name
  only where it is the fact*)
datatype whose =
    Concept_Block of {concept: string, axiom: binding, prop: term}
  | Instance_Context of {instance: string, axiom: binding, rule: thm};

fun whose_name (Concept_Block {concept, ...}) = concept
  | whose_name (Instance_Context {instance, ...}) = instance;

fun assumption_prop (Concept_Block {prop, ...}) = SOME prop
  | assumption_prop (Instance_Context {rule, ...}) =
      (case Thm.prems_of rule of [A] => SOME A | _ => NONE);

(*A named target of this package.  path: under which it names what it stores; name: as it is
  shown; fixes: the variables at the bottom of its context, in order; chain: the prefixes that
  resolve a short name after those of the block itself, in a theory; errors: of
  global_interpretation and sublocale in it.  The block of a concept checks the names of its
  facts and constants against those of the concept, the context of an instance does not; both
  tell of their constants (Defined)*)
type block =
 {whose: whose, path: string list, name: string, fixes: (string * typ) list,
  chain: theory -> string list, errors: {global_interpretation: string, sublocale: string}};

(*the prefixes that resolve a short name in a block, in a theory: its own, then its chain*)
fun lookup_chain thy ({whose, path, chain, ...}: block) =
  own_prefixes thy path (whose_name whose) @ chain thy;

(*the block of a concept*)
fun concept_block thy name : block =
  let
    val {S, axiom, assumption} = elements thy name;
    val cname = Long_Name.base_name name;
  in
    {whose = Concept_Block {concept = name, axiom = axiom, prop = assumption},
     path = concept_path name, name = cname, fixes = [dest_Free S],
     chain = fn thy' => maps (recorded_prefixes thy') (parent_chain thy' name),
     errors =
      {global_interpretation =
        "global_interpretation cannot be used in concept " ^ quote cname ^
        "\nPlease use interpretation instead, whose facts last until the end of this context, " ^
        "or write global_interpretation outside the concept",
       sublocale =
        "sublocale cannot be used in concept " ^ quote cname ^
        ": a concept is not a locale\n" ^
        "Please use interpretation instead, whose facts last until the end of this context"}}
  end;

(*the prefixes that resolve a short name in the block of a concept*)
fun qualifiers thy name = lookup_chain thy (concept_block thy name);

(*f with the concept, for the block of a concept*)
fun registered whose f =
  (case whose of Concept_Block {concept, ...} => f concept | Instance_Context _ => I);


(* notes *)

type noted = {concept: string, kind: string, facts: Attrib.fact list};

(*run when the target of a concept has stored facts: the concept, the kind, and the facts as the
  theory has them, each theorem with the attributes that were left for it.  Not for the context
  of an instance*)
structure Noted = Hooks(type arg = noted type state = local_theory);

(*the facts that the declaration of a concept made, each with whether the system chose its
  name: equality and the rules of the parents; the user wrote the names of the assumptions.
  Not C.q.concept, whose name no theorem of a user can have, nor item_rules, which is
  reserved*)
fun declared_facts thy name =
  (if owns_type thy name then [(Long_Name.append name "equality", true)] else []) @
  (#components (the_stored_concept thy name) |> map_filter (fn {kind, name = thm_name, ...} =>
    thm_name |> Option.map (fn (a, _) =>
      (a, (case kind of Major _ => true | View _ => true | _ => false)))));

(*a fact under the concept name, of a block or of an instance in the concept, with the name of
  one that the declaration of the concept made.  With its very name: the approved error where
  the system chose the name; where the user wrote it, storing the fact reports the duplicate.
  Under another prefix the new fact hides that of the declaration: a warning, an error in
  strict mode.  The name item_rules is refused.  b: the name as it is written; lthy: the block of
  the concept, whose naming adds the concept's path*)
fun check_fact_name name b lthy =
  let
    val thy = Proof_Context.theory_of lthy;
    val a = Local_Theory.full_name lthy b;
    val a' = Long_Name.append name (Binding.long_name_of b);
  in
    check_reserved_name "a theorem" [item_rules] b;
    (case AList.lookup (op =) (declared_facts thy name) a' of
      NONE => ()
    | SOME by_system =>
        if a = a' then
          if by_system then already_bound lthy (Binding.name_of b) a (Global_Theory.get_thm thy a)
          else ()
        else
          let
            val text =
              "The theorem name " ^ quote (Binding.name_of b) ^ Position.here (Binding.pos_of b) ^
              " hides the existing fact " ^ extern_fact lthy a' ^
              Position.here (Name_Space.the_entry_pos (Global_Theory.fact_space thy) a');
          in
            if Config.get lthy strict_mode then error (text ^ "\nPlease use a different name")
            else if Context_Position.is_visible lthy then warning text
            else ()
          end)
  end;

fun check_fact_names name facts lthy =
  List.app (fn ((b, _), _) => check_fact_name name b lthy) facts;

(*whether a name as a user writes it names a concept: what context opens as a concept*)
fun names_concept thy xname =
  Name_Space.defined (#concepts (Data.get thy)) (Name_Space.intern (concept_space thy) xname);

(*the name of an instance that is no member of a family, or of a family: never that of a
  concept*)
fun check_not_concept what b ctxt =
  let val x = Binding.name_of b in
    if names_concept (Proof_Context.theory_of ctxt) x then
      error ("You cannot name " ^ what ^ " as " ^ quote x ^ Position.here (Binding.pos_of b) ^
        " as it is the name of a concept")
    else ()
  end;

val check_instance_name = check_not_concept "an instance";
val check_family_name = check_not_concept "a family";

(*the working context as its innermost level has it: without what the command at hand has added,
  as the local definition of Generic_Target.define*)
val innermost = Local_Theory.begin_nested #> #2 #> Local_Theory.end_nested;

(*the levels of lthy, by their number in map_contexts and their context, that keep local forms:
  those that assume or define more than the bottom of the block, also where global_form has put
  that aside for the command at hand; the working context as the innermost level.  Not for the
  theory, whose context lacks what the bottom assumes*)
fun keeps_local_forms lthy =
  let
    val assms_of = Assumption.local_assms_of o Assumption.resume_all;
    val bottom = Assumption.resume_all (Local_Theory.target_of lthy);
    fun assumes_more ctxt = not (null (assms_of ctxt bottom));
    val working = assumes_more (innermost lthy);
  in fn level => if level = Local_Theory.level lthy then K working else assumes_more end;

(*the facts of a block are stored in the theory in their global forms.  A level that keeps local
  forms gets them as Isabelle exports them to it, under their names, what the attributes declare
  with them; the other levels what the attributes declare with the global forms, and no name but
  a private one.  The caller gets the local forms, as from the stock notes*)
fun notes ({whose, ...}: block) kind facts lthy =
  let
    val _ =
      (case whose of
        Concept_Block {concept, ...} => check_fact_names concept facts lthy
      | Instance_Context _ => ());
    (*a result just proved; every other theorem answers itself (coming_premises)*)
    val coming =
      if Local_Theory.redeclaring lthy then I
      else Coming_Premises.put (SOME (Lazy.lazy (fn () => Global_Facts.result_premises lthy)));
    (*the attributes once, in the block: those that change a theorem act on the statement as it
      is handed in*)
    val groups = facts |> Attrib.map_thms (Goal.norm_result lthy) |> evaluate (coming lthy);
    val ((local_facts, global_facts), lthy1) =
      Global_Facts.export (assumption_prop whose) (flat groups) lthy;
    val (stored, lthy2) =
      lthy1 |> Local_Theory.background_theory_result (Global_Facts.store kind global_facts);

    val keeps_local = keeps_local_forms lthy2;
    val working = Local_Theory.level lthy2;
    val is_local = keeps_local working lthy2;
    fun note_local ctxt =
      Attrib.local_notes kind
        (Attrib.transform_facts (Global_Facts.to_level (assumption_prop whose) lthy2 ctxt)
           local_facts
         |> Global_Facts.concept_consumes) ctxt
      |> #2;
    (*a private name cannot be read from the theory: the nested levels bind it, in its scope*)
    fun private_name b =
      let val b' = Name_Space.transform_binding (Proof_Context.naming_of lthy2) b in
        if #restriction (Binding.name_spec [] [] b') = SOME true then b' else Binding.empty
      end;
    fun declare_global level =
      if level = 0 then Global_Facts.declare kind global_facts
      else
        #2 o Attrib.local_notes kind
          (Global_Facts.dest global_facts |> (map o apfst o apfst) private_name
            |> Global_Facts.concept_consumes);
    val lthy3 =
      lthy2 |> Local_Theory.map_contexts (fn level => fn ctxt =>
        if level = working andalso is_local then ctxt
        else if keeps_local level ctxt then note_local ctxt else declare_global level ctxt);
    (*the working context, where it keeps local forms, gets them as they are; else the caller gets
      them with the remaining attributes applied, in a copy of the context that is dropped; each
      under the name that reads it back in the working context*)
    val (results0, lthy4) =
      if is_local then Attrib.local_notes kind local_facts lthy3
      else
        (map2 (fn (((b, _), _), (global_name, _)) => fn (name, ths) =>
            (if Binding.is_empty (private_name b) then global_name else name, ths))
          (local_facts ~~ stored)
          (#1 (Attrib.local_notes kind local_facts (Context_Position.not_really lthy1))), lthy3);
    val results = map List.last (unflat groups results0);
  in
    (results,
      lthy4 |> registered whose (fn concept => fn lthy' =>
        Noted.invoke (Context.Proof lthy')
          {concept = concept, kind = kind,
           facts = as_stored (Global_Facts.dest global_facts) stored} lthy'))
  end;


(* declaration *)

(*the data of a package go to the theory and to every level of the block, as in the stock theory
  target, each by the morphism to it; they are not replayed when the block is opened again.  A
  declaration under the mark of declaring again, a bundle that is defined, goes to each as the
  facts of notes do*)
fun declaration ({whose, ...}: block) (_: {syntax: bool, pervasive: bool, pos: Position.T}) decl
    lthy =
  let
    fun form phi = Morphism.form (Morphism.transform phi decl);
    val (to_theory, to_level) =
      if Local_Theory.redeclaring lthy then
        let
          val A = assumption_prop whose;
          val stored = Global_Facts.morphism A lthy;
          val keeps_local = keeps_local_forms lthy;
        in
          (K stored, fn level => fn ctxt =>
            if keeps_local level ctxt then Global_Facts.to_level A lthy ctxt else stored)
        end
      else let val phi = Local_Theory.standard_morphism lthy in (phi, K phi) end;
  in
    lthy
    |> Local_Theory.background_theory (Context.theory_map (fn context =>
        form (to_theory (Proof_Context.init_global (Context.theory_of context))) context))
    |> Local_Theory.map_contexts (fn level => fn ctxt =>
        Context.proof_map (form (to_level level ctxt)) ctxt)
  end;


(* define and abbrev *)

type defined = {whose: whose, binding: binding, mixfix: mixfix, lhs: term};

(*a constant that a block has defined or abbreviated, or that another package has declared in
  the background theory of a block (declared_elsewhere): whose block it is, the binding and the
  mixfix as written, the constant applied to the parameters that the bottom of the block fixes;
  NoSyn where it awaits more (declare_const).  For those that give it a short name in the block
  and a dot access; without them the constant has its long name only*)
structure Defined = Hooks(type arg = defined type state = local_theory);

(*a concealed constant is internal to the package that defined it*)
fun defined whose (b, mx) lhs lthy =
  if Name_Space.is_concealed (Proof_Context.const_space lthy) (#1 (dest_Const (head_of lhs)))
  then lthy
  else
    Defined.invoke (Context.Proof lthy) {whose = whose, binding = b, mixfix = mx, lhs = lhs} lthy;

(*a constant as extern_const prints it, or by its full name where that is hidden: a later
  constant of the same base name under a qualifier that need not be written, as a record names
  its fields, takes over its accesses*)
fun printed_const ctxt c =
  let val s = Proof_Context.extern_const ctxt c in if Long_Name.is_hidden s then c else s end;

(*a constant under the name of the concept, of the block or an instance declared in the
  concept, with the name of one that the type layer made for it: a field, a view (of its major
  parent or with a qualifier), a composite name*)
fun check_constant name b ctxt =
  let
    val thy = Proof_Context.theory_of ctxt;
    val x = Binding.name_of b;
    val c = Long_Name.append name x;
  in
    if Concept_Type.is_field thy c orelse is_some (Concept_Type.view_concept thy c) orelse
      Concept_Type.is_composite_name thy c
    then
      error ("The constant name " ^ quote x ^ " is already bound to the constant " ^
        printed_const ctxt c)
    else ()
  end;

(*the name of a constant that a block declares, checked in the block of a concept*)
fun check_name whose b = registered whose (fn name => tap (check_constant name b));

(*the lowest level of lthy that fixes one of the variables, none of which the bottom fixes*)
fun lowest_fixing xs lthy =
  if exists (Variable.is_fixed (innermost lthy)) xs
  then lowest_fixing xs (Local_Theory.end_nested lthy)
  else Local_Theory.level lthy;

(*A constant on its parameters.  Those that listen are told the constant on the parameters that the
  bottom of the block fixes (target_params of Generic_Target.background_foundation): it still awaits
  the variables of the unnamed contexts, which come last.  A constant that awaits some gets
  Isabelle's abbreviation of a locale (Generic_Target.locale_const) on the levels that fix one of
  them, with its mixfix, which has no other place.  Not on the nested levels further out, as in a
  locale: there those that listen give the name, and the abbreviation would be read before them*)
fun declare_const whose prmode (b, mx) const (type_params, term_params) lthy =
  let
    val kept =
      take_prefix is_Free
        (Variable.export_terms lthy (Local_Theory.target_of lthy) term_params);
    val awaited = drop (length kept) term_params;
    fun applied ts = Term.list_comb (const, type_params @ ts);
  in
    if null awaited then defined whose (b, mx) (applied term_params) lthy
    else
      let val lowest = lowest_fixing (map (#1 o dest_Free) awaited) lthy in
        lthy
        |> defined whose (b, NoSyn) (applied kept)
        |> Generic_Target.standard_const (fn (this, other) => this <> other andalso other >= lowest)
          prmode ((b, mx), applied term_params)
      end
  end;

(*the constant of the theory as in a theory target, but the theory gets no mixfix, and the levels
  of the block no abbreviation but that of declare_const: both are left to those that listen.
  The local name that the stock lifting binds lasts until the end of the command*)
fun foundation whose (((b, U), mx), (b_def, rhs)) params =
  check_name whose b
  #> Generic_Target.background_foundation (((b, U), NoSyn), (b_def, rhs)) params
  #-> (fn (lhs, def) =>
    declare_const whose Syntax.mode_default (b, mx) (head_of lhs) params #> pair (lhs, def));

fun target_abbrev whose prmode (b, mx) global_rhs (_, term_params) =
  check_name whose b
  #> Local_Theory.background_theory_result (Sign.add_abbrev (#1 prmode) (b, global_rhs))
  #-> (fn (lhs, _) =>
    declare_const whose prmode (b, mx) (Logic.unvarify_global lhs) ([], term_params));

(*a constant that another package declares in the background theory of a block
  (Local_Theory.Local_Const_Names), checked and told as the foundation does with its own, but
  after the declaration: a clashing component is then quoted by its full name (printed_const).
  It is told as it is, applied to no parameter of the block, as a record's field is declared*)
fun declared_elsewhere whose ((b, mx), c) =
  check_name whose b #> defined whose (b, mx) c;


(* the target *)

(*whether a fact that a context indexes by its proposition is taken apart as it comes in: read
  by the function on those facts (concept_reasoner.ML).  Off by default; a block puts it on for
  its own fact (target, below)*)
val auto_extraction =
  Attrib.setup_config_bool \<^binding>\<open>auto_concept_extraction\<close> (K false);

(*whose block a context lies in, where it lies in one: the target puts it (target, below)*)
structure Whose = Proof_Data
(
  type T = whose option;
  fun init _ = NONE;
);

fun place_of ctxt =
  (case Whose.get ctxt of
    SOME (Concept_Block {concept, ...}) => In_Concept concept
  | SOME (Instance_Context {instance, ...}) => In_Instance instance
  | NONE => Outside);

(*a constant that another package declares in the background theory of a block gets its short
  name and mixfix there as one that the block defines; none outside a block*)
val _ =
  Theory.setup (Context.theory_map (Local_Theory.Local_Const_Names.add 0 (fn lthy =>
    fn NONE => Option.map declared_elsewhere (Whose.get lthy)
     | some => some)));

(*what is printed after the lines of a block, where the block is opened and by print_context; at
  every opening, also in a batch build*)
structure Block_Printed = Hooks(type arg = local_theory type state = Pretty.T list);

(*the concept in whose block a context lies*)
fun block_of ctxt = (case place_of ctxt of In_Concept name => SOME name | _ => NONE);

(*a level of a local theory: neither a proof body nor a statement*)
fun on_level (Context.Proof ctxt) =
      not (Variable.is_body ctxt) andalso not (Proof_Context.is_stmt ctxt)
  | on_level (Context.Theory _) = false;

(*For the template rules package (Concept.template_rules), which does not ask in its own
  evaluations: where the attributes are given th before it is stored, the premises, as stated,
  that stand in front of it then, in order; of a theorem with the tag of forward_format, the
  concept premises among them go behind its major premises (put_in_front).  At a result before its
  export, as notes says (Coming_Premises).  Otherwise the hyps of th say them: in any other
  evaluation on a level of a block, which stores th (Pure's lemmas, declare, bundle; the local
  results of notes), and at a local form, which has hyps, where a level keeps it or a bundle
  that holds it is applied.  None elsewhere, and outside blocks*)
fun coming_premises ctxt th =
  (case (Coming_Premises.get ctxt, Whose.get ctxt) of
    (SOME premises, _) => SOME (Lazy.force premises)
  | (NONE, SOME whose) =>
      let
        val on_level = on_level (Context.Proof ctxt);
        val is_local = not (null (Thm.chyps_of th));
        val is_asked =
          (case Context_Position.application_of ctxt of
            Context_Position.Evaluation => on_level
          | Context_Position.Command => on_level andalso is_local
          | Context_Position.Inclusion => is_local
          | Context_Position.Activation => false);
      in
        if is_asked then
          SOME
            (case Global_Facts.existing_premises (assumption_prop whose) th of
              SOME premises => premises
            | NONE => Global_Facts.result_premises ctxt)
        else NONE
      end
  | (NONE, NONE) => NONE);

(*In a nested instance the instance's bindings shadow those of the host.*)
fun abbrevs_of_block thy whose =
  let
    fun bindings prop =
      let val (C, _, K) = the (dest_fact thy prop) in abbrevs_of thy C K end;
  in
    if Symtab.is_empty (Header_Abbrevs.get thy) then []
    else
      (case whose of
        Concept_Block {prop, ...} => bindings prop
      | Instance_Context {instance, rule, ...} =>
          let
            val host =
              (case ambient_of thy instance of
                NONE => []
              | SOME th =>
                  let
                    val (C, _, _) = the (dest_fact thy (Thm.concl_of th));
                    val {params, ...} = the (Concept_Type.get_instance thy instance);
                  in abbrevs_of thy C (hd params) end);
          in distinct (eq_fst (op =)) (bindings (Thm.concl_of rule) @ host) end)
  end;

(*the term bindings that the block in which ctxt lies is opened with, as checked; none outside a
  block*)
fun block_abbrevs ctxt =
  (case Whose.get ctxt of
    SOME whose => abbrevs_of_block (Proof_Context.theory_of ctxt) whose
  | NONE => []);

fun target (block as {whose, path, name, fixes, errors, ...}: block)
    : Named_Target.other_target =
  let
    val fixes' = map (fn (x, T) => (Binding.name x, SOME T, NoSyn)) fixes;
    fun setup thy0 =
      let
        (*the prefix of the block, for the lookup chain of later blocks: recorded where the block
          is opened, whatever it stores, while the theory has its own naming*)
        val thy = record_prefix (whose_name whose) path thy0;
        val ctxt =
          Proof_Context.init_global thy
          |> fold (Variable.declare_term o Free) fixes
          |> Proof_Context.add_fixes fixes' |> #2
          |> Whose.put (SOME whose);
        (*the fact of the block is a fact of a statement, as in a context with assumes: indexed
          by its proposition.  It is taken apart whatever auto_concept_extraction says: it is the
          package's own fact, not one that the user states; so it is a safe introduction rule of
          the block (take_in, concept_reasoner.ML).  A fact stated inside the block follows the
          setting of the user.  Where the theory has auto_apply_templates_at_context on, it is
          noted in the header, as the assumptions of context ... begin are, so that a walk that
          begins at it reads the limit of an opening (design B 38.1); in the block of a concept,
          where it is an assumption, the templates then apply to it*)
        fun as_statement f ctxt' =
          ctxt'
          |> Config.put auto_extraction true
          |> Proof_Context.set_stmt true
          |> Proof_Context.set_header
              (Config.get_global thy Template_Rules.auto_apply_templates_at_context)
          |> f
          |> Proof_Context.restore_header ctxt'
          |> Proof_Context.restore_stmt ctxt'
          |> Config.restore auto_extraction ctxt';
        val assumed =
          (case whose of
            Concept_Block {axiom, prop, ...} =>
              ctxt |> as_statement
                (Proof_Context.add_assms Assumption.assume_export
                  [((axiom, []), [(prop, [])])] #> #2)
          | Instance_Context {axiom, rule, ...} =>
              let
                val ctxt' = Variable.declare_term (Thm.prop_of rule) ctxt;
                val (fact, ctxt'') =
                  (case Thm.nprems_of rule of
                    0 => (rule, ctxt')
                  | _ =>
                      Assumption.add_assumes [Thm.cprem_of rule 1] ctxt'
                      |>> (fn ths => Thm.implies_elim rule (the_single ths)));
              in
                ctxt'' |> as_statement
                  (Proof_Context.note_thmss "" [((axiom, []), [([fact], [])])] #> #2)
              end);
      in
        assumed
        |> fold Variable.bind_abbrev (abbrevs_of_block thy whose)
        |> Proof_Context.put_default_fact_qualifiers (lookup_chain thy block)
        |> Config.put Local_Theory.global_form_enabled true
      end;
    fun pretty lthy =
      let
        val thy = Proof_Context.theory_of lthy;
        val ctxt = Proof_Context.init_global thy;
        val (keyword, assumes) =
          (case (whose, assumption_prop whose) of
            (Concept_Block {axiom, prop, ...}, _) => ("concept", [((axiom, []), [(prop, [])])])
          | (Instance_Context _, SOME A) => ("instance", [(Binding.empty_atts, [(A, [])])])
          | (Instance_Context _, NONE) => ("instance", []));
        (*an instance's type, by the concept that it declares, not expanded*)
        val of_type =
          (case whose of
            Instance_Context {rule, ...} =>
              let val (D, _, t) = the (dest_fact thy (Thm.concl_of rule)) in
                [Pretty.str " ::", Pretty.brk 1,
                 Syntax.pretty_typ ctxt
                  (Type (D, map #2 (Concept_Type.parameters_at thy D (fastype_of t))))]
              end
          | Concept_Block _ => []);
      in
        [Pretty.block (Pretty.keyword1 keyword :: Pretty.brk 1 :: Pretty.str name :: of_type @
          maps (fn elem => [Pretty.fbrk, Pretty.chunks (Element.pretty_ctxt ctxt elem)])
           ((not (null fixes') ? cons (Element.Fixes fixes'))
             (if null assumes then [] else [Element.Assumes assumes])))] @
          Block_Printed.invoke (Context.Proof lthy) lthy []
      end;
    fun not_possible message _ = error message;
  in
    {naming = block_naming path,
     setup = setup,
     operations =
      {define = Generic_Target.define (foundation whose),
       notes = notes block,
       abbrev = Generic_Target.abbrev (target_abbrev whose),
       declaration = declaration block,
       theory_registration = not_possible (#global_interpretation errors),
       locale_dependency = not_possible (#sublocale errors),
       pretty = pretty}}
  end;

(*the full name of a concept as a user writes it, reported at the name as a locale is*)
fun check_concept thy = #1 o Name_Space.check (Context.Theory thy) (#concepts (Data.get thy));

(*a name that a user writes for a target is first tried as the name of a concept*)
val _ =
  Theory.setup (Context.theory_map (Named_Target.Other_Target.add 0 (fn (thy, (xname, pos)) =>
    fn NONE =>
        if names_concept thy xname
        then SOME (target (concept_block thy (check_concept thy (xname, pos))))
        else NONE
      | some => some)));


(* what a declaration prints *)

(*the line of a constant c of the theory, or of an abbreviation: c :: "its type"*)
fun pretty_constant thy c =
  let val ctxt = Proof_Context.init_global thy in
    Pretty.block
     [Pretty.str "  ", Pretty.str (Proof_Context.extern_const ctxt c), Pretty.str " ::",
      Pretty.brk 1,
      Pretty.quote
        (Syntax.pretty_typ ctxt
          (Logic.unvarifyT_global (Consts.type_scheme (Sign.consts_of thy) c)))]
  end;

(*the constants of a new concept that a user can write: its predicate, the view of its major
  parent and its composite names where it has them, then its fields and its parents with a
  qualifier in the order of the header*)
fun pretty_constants thy ({name = b, items, ...}: header) =
  let
    val name = Sign.full_name thy b;
    val consts =
      name :: map (Long_Name.append name) (Concept_Type.reserved_view_names thy name) @
      map (fn {name = x, ...} => Long_Name.append name (Binding.name_of x)) items;
  in
    Pretty.chunks
      (Pretty.str ("Defined the new " ^ Concept_Type.plural consts "constant") ::
        map (pretty_constant thy) consts)
  end;


(** the command **)

val _ =
  Outer_Syntax.command \<^command_keyword>\<open>concept\<close> "declare a concept"
    (header -- Parse.opt_begin --| cut (Scan.ahead Parse.eof) >> (fn (header, begin) =>
      Toplevel.begin_main_target begin (fn thy =>
        let
          val ({name, ...}, thy') = declare header thy;
          val _ =
            if Config.get_global thy' Proof_Display.show_results
            then Pretty.writeln (pretty_constants thy' header) else ();
        in Named_Target.init_other [] (target (concept_block thy' name)) thy' end)));

end;
