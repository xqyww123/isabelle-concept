(*  Title:      concept_import.ML

The import of the rules of a concept (5.3 of the import plan): a rule of a concept, stated on a
variable structure, is copied to a site, an instance, and rewritten to what is written there,
so that its declarations take effect on that writing.  Here: the notes of the concepts, the
handlers by which the declarations of a note are judged and declared at a site, the attribute
concept_import_simp, which changes the selector Simpset, the attribute concept_import_too_general,
which declares patterns of copies that get no declaration, the copy of a rule, the sites with what
they hold, and the calls that keep every site complete.

First version (11.5 of the plan): no case split.
*)

signature CONCEPT_IMPORT =
sig
  type declaration = {copy: thm, source: Token.src, through_body: bool}
  type judged =
   {general: thm, original: thm, copy: thm, source: Token.src, fixed: unit -> thm,
    holds: term -> bool}
  datatype at_own = Nothing | Itself | Another of handler
  withtype handler =
   {needed: Proof.context -> judged -> bool,
    declare: declaration list -> Context.generic -> Context.generic,
    gathered: bool,
    part: Proof.context -> thm -> term list,
    rules: Proof.context -> thm -> {prems: term list, bound: term list} list,
    matches_own_premise: Proof.context -> thm -> bool,
    known_by: Proof.context -> thm -> term list, tools: string list,
    at_own: at_own, at_sites: bool, deletion_where_added: bool, pruned_on_hold: bool}
  val is_deletion: Token.src -> bool
  val apply_attribute: declaration list -> Context.generic -> Context.generic
  val needed_by_part: (Proof.context -> thm -> term list) -> Proof.context -> judged -> bool
  val is_changed: theory -> {general: term, copy: term, holds: term -> bool} -> bool
  val is_imported: thm -> bool
  val says_something_new: Proof.context -> {general: thm, copy: thm, fact: thm} -> bool
  val add_handler: xstring -> handler -> Context.generic -> Context.generic
  datatype id = Own of serial | Made of string * id
  type note =
   {id: id, rule: thm, sources: Token.src list, through_body: bool, binding: binding option,
    marked: bool, inner: Token.src list, states: bool, origin: (thm * term) option}
  val notes_of: theory -> string -> note list  (*for tests*)
  type copy = {copy: thm, held: thm list, sources: Token.src list}
  val site_names: theory -> string list  (*for tests*)
  val copies_at: theory -> string -> copy list  (*for tests*)
  val copies_at_own: theory -> string -> copy list  (*for tests*)
  val concept_premise: theory -> thm -> int
  val name_of_copy: theory -> thm -> term -> Thm_Name.T option
  val copy_at: Proof.context -> {first: bool} -> Position.T -> int -> thm -> thm -> thm option
  val of_concept_copy: Proof.context -> Position.T -> thm -> thm -> thm
  val import_facts: (binding option * Position.T * thm) list ->
    Proof.context -> (string * thm list) list * Proof.context
  val use_concept: (binding option * term) list -> Proof.state -> Proof.state
  val use_concept_cmd: (binding option * string) list -> Proof.state -> Proof.state
end;

structure Concept_Import: CONCEPT_IMPORT =
struct

(** notes, handlers, sites **)

(* notes *)

(*the identity of a note: a rule of the concept gets a serial where it is recorded; a note made
  at a site has the site and the identity of the note it is made from*)
datatype id = Own of serial | Made of string * id;

fun id_ord (Own i, Own j) = int_ord (i, j)
  | id_ord (Own _, Made _) = LESS
  | id_ord (Made _, Own _) = GREATER
  | id_ord (Made a, Made b) = prod_ord fast_string_ord id_ord (a, b);

structure Idtab = Table(type key = id val ord = id_ord);

(*a note of the table of a concept C.  rule: its first premise is C ?S; sources: its
  declarations as they are written, a deletion among them is one whose first argument is del;
  through_body: a note made at an instance in a concept, or made of such a note: no instance in
  a concept takes it; binding: the name of its fact below the concept, by which a site binds its
  copy; marked: by concept_export, so that every site binds it; inner: the attributes written
  inside concept_export, which act on the copy after the declarations (2 of
  CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md); states: the command of the note states the fact,
  so that what its inner attributes leave of the copy is bound by the name; origin: of a note
  made at a site, the rule of the concept that it comes from and the term on which that rule
  stands in it, in the variables of the note*)
type note =
 {id: id, rule: thm, sources: Token.src list, through_body: bool, binding: binding option,
  marked: bool, inner: Token.src list, states: bool, origin: (thm * term) option};


(* handlers *)

(*a declaration of a copy, or, for an inner attribute, of the theorem that the attributes before
  it have left of the copy.  source: its values as they go with the copy (carried_source);
  through_body: the copy is made at an instance in a concept, or of a note made at one*)
type declaration = {copy: thm, source: Token.src, through_body: bool};

(*What a handler judges at a place: a declaration source of a note on its copy.  general: the
  rule that the tool has, the last on the way to the note that a site could declare
  (last_declarable).  original: the rule of the concept, on which the declaration was written.
  fixed: the copy with the variables of the place fixed, which no function renames; holds:
  whether a concept fact in those variables holds there without a condition*)
type judged =
 {general: thm, original: thm, copy: thm, source: Token.src, fixed: unit -> thm,
  holds: term -> bool};

(*How the declarations of one attribute are imported.  needed: whether a site needs the
  declaration on the copy; it runs in the context of the theory.  declare: on a theory, on a
  level of an open block, on the context of a proof; it may add nothing where the tool has a
  rule that does the same already.  needed gets the source of the note, declare the source
  carried with the copy.  gathered: the additions are handed over
  together, before the next deletion and at the end of a call; else one by one, in the order
  of the notes.  part: the part of a rule that the tool matches.  rules: the rules that the tool
  makes of a theorem, each with its premises and the terms that a match binds, by which
  shows_structure and withheld judge a copy; with none every copy passes.  matches_own_premise:
  whether a rule that the tool makes of a theorem matches a premise of the theorem's own, so that
  the tool, solving that premise, would try the rule again (step 4a of the judgement in 5 of
  CONCEPT_DESIGN_E_IMPORT.md); K (K false) for a tool that does not.  known_by: the
  propositions by which the tool knows a rule, so that a deletion finds it.  tools: those to which
  the attribute declares, from which its deletion takes a rule, by names that the handlers share:
  iff has those of simp and of rule (after_declaration).  at_own: what it
  does at the concept's own structure variable (5.3, "the block imports into its own structure
  variable"): nothing; Itself, as at a site, the value for a handler of another tool; what
  another handler does, of which only needed, declare, gathered, deletion_where_added and
  pruned_on_hold are read.  at_sites: it declares its additions at every import site; else
  there only a note marked concept_export gets them, and a site other than a view makes no copy
  for them (4.1, 4.3 of CONCEPT_DESIGN_E_IMPORT.md).
  deletion_where_added: a site hands a deletion the copies held under a key only where it has
  declared an addition of the same attribute under the key, not those held for other
  declarations (4.6 of CONCEPT_DESIGN_E_IMPORT.md); else every copy held under the key.
  pruned_on_hold: an addition is on hold (Hold) where the copy has lost every premise of the
  rule that the tool matches, as the tool would then try it on every goal or fact*)
datatype at_own = Nothing | Itself | Another of handler
withtype handler =
 {needed: Proof.context -> judged -> bool,
  declare: declaration list -> Context.generic -> Context.generic,
  gathered: bool,
  part: Proof.context -> thm -> term list,
  rules: Proof.context -> thm -> {prems: term list, bound: term list} list,
  matches_own_premise: Proof.context -> thm -> bool,
  known_by: Proof.context -> thm -> term list, tools: string list,
  at_own: at_own, at_sites: bool, deletion_where_added: bool, pruned_on_hold: bool};


(* sites *)

(*What a site holds of a rule on a structure term.  held: every copy that the site has held for
  it, the newest first: a deletion reaches them all; declarations: what they got, by the note
  that gave it, the inner attributes among them.  Nothing that an inner attribute gives is kept*)
type site_copy = {held: thm list, declarations: (id * Token.src list) list};

(*what a site holds, as it is shown; copy: the newest held*)
type copy = {copy: thm, held: thm list, sources: Token.src list};

fun same_source (src, src') =
  #1 (Token.name_of_src src) = #1 (Token.name_of_src src') andalso
  eq_list (op =)
    (map Token.content_of (Token.args_of_src src), map Token.content_of (Token.args_of_src src'));

(*A copy that a site registers as a template rule, by its proposition and the number of its
  trigger premise (9 of CONCEPT_E_DIRECTION_PLAN.md).  withheld: the additions that are withheld
  from it, as they go with the copy, the latest first, each with its key and with the deletions
  that take back a part of it, as simp del of iff; registered: the lists of the template rules
  that stand for it: one, or several where theories are merged*)
structure Templates =
  Table(type key = term * int val ord = prod_ord Term_Ord.fast_term_ord int_ord);

type template =
 {copy: thm, binding: binding, withheld: ((term * Token.src) * Token.src list) list,
  registered: Token.src list list};

val same_addition = eq_pair (op aconv) same_source;

(*Where the copies of a site go as notes.  Global_Instance: nowhere.  View: a view of the
  concept; every copy is a note of the concept.  Body: an instance in the concept; what it
  declares is a note of the concept, under the premise of the concept, which is the term, in
  the variables of the theorem of the site.  No_Site: a call with no site, in a proof; nowhere.
  Own_Structure: a call with no site, at the concept's own structure variable; nowhere*)
datatype kind =
  Global_Instance | View of string | Body of string * term | No_Site | Own_Structure;

fun host_of (View C) = SOME C
  | host_of (Body (C, _)) = SOME C
  | host_of Global_Instance = NONE
  | host_of No_Site = NONE
  | host_of Own_Structure = NONE;

(*a site at an instance in a concept, which takes no note that has been through such an instance*)
fun at_body_instance (Body _) = true
  | at_body_instance _ = false;

(*A site: the rules of its concept are imported there from its declaration and kept complete.
  theorem: [q ==>] D t, what gives its concept fact, its parameters schematic; prefix: the name
  of the site by its segments, under which its named copies are bound, each with whether it
  must be written; processed: the notes of its groups that it has been through and not passed,
  taken or left out by a fixed judgement; passed: the notes that it has not taken because of
  what is recorded of their groups, see by_one_way; copies: what it holds, not what it only
  binds by a name, by the structure term and the proposition of the rule of the concept; made:
  the notes made there for the host, by the same key, each as its rule and the term of its
  origin; templates: the copies that it registers as template rules; named: the names by which it
  has bound copies, or what the inner attributes of a note left of them, each with the concept of
  the table of their rules and their keys*)
type site =
 {name: string, theorem: thm, kind: kind, prefix: (string * bool) list,
  processed: unit Idtab.table, passed: unit Idtab.table, copies: site_copy Termtab.table,
  made: (thm * term) Termtab.table, templates: template Templates.table,
  named: (string * term list) Symtab.table};

(*the key of a copy: the structure term, its variables by the order in which they occur, as
  their names can vary from note to note, and the proposition of the rule of the concept*)
fun copy_key (u, prop) = Logic.mk_implies (Logic.mk_term (Concept_Reasoner.canonical u), prop);

fun dest_key key = apfst Logic.dest_term (Logic.dest_implies key);


(* data *)

fun trim_note ({id, rule, sources, through_body, binding, marked, inner, states, origin}: note)
    : note =
  {id = id, rule = Thm.trim_context rule, sources = (map o map) Token.trim_context sources,
   through_body = through_body, binding = binding, marked = marked,
   inner = (map o map) Token.trim_context inner, states = states,
   origin = Option.map (apfst Thm.trim_context) origin};

(*the theorems of a note into thy; its tokens are transferred where they are read
  (Token.syntax_generic)*)
fun transfer_note thy
    ({id, rule, sources, through_body, binding, marked, inner, states, origin}: note) : note =
  {id = id, rule = Thm.transfer thy rule, sources = sources, through_body = through_body,
   binding = binding, marked = marked, inner = inner, states = states,
   origin = Option.map (apfst (Thm.transfer thy)) origin};

fun trim_copy ({held, declarations}: site_copy) : site_copy =
  {held = map Thm.trim_context held,
   declarations = (map o apsnd o map o map) Token.trim_context declarations};

fun trim_template ({copy, binding, withheld, registered}: template) : template =
  {copy = Thm.trim_context copy, binding = binding,
   withheld =
    withheld |> map (fn ((key, addition), deletions) =>
      ((key, map Token.trim_context addition), (map o map) Token.trim_context deletions)),
   registered = (map o map o map) Token.trim_context registered};

(*what two theories hold under one key: every copy that either holds, those of the first in
  front, and the declarations of every note of both.  What both have from one ancestor is one
  object and stays as it is, here and in the merges below*)
fun merge_copies
    (c1 as {held, declarations}: site_copy,
     c2 as {held = held', declarations = declarations'}: site_copy) : site_copy =
  if pointer_eq (c1, c2) then raise Termtab.SAME
  else
   {held = distinct Thm.eq_thm_prop (held @ held'),
    declarations = AList.merge (op =) (K true) (declarations, declarations')};

(*what two theories register for one copy and trigger premise: the merged theory has the template
  rules of both, until the site next changes the list*)
fun merge_templates
    (t1 as {copy, binding, withheld, registered}: template,
     t2 as {withheld = withheld', registered = registered', ...}: template) : template =
  if pointer_eq (t1, t2) then raise Templates.SAME
  else
   {copy = copy, binding = binding,
    withheld = AList.join same_addition (K (Library.merge same_source)) (withheld, withheld'),
    registered = Library.merge (eq_list same_source) (registered, registered')};

(*the notes of the second that the first has not, after those of the first: an addition stays
  in front of the deletion that follows it*)
fun merge_notes (notes1: note list, notes2: note list) =
  if pointer_eq (notes1, notes2) then raise Symtab.SAME
  else
    let val known = Idtab.make_set (map #id notes1)
    in notes1 @ filter_out (Idtab.defined known o #id) notes2 end;

(*What either theory has taken, declared, made or named stays.  A note that only one theory
  has passed is judged again, by what the merged theory has recorded: a theory that has not the
  site, see merge_site_tables, has passed nothing*)
fun merge_sites (s1: site, s2: site) : site =
  if pointer_eq (s1, s2) then raise Symtab.SAME
  else
   {name = #name s1, theorem = #theorem s1, kind = #kind s1, prefix = #prefix s1,
    processed = Idtab.merge (K true) (#processed s1, #processed s2),
    passed =
     Idtab.fold (fn (id, ()) => not (Idtab.defined (#passed s2) id) ? Idtab.delete id)
       (#passed s1) (#passed s1),
    copies = Termtab.join (K merge_copies) (#copies s1, #copies s2),
    made = Termtab.merge (K true) (#made s1, #made s2),
    templates = Templates.join (K merge_templates) (#templates s1, #templates s2),
    named = Symtab.merge (K true) (#named s1, #named s2)};

(*a site that one theory lacks has passed nothing there*)
fun merge_site_tables (sites1: site Symtab.table, sites2: site Symtab.table) =
  let
    fun alone other =
      Symtab.map (fn name => fn site as {theorem, kind, prefix, processed, copies, made,
          templates, named, ...}: site =>
        if Symtab.defined other name then site
        else
          {name = name, theorem = theorem, kind = kind, prefix = prefix,
           processed = processed, passed = Idtab.empty, copies = copies, made = made,
           templates = templates, named = named});
  in
    if pointer_eq (sites1, sites2) then sites1
    else Symtab.join (K merge_sites) (alone sites2 sites1, alone sites1 sites2)
  end;

structure Data = Theory_Data
(
  type T =
   {handlers: handler Symtab.table,  (*by the name of the attribute*)
    tables: note list Symtab.table,  (*by the concept, in the order of recording*)
    sites: site Symtab.table,
    order: string list};  (*the sites, the latest first*)
  val empty = {handlers = Symtab.empty, tables = Symtab.empty, sites = Symtab.empty, order = []};
  fun merge
      ({handlers = handlers1, tables = tables1, sites = sites1, order = order1},
       {handlers = handlers2, tables = tables2, sites = sites2, order = order2}) =
    {handlers = Symtab.merge (K true) (handlers1, handlers2),
     tables = Symtab.join (K merge_notes) (tables1, tables2),
     sites = merge_site_tables (sites1, sites2),
     order =  (*as Library.merge: order1 names the sites of sites1*)
      if pointer_eq (order1, order2) then order1
      else filter_out (Symtab.defined sites1) order2 @ order1};
);

fun map_data f =
  Data.map (fn {handlers, tables, sites, order} =>
    let val (handlers', tables', sites', order') = f (handlers, tables, sites, order)
    in {handlers = handlers', tables = tables', sites = sites', order = order'} end);

(*A way by which the rules of a group reach a destination: the site that reads them, "" for a
  call in a proof, and the concept of the table that it reads them from.  It names no site that
  has made a note, so that it holds whichever way the notes of that table come by*)
type way = string * string;

(*The groups that a destination has taken, each with its way (5.3, "kept complete", what is
  recorded): a group is the concept of the rules and the term on which they stand.  The
  destination is the concept to which the notes of a site go, shared by its views and the
  instances in it, or a global instance by itself.  A group is recorded when it first comes;
  every site records its groups at its declaration, also while there is no rule yet; a group
  that a merge of theories brings without a note is recorded by the next completion; later
  rules of the group come by the way recorded.  Where theories are merged the way of the first
  stays.  A note that a site has made into the table of a concept is valid where every step of
  its identity is the way recorded for its group at the concept of the table of that step, see
  valid_notes; every site reads only valid notes*)
structure Groups = Theory_Data
(
  type T = (string * term * way) list Symtab.table;
  val empty = Symtab.empty;
  fun merge tabs =
    Symtab.join (fn _ => fn (groups1, groups2) =>
      groups1 @
        filter_out (fn (A, g, _) => exists (fn (A', g', _) => A = A' andalso g aconv g') groups1)
          groups2) tabs;
);

(*the term of a group as it is recorded: for a concept with the structure of the host, a
  variable; the variables by the order in which they occur, so that one group has one form
  whichever site records it*)
fun mk_group (host, u) =
  Concept_Reasoner.canonical
    (case host of
      SOME S => Logic.mk_implies (Logic.mk_term S, Logic.mk_term u)
    | NONE => Logic.mk_term u);

(*the term of a recorded group, for a concept on the structure s of the host, its other
  variables apart from those of s*)
fun group_on thy host g =
  (case host of
    SOME s =>
      let
        val inc = Logic.incr_indexes ([], Term.maxidx_of_term s + 1);
        val (S, u) = apply2 (inc o Logic.dest_term) (Logic.dest_implies g);
      in Envir.subst_term (Pattern.match thy (S, s) (Vartab.empty, Vartab.empty)) u end
  | NONE => Logic.dest_term g);

(*by the proposition of a rule of a concept as its note has it, the copies of it that sites have
  by a name: the site, the structure term of the key, the name*)
structure Index = Theory_Data
(
  type T = (string * term * Thm_Name.T) list Termtab.table;
  val empty = Termtab.empty;
  val merge =
    Termtab.merge_list (fn ((a, t, n), (b, u, m)) => a = b andalso t aconv u andalso n = m);
);

(*the notes of a concept as they are stored, their theorems without the context of a theory*)
fun stored_notes thy C : note list = these (Symtab.lookup (#tables (Data.get thy)) C);

fun notes_of thy C = map (transfer_note thy) (stored_notes thy C);

(*the stored notes by their tables and identities; a table is indexed where it is first asked*)
fun notes_by_id thy =
  let
    val by_id =
      #tables (Data.get thy) |> Symtab.map (fn _ => fn notes: note list =>
        Lazy.lazy (fn () => Idtab.make (map (fn note => (#id note, note)) notes)));
  in fn C => fn id => the (Idtab.lookup (Lazy.force (the (Symtab.lookup by_id C))) id) end;

fun add_notes notes =
  map_data (fn (handlers, tables, sites, order) =>
    (handlers,
      fold (fn (C, note) => Symtab.map_default (C, []) (fn notes => notes @ [note])) notes tables,
      sites, order));

fun get_site thy = Symtab.lookup (#sites (Data.get thy));

fun the_site thy name : site =
  (case get_site thy name of
    SOME site => site
  | NONE => error ("Unknown import site " ^ quote name));

val site_names = rev o #order o Data.get;

fun held_copies thy (copies: site_copy Termtab.table) : copy list =
  Termtab.dest copies |> map (fn (_, {held, declarations}) =>
    let val held' = map (Thm.transfer thy) held
    in {copy = hd held', held = held', sources = maps #2 declarations} end);

fun copies_at thy name = held_copies thy (#copies (the_site thy name));

(*the handler of an attribute is registered under the name that the context resolves; a later
  one replaces it*)
fun add_handler xname handler context =
  let val name = Attrib.check_name_generic context (xname, Position.none) in
    Context.mapping
      (map_data (fn (handlers, tables, sites, order) =>
        (Symtab.update (name, handler) handlers, tables, sites, order))) I context
  end;

fun get_handler thy (src: Token.src) =
  Symtab.lookup (#handlers (Data.get thy)) (#1 (Token.name_of_src src));

(*the handler of a declaration at the concept's own structure variable*)
fun handler_at_own thy src =
  (case get_handler thy src of
    SOME (handler as {at_own = Itself, ...}) => SOME handler
  | SOME {at_own = Another handler, ...} => SOME handler
  | _ => NONE);



(** the handlers of the package **)

(*"add" and "del" as Attrib.add_del reads them*)
fun is_deletion src =
  (case Token.args_of_src src of
    tok :: _ => Token.is_proper tok andalso Token.content_of tok = "del"
  | [] => false);

(*What a site holds as withheld from a copy after a further declaration.  An addition enters the
  list, or stands afresh in its place.  A deletion ends an addition of its key where it and the
  deletions that the addition has concern all its tools; where it concerns some of them it is kept
  with the addition and takes them back at every instance (9.7 of CONCEPT_E_DIRECTION_PLAN.md).
  tools: those of a declaration*)
fun after_declaration tools (key, source) withheld =
  if is_deletion source then
    withheld |> map_filter (fn entry as ((key', addition), deletions) =>
      let val deletions' = insert same_source source deletions in
        if not (key aconv key') orelse null (inter (op =) (tools source) (tools addition))
        then SOME entry
        else if subset (op =) (tools addition, maps tools deletions') then NONE
        else SOME ((key', addition), deletions')
      end)
  else AList.update same_addition ((key, source), []) withheld;

(*the list of the template rule; empty, for no rule, where no addition is left*)
fun template_list ({withheld, ...}: template) =
  rev withheld |> map (apfst #2) |> distinct (eq_pair same_source (eq_list same_source))
  |> maps (op ::);

(*the attribute itself on the copy, as a locale replays a note*)
fun apply_attribute (declarations: declaration list) =
  fold (fn {copy, source, ...} => fn context =>
    Thm.attribute_declaration (Attrib.attribute (Context.proof_of context) source) copy context)
    declarations;


(* the part by which a tool matches a rule *)

(*the concept of a concept fact C t, and t*)
fun dest_fact thy = Option.map (fn (C, _, t) => (C, t)) o Concept_Package.dest_fact thy;

(*C for a premise C ?x: a rule with it first is a note of C; none for the base concept, which is
  on a lookup chain once at each type layer (3.3)*)
fun note_concept thy prem =
  (case dest_fact thy prem of
    SOME (C, Var _) => if C = Concept_Type.base_name thy then NONE else SOME C
  | _ => NONE);

(*note_concept of the first premise*)
fun first_note_concept thy th =
  (case Thm.prems_of th of
    prem :: _ => note_concept thy prem
  | [] => NONE);

(*the premises that are the rule's own: concept premises take no position (7.2 of the fact
  plan)*)
fun own_prems thy th = filter_out (Concept_Reasoner.is_concept_premise thy) (Thm.prems_of th);

(*the number of the first concept premise of a rule; 0 for none*)
fun concept_premise thy rule =
  find_index (Concept_Reasoner.is_concept_premise thy) (Thm.prems_of rule) + 1;

fun is_Var_concl th =
  (case Thm.concl_of th of \<^Const_>\<open>Trueprop for \<open>Var _\<close>\<close> => true | Var _ => true | _ => false);

(*the conclusion; of a rule whose conclusion is a variable alone, the premises it consumes,
  the first where it says none*)
fun matching_position ctxt th =
  let val thy = Proof_Context.theory_of ctxt in
    if is_Var_concl th then
      (case
        filter_out (Concept_Reasoner.is_concept_premise thy)
          (take (Rule_Cases.get_consumes th) (Thm.prems_of th))
       of
        [] => take 1 (own_prems thy th)
      | prems => prems)
    else [Thm.concl_of th]
  end;

fun first_premise ctxt th = take 1 (own_prems (Proof_Context.theory_of ctxt) th);

(*the premises that also fills with the calculation and the new fact*)
fun first_two_premises ctxt th = take 2 (own_prems (Proof_Context.theory_of ctxt) th);

(*the form of the conclusion, the conclusion itself where it has none: the intro table brings an
  entry into form (Form.of_thm).  It is made with nothing held, the entry with the premises of
  the rule held: the two differ only where a step of the form needs a premise*)
fun conclusion_form ctxt th =
  let val concl = Thm.concl_of th in
    [the_default concl
      (Option.map Concept_Reasoner.form_prop (Concept_Reasoner.form_of_goal ctxt concl))]
  end;

(*the rewrite rules that the simplifier makes of a theorem: an equation, or a statement of a
  registered relation, read as the simplifier reads it (Simplifier.mksimps leaves out the
  latter).  bound: what a match binds, the left side, and of a relation its instance*)
fun rewrite_rules ctxt th =
  #1 (Raw_Simplifier.mksimps_context th ctxt) |> map (fn rule =>
    let
      val (lhs, rhs, bound) =
        (case Thm.concl_of rule of
          \<^Const_>\<open>Pure.eq _ for lhs rhs\<close> => (lhs, rhs, [lhs])
        | concl =>
            let val (U, (lhs, rhs)) = the (Cong_Entailment.read_statement ctxt concl)
            in (lhs, rhs, [U, lhs]) end);
    in {prems = Thm.prems_of rule, lhs = lhs, rhs = rhs, bound = bound} end);

fun left_sides ctxt th = map #lhs (rewrite_rules ctxt th);

fun rewrites ctxt th =
  map (fn {prems, bound, ...} => {prems = prems, bound = bound}) (rewrite_rules ctxt th);

(*a copy that states nothing, True or t = t or t \<equiv> t, or that is empty, with a premise False
  (5 of CONCEPT_DESIGN_E_IMPORT.md)*)
fun is_trivial_or_empty th =
  (case Thm.concl_of th of
    \<^Const_>\<open>Trueprop for \<^Const_>\<open>True\<close>\<close> => true
  | \<^Const_>\<open>Trueprop for \<^Const_>\<open>HOL.eq _ for t u\<close>\<close> => t aconv u
  | \<^Const_>\<open>Pure.eq _ for t u\<close> => t aconv u
  | _ => false) orelse
  member (op aconv) (Thm.prems_of th) \<^prop>\<open>False\<close>;

val structure_marker = Name.internal "concept_structure";

(*The parts of the general form of a note, as part gives them, with the structure term ?S of
  its first premise C ?S as the variable named structure_marker, which the part function has
  not renamed; and C*)
fun marked_parts part ctxt general =
  let
    val thy = Proof_Context.theory_of ctxt;
    val (C, s) = the (dest_fact thy (Thm.major_prem_of general));
    val (xi, T) = Term.dest_Var s;
    val marked =
      Thm.instantiate
        (TVars.empty, Vars.make [((xi, T), Thm.cterm_of ctxt (Free (structure_marker, T)))])
        (Thm.transfer thy general)
      |> Rule_Cases.save general;
    fun unmark (Free (x, U)) =
          if x = structure_marker then Var ((structure_marker, 0), U) else Free (x, U)
      | unmark t = t;
  in (map (Term.map_aterms unmark) (part ctxt marked), C) end;

(*Whether one of the parts ts of a copy is an instance of the parts of the general form only
  where they put the structure term ?S of the rule on terms w where C w does not hold: there the
  rule as it is does not apply (5.3, "the criterion").  marked: those parts with ?S marked, and
  C.  The fact that fills the rule holds there, so a part on its structure term counts*)
fun elsewhere_only thy holds (marked, C) ts =
  let
    (*of a part of the copy that the general form matches only where it puts ?S on a term,
      these terms*)
    fun elsewhere t =
      let
        val ons =
          marked |> map_filter (fn g =>
            try (Pattern.match thy (g, t)) (Vartab.empty, Vartab.empty)
            |> Option.map (fn (_, tenv) =>
                Option.map #2 (Vartab.lookup tenv (structure_marker, 0))));
      in if exists is_none ons then NONE else SOME (map the ons) end;
  in
    ts |> map_filter elsewhere
    |> exists (forall (fn w => not (holds (HOLogic.mk_Trueprop (Concept_Type.holds C w)))))
  end;

(*of the parts of the copy, as part gives them*)
fun on_other_structure part ctxt ({general, fixed, holds, ...}: judged) =
  elsewhere_only (Proof_Context.theory_of ctxt) holds (marked_parts part ctxt general)
    (part ctxt (fixed ()));

(*A copy is needed where some part of it is an instance of no part of the general form, or
  on_other_structure.  The plain comparison comes first: it decides most judgements without the
  marked form, and it keeps every copy that it alone declares.  A trivial or empty copy never
  comes here (import_notes)*)
fun needed_by_part part ctxt (arg as {general, copy, ...}: judged) =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun unmatched generals t = not (exists (fn g => Pattern.matches thy (g, t)) generals);
  in
    exists (unmatched (part ctxt general)) (part ctxt copy) orelse
    on_other_structure part ctxt arg
  end;

fun without_concept_premises thy prop =
  Logic.list_implies
    (filter_out (Concept_Reasoner.is_concept_premise thy) (Logic.strip_imp_prems prop),
      Logic.strip_imp_concl prop);

(*Whether a copy states something that the general form does not (3.2 of
  CONCEPT_DESIGN_E_IMPORT.md): needed_by_part with the whole statement as the part, each without
  all its concept premises.  ?S is that of the first concept premise C ?S of the general form;
  holds: whether a concept fact in the variables of the copy holds where it is made, the fact
  that fills the general form among them*)
fun is_changed thy {general, copy, holds} =
  let val statement = without_concept_premises thy in
    not (Pattern.matches thy (statement general, statement copy)) orelse
    (case find_first (Concept_Reasoner.is_concept_premise thy) (Logic.strip_imp_prems general)
        |> Option.mapPartial (dest_fact thy) of
      SOME (C, S as Var (_, T)) =>
        let val mark = Term.map_aterms (fn t => if t = S then Var ((structure_marker, 0), T) else t)
        in elsewhere_only thy holds ([statement (mark general)], C) [statement copy] end
    | _ => false)
  end;

(*A view replaces the host premise. A Body puts it before the premise of its instance,
  if any. Only one Body can occur on the way to a note.*)
fun body_premise thy (Made (name, id)) =
      let val {kind, theorem, ...} = the_site thy name in
        if at_body_instance kind then try hd (Thm.prems_of theorem) else body_premise thy id
      end
  | body_premise _ (Own _) = NONE;

(*The original rule, less its first premise, must match the whole remaining statement at
  one structure where its concept holds. With further concept premises, take off only the
  concept facts put in front by the place and the instance in a concept. Never infer that
  prefix from the number of premises left after pruning.*)
fun restates_original ctxt original (note: note) in_front fixed holds =
  let
    val thy = Proof_Context.theory_of ctxt;
    val (generals, C) =
      marked_parts (fn _ => fn th => [#2 (Logic.dest_implies (Thm.prop_of th))]) ctxt original;
    val general = the_single generals;
    val copy = Thm.prop_of (fixed ());
    fun matches prop =
      (case try (Pattern.match thy (general, prop)) (Vartab.empty, Vartab.empty) of
        SOME (_, tenv) =>
          (case Vartab.lookup tenv (structure_marker, 0) of
            SOME (_, w) => holds (HOLogic.mk_Trueprop (Concept_Type.holds C w))
          | NONE => true)
      | NONE => false);
  in
    if exists (Concept_Reasoner.is_concept_premise thy) (Logic.strip_imp_prems general) then
      let
        val (front, rest) = Logic.strip_prems (in_front, [], copy);
        val nested = if #through_body note then body_premise thy (#id note) else NONE;
      in
        forall (is_some o dest_fact thy) front andalso
        Logic.count_prems rest = Logic.count_prems general + length (the_list nested) andalso
        (case nested of
          NONE => matches rest
        | SOME prem =>
            let val (p, tail) = Logic.dest_implies rest
            in Pattern.matches thy (prem, p) andalso matches tail end)
      end
    else matches (without_concept_premises thy copy)
  end;

(*the concept premises of a rule that a tool makes of a copy, each with the terms whose variables
  have values when the tool comes to it: what a match binds, and the premises of the rule's own
  before it*)
fun given_concept_premises thy {prems, bound} =
  #1 (fold (fn prem => fn (concept_prems, given) =>
      if Concept_Reasoner.is_concept_premise thy prem
      then ((prem, given) :: concept_prems, given)
      else (concept_prems, prem :: given))
    prems ([], bound));

(*whether each variable of a concept premise has a value so, those of left_out aside, by name: of
  terms, of types*)
fun has_values left_out (prem, given) =
  let
    fun within names add =
      subset (op =)
        (filter_out (fn ((x, _), _) => member (op =) names x) (add prem []), fold add given []);
  in within (#1 left_out) Term.add_vars andalso within (#2 left_out) Term.add_tvars end;

(*Whether a copy may get an addition (5 of CONCEPT_DESIGN_E_IMPORT.md): where the concept
  premises of a rule that the tool makes of it have a variable, each of their variables is bound
  by a match of the rule or is in a premise of the rule's own before that concept premise, which
  the tool solves first, from a fact; and the match shows a structure.  Else the tool would look
  for a structure, or try any term of the right type as one: \<open>0 \<in> ?H\<close> at the subgroups of
  the integers.  A concept premise without variables asks the same at every match*)
fun shows_structure ctxt ({rules, ...}: handler) copy =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun has_structure Ts t =
      is_some (Concept_Type.owner_of_type thy (fastype_of1 (Ts, t))) orelse
      (case t of
        Abs (_, T, body) => has_structure (T :: Ts) body
      | f $ x => has_structure Ts f orelse has_structure Ts x
      | _ => false);
  in
    rules ctxt copy |> forall (fn rule as {bound, ...} =>
      let val concept_prems = given_concept_premises thy rule in
        forall (has_values ([], []) o apsnd (K [])) concept_prems orelse
        forall (has_values ([], [])) concept_prems andalso exists (has_structure []) bound
      end)
  end;


(* copies that are too general *)

(*The patterns that are declared as too general.  Each is kept beta-eta-contracted, its variables
  numbered in the order in which they occur and named by what they ask for (asks), so that
  patterns that differ in the names of variables only are one*)
structure Too_General = Theory_Data
(
  type T = term list;
  val empty = [];
  val merge = Library.merge (op aconv);
);

(*what a variable of a pattern asks for, by its name: ?var_X a variable of a concept premise,
  ?bare_var_X one that is bare, see too_general; any other nothing*)
val variableN = "var_";
val bare_variableN = "bare_var_";
fun asks x = find_first (fn prefix => String.isPrefix prefix x) [variableN, bare_variableN];

fun stored_pattern pattern =
  let
    val pattern' = Envir.beta_eta_contract pattern;
    val names = rev (Term.add_vars pattern' []) |> map (the_default "x" o asks o #1 o #1);
  in
    Concept_Reasoner.canonical pattern'
    |> Term.map_aterms (fn Var ((_, i), T) => Var ((nth names i, i), T) | t => t)
  end;

(*a pattern added or deleted, in the theory alone (Concept_Reasoner.on_theory_as).  pos: where
  the attribute stands*)
val _ =
  let
    fun add pattern = Too_General.map (insert (op aconv) (stored_pattern pattern));
    (*as "simp del" does, it says so where it takes nothing out*)
    fun delete pos pattern thy =
      let
        val stored = stored_pattern pattern;
        val found = member (op aconv) (Too_General.get thy) stored;
      in
        thy
        |> found ? Too_General.map (remove (op aconv) stored)
        |> Concept_Reasoner.note_deletion_as "concept_import_too_general pattern" pos
            (stored, fn thy => Syntax.string_of_term_global thy (Term.show_dummy_patterns pattern))
            {found = found}
      end;
  in
    Concept_Reasoner.setup_attribute \<^binding>\<open>concept_import_too_general\<close>
      (fn pos =>
        Scan.lift (Args.del >> K true || Scan.option Args.add >> K false) --
          Args.term_pattern >> (fn (deleted, pattern) =>
            Thm.declaration_attribute (fn _ =>
              Concept_Reasoner.on_theory_as "concept_import_too_general pattern"
                {deleted = deleted} pos ((if deleted then delete pos else add) pattern))))
      "The concept system copies the rules of a concept to its instances and to the components \
      \whose type is that concept, and rewrites them into the terms used there; a transparent \
      \component is replaced by its value. This rewriting can make a rule too general. For \
      \example, the copy \"group (subgroup ?G ?H) \<Longrightarrow> ?x \<in> ?H \<Longrightarrow> \
      \?y \<in> ?H \<Longrightarrow> ?x * ?y \<in> ?H\", declared as a simp rule, makes simp try \
      \to prove \"group (subgroup G H)\" at every goal of the form \"x * y \<in> H\". This \
      \attribute declares a term pattern: a copy that the pattern matches counts as too general, \
      \and its declarations (simp, intro, \<dots>) are not applied to it at once: they are kept \
      \as a template and applied to the instance of the copy once a concrete concept fact \
      \(e.g. \"group (subgroup G H)\") is provided. Example: \
      \declare [[concept_import_too_general \"_ \<in> ?var_X\"]]. In a pattern, a variable named \
      \?var_\<dots> matches only a schematic variable of the copy that occurs in one of its \
      \concept premises (?H above). A variable named ?bare_var_\<dots> matches such a variable \
      \only if all its occurrences in the matched part of the rule are at positions that \
      \declared patterns mark in this way; so it does not match ?H in \
      \\"rep (subgroup ?G ?H) ?x \<in> ?H\". The system itself declares \"_ \<in> ?bare_var_X\""
  end;

(*the variables of the concept premises among prems, but those of left_out, by name: a copy, the
  rules that a tool makes of it and the note for the host differ in the indexes of their
  variables*)
fun variables_but left_out thy prems =
  fold Term.add_vars (filter (Concept_Reasoner.is_concept_premise thy) prems) []
  |> filter_out (fn ((x, _), _) => member (op =) left_out x);

(*The direction check: whether the tool would try the copy wherever it tries a rule that it has,
  and ask there for a concept fact about a value that nobody wrote.  So where a rule that the tool
  makes of the copy is an instance of no rule that it makes of the theorem general, and one of
  these, as it is or with its structure term ?S on a structure of which the copy speaks, is an
  instance of it by a match that puts a term that is no variable for a variable of the copy's
  concept premises: ?H := carrier ?S for ?x \<cdot>\<^bsub>?S\<^esub> ?y \<in> ?H at the subgroups of ?S.
  What a match binds is compared together*)
fun more_general ctxt ({rules, ...}: handler) left_out general copy =
  let
    val thy = Proof_Context.theory_of ctxt;
    val together = Logic.mk_conjunction_list o map Logic.mk_term o #bound;
    fun bound_of ctxt th = map together (rules ctxt th);
    val plain = Lazy.lazy (fn () => bound_of ctxt general);
    val marked = Lazy.lazy (fn () => #1 (marked_parts bound_of ctxt general));
    fun match p = try (Pattern.match thy p) (Vartab.empty, Vartab.empty);
    fun widens vars t g =
      (case match (t, g) of
        SOME (_, tenv) =>
          vars |> exists (fn (xi, _) =>
            (case Vartab.lookup tenv xi of
              SOME (_, u) => not (is_Var (Envir.beta_eta_contract u))
            | NONE => false))
      | NONE => false);
    (*a rule that the tool has, its variables apart from those of t: as it is, or with ?S on a
      structure in t; a subterm with a loose bound variable matches no variable*)
    fun widens_placed vars t g =
      let val g' = Logic.incr_indexes ([], maxidx_of_term t + 1) g in
        widens vars t g' orelse
        Term.add_vars g' [] |> exists (fn v as ((x, _), _) =>
          x = structure_marker andalso
          t |> Term.exists_subterm (fn u =>
            (case match (Var v, u) of
              SOME env => widens vars t (Envir.subst_term env g')
            | NONE => false)))
      end;
  in
    rules ctxt copy |> exists (fn rule as {prems, ...} =>
      let
        val vars = variables_but left_out thy prems;
        val t = together rule;
      in
        not (null vars) andalso
        not (exists (fn g => Pattern.matches thy (g, t)) (Lazy.force plain)) andalso
        exists (widens_placed vars t) (Lazy.force marked)
      end)
  end;

(*where a variable stands in what a match binds: at the place of a variable of a declared pattern
  that asks for something; as the head or an argument of an application of a variable that is no
  higher-order pattern, which fits any application; elsewhere*)
datatype place_in_match = Named | Applied | Elsewhere;

(*The pattern test: whether a rule that the tool makes of the copy is too general by what a match
  of it binds, read alone.  Only the variables of its concept premises count, those of left_out
  not.  A declared pattern fits a subterm where each of its variables that asks for something gets
  such a variable; a variable is bare that stands nowhere elsewhere (place_in_match).  The rule is
  too general where a pattern fits and what asks for a bare variable gets one, or where a bare
  variable that counts is Applied.  Bound variables are read as fixed ones*)
fun too_general ctxt ({rules, ...}: handler) left_out copy =
  let
    val thy = Proof_Context.theory_of ctxt;
    val patterns = Too_General.get thy;
    fun judge {prems, bound} =
      let
        val vars = map Var (variables_but left_out thy prems);
        (*a pattern that fits t, with what its variables that ask for something get*)
        fun fit t pattern =
          (case try (Pattern.match thy (pattern, t)) (Vartab.empty, Vartab.empty) of
            SOME (_, tenv) =>
              let
                val got =
                  Vartab.dest tenv |> map_filter (fn ((x, _), (_, u)) =>
                    asks x |> Option.map (rpair (Envir.beta_eta_contract u)));
              in if forall (member (op =) vars o #2) got then SOME (pattern, got) else NONE end
          | NONE => NONE);
        (*the part of a pattern that stands at t, where part stands at the eta-expansion of t*)
        fun at (Abs _) part = part
          | at t (Abs (_, _, body)) = (case at t body of part $ _ => part | part => part)
          | at _ part = part;
        (*bounds: the bound variables around t, as free ones; applied: t is the head of an
          application as above, or a variable that is its argument; around: the parts that stand
          at t of the patterns that fit a term around it*)
        fun walk bounds applied around t (fits, places) =
          let
            val here = map_filter (fit t) patterns;
            val parts = map (at t) (map #1 here @ around);
            val fits' = map #2 here @ fits;
          in
            (case t of
              Var _ =>
                let
                  val named = exists (fn Var ((x, _), _) => is_some (asks x) | _ => false) parts;
                  val place = if applied then Applied else if named then Named else Elsewhere;
                in (fits', (t, place) :: places) end
            | f $ u =>
                let
                  val applied' =
                    applied orelse
                    member (op =) vars (head_of t) andalso
                      not (Pattern.pattern (fold Term.lambda bounds t));
                in
                  (fits', places)
                  |> walk bounds applied' (map_filter (fn p $ _ => SOME p | _ => NONE) parts) f
                  |> walk bounds (applied' andalso is_Var u)
                      (map_filter (fn _ $ p => SOME p | _ => NONE) parts) u
                end
            | Abs (x, T, body) =>
                let val (v, body') = Term.dest_abs_global (Abs (Name.internal x, T, body)) in
                  walk (Free v :: bounds) false
                    (map_filter (fn Abs (_, _, p) => SOME p | _ => NONE) parts) body'
                    (fits', places)
                end
            | _ => (fits', places))
          end;
        val (fits, places) = fold (walk [] false [] o Envir.beta_eta_contract) bound ([], []);
        fun bare v = not (member (op =) places (v, Elsewhere));
      in
        exists (forall (fn (prefix, v) => prefix <> bare_variableN orelse bare v)) fits orelse
        exists (fn (v, place) => place = Applied andalso member (op =) vars v andalso bare v)
          places
      end;
  in exists judge (rules ctxt copy) end;

(*Whether an addition is withheld from a copy because it is too general, by one of the two tests
  (5 of CONCEPT_DESIGN_E_IMPORT.md).  generals: the theorems of which the tool has the rules.
  left_out: names of variables that do not count, so that the answer is for the copy once terms
  that are no variables are put for them.  Asked of a rule or a copy for a handler that names no
  rules, the answer is no*)
fun withheld ctxt handler left_out generals copy =
  too_general ctxt handler left_out copy orelse
  exists (fn general => more_general ctxt handler left_out general copy) generals;

(*The trigger premise with which a copy becomes a template rule for a declaration that is withheld
  from it, by its number: the first concept premise that, with its variables left out, ends the
  withholding, and beside whose variables a match gives a value to every other one of the concept
  premises.  Where the declaration is withheld whatever is left out, by a pattern without a
  variable that asks for something, the first with every variable of the concept premises.  NONE:
  no premise is such (9.1 of CONCEPT_E_DIRECTION_PLAN.md)*)
fun trigger_premise ctxt (handler as {rules, ...}: handler) generals copy =
  let
    val thy = Proof_Context.theory_of ctxt;
    val concept_prems =
      map_index I (Thm.prems_of copy) |> filter (Concept_Reasoner.is_concept_premise thy o #2);
    fun names prem =
      (map (#1 o #1) (Term.add_vars prem []), map (#1 o #1) (Term.add_tvars prem []));
    val all = maps (#1 o names o #2) concept_prems;
    fun withheld_without xs = withheld ctxt handler xs generals copy;
    (*a premise with every variable ends each withholding that can be ended: the two tests are
      asked only of another one, or where a type has no value*)
    fun is_trigger (left_out as (xs, _)) =
      let
        (*a premise of the rule's own gives no value here: the fact handed over is to fix
          what that premise would take from a fact at hand at every goal*)
        val given =
          rules ctxt copy |> forall (fn {prems, bound} =>
            filter (Concept_Reasoner.is_concept_premise thy) prems
            |> forall (fn prem => has_values left_out (prem, bound)));
      in
        if subset (op =) (all, xs) then given orelse withheld_without xs
        else given andalso not (withheld_without xs)
      end;
  in
    find_first (is_trigger o names o #2) concept_prems |> Option.map (fn (i, _) => i + 1)
  end;


(* the handlers *)

(*The tag of a copy that an import binds by a name or declares, so that a search can leave it
  out; a copy that a site holds, and one that of_concept or xOF makes, has none*)
val importedN = "concept_imported";
val mark_imported = Thm.tag_rule (importedN, "");
fun is_imported th = Properties.defined (Thm.get_tags th) importedN;

(*not declared though changed: a rewrite rule with the same sides*)
fun sound_rewrite_rules ctxt copy =
  rewrite_rules ctxt copy |> forall (fn {lhs, rhs, ...} => not (lhs aconv rhs));

(*not declared though changed: a rule that hands the goal back*)
fun no_premise_is_conclusion copy =
  not (exists (fn prem => prem aconv Thm.concl_of copy) (Thm.prems_of copy));

(*the propositions by which a tool knows a rule, compared as the tool compares them: that of
  the rule; those of the rewrite rules that the simplifier makes of it*)
fun as_stated (_: Proof.context) th = [Thm.full_prop_of th];
fun as_rewritten ctxt th =
  map Thm.full_prop_of (#1 (Raw_Simplifier.mksimps_context th ctxt));

(*an addition that declare declares on a copy where needed_by_part part and needed say so;
  addition: by the attribute itself*)
fun addition_by tools declare pruned_on_hold at_own part rules matches_own_premise known_by needed
    : handler =
  {needed = fn ctxt => fn arg =>
    not (is_deletion (#source arg)) andalso needed_by_part part ctxt arg andalso needed ctxt arg,
   declare = declare, gathered = false, part = part, rules = rules,
   matches_own_premise = matches_own_premise,
   known_by = known_by, tools = tools, at_own = at_own, at_sites = true,
   deletion_where_added = false, pruned_on_hold = pruned_on_hold};

fun addition tools = addition_by tools apply_attribute;

(*whether the simplifier makes of th a rewrite rule with an extra variable on its right side: one
  that its left side lacks and premises of the rule's own have, without which the simplifier
  keeps no such rule (mk_rrule of raw_simplifier.ML); of a variable of a concept premise
  shows_structure asks*)
fun extra_on_right ctxt th =
  let val own = filter_out (Concept_Reasoner.is_concept_premise (Proof_Context.theory_of ctxt)) in
    rewrite_rules ctxt th |> exists (fn {prems, rhs, bound, ...} =>
      let
        fun given ts =
          subset (op =) (Term.add_vars rhs [], fold Term.add_vars ts []) andalso
          subset (op =) (Term.add_tvars rhs [], fold Term.add_tvars ts []);
      in not (given bound) andalso given (bound @ own prems) end)
  end;

(*not declared though changed: also a copy with such a variable where the rule as it was written
  has none: the rewriting has taken it out of the left side, and the copy would rewrite to a
  term that no match gives*)
fun simp_needed ctxt ({original, copy, ...}: judged) =
  sound_rewrite_rules ctxt copy andalso
  (not (extra_on_right ctxt copy) orelse extra_on_right ctxt original);

(*matches_own_premise of simp and iff: the left side of a rewrite rule that the simplifier makes
  of th matches a subterm of a premise of the rule's own, where the variables of the rule and
  bound variables stand fixed.  So ?x \<in> U ?S in ?x \<in> U (units ?S) \<Longrightarrow> ?x \<in> U ?S, which
  the simplifier would follow up the unit groups to simp_depth_limit*)
fun left_side_matches_own_premise ctxt th =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun has_match lhs t =
      Pattern.matches thy (lhs, t) orelse
      (case t of
        f $ u => has_match lhs f orelse has_match lhs u
      | Abs (x, T, body) =>
          has_match lhs (#2 (Term.dest_abs_global (Abs (Name.internal x, T, body))))
      | _ => false);
  in
    rewrite_rules ctxt th |> exists (fn {prems, lhs, ...} =>
      let val lhs' = Logic.incr_indexes ([], fold Term.maxidx_term prems ~1 + 1) lhs
      in exists (has_match lhs') (filter_out (Concept_Reasoner.is_concept_premise thy) prems) end)
  end;

(*matches_own_premise of intro: the conclusion of th, no variable alone, matches the conclusion
  of a premise of th's own, where the variables of th and the parameters of the premise stand
  fixed*)
fun conclusion_matches_own_premise ctxt th =
  let
    val thy = Proof_Context.theory_of ctxt;
    val concl = Logic.incr_indexes ([], Thm.maxidx_of th + 1) (Thm.concl_of th);
  in
    not (is_Var_concl th) andalso
    map_index I (Thm.prems_of th) |> exists (fn (i, prem) =>
      not (Concept_Reasoner.is_concept_premise thy prem) andalso
      Pattern.matches thy (concl, Logic.concl_of_goal (Thm.prop_of th) (i + 1)))
  end;

(*at the concept's own structure variable none: there the simpset has the rule in the writing
  that simp gives (5.3, "the block imports into its own structure variable")*)
val simp_handler =
  addition ["simp"] false Nothing left_sides rewrites left_side_matches_own_premise as_rewritten
    simp_needed;

(*for a tool that uses a theorem as it is and matches its part*)
fun as_it_is part ctxt th = [{prems = Thm.prems_of th, bound = part ctxt th}];

(*the part by which the classical tools match the rules that iff makes of a theorem: the left
  side of an equivalence, A of ~ A, else the conclusion (Clasimp.iff_classical)*)
fun iff_left (_: Proof.context) th =
  (case Thm.concl_of th of
    \<^Const_>\<open>Trueprop for \<^Const_>\<open>HOL.eq \<^Type>\<open>bool\<close> for P _\<close>\<close> => [P]
  | \<^Const_>\<open>Trueprop for \<^Const_>\<open>Not for A\<close>\<close> => [A]
  | concl => [concl]);

(*what iff declares at the concept's own structure variable: its classical half, read from the
  arguments of the declaration, a deletion among them*)
val iff_classical_handler : handler =
  {needed = fn ctxt => fn arg =>
    not (is_deletion (#source arg)) andalso needed_by_part iff_left ctxt arg,
   declare =
    fold (fn {copy, source, ...} =>
      Thm.attribute_declaration (Attrib.attribute_syntax Clasimp.iff_classical source) copy),
   gathered = false, part = iff_left, rules = as_it_is iff_left,
   matches_own_premise = K (K false), known_by = as_stated,
   tools = ["rule"], at_own = Itself,
   at_sites = true, deletion_where_added = false, pruned_on_hold = false};

(*iff del removes the rule from the claset and from the simpset*)
val iff_handler =
  addition ["simp", "rule"] false (Another iff_classical_handler) left_sides rewrites
    left_side_matches_own_premise (fn ctxt => fn th => as_stated ctxt th @ as_rewritten ctxt th)
    simp_needed;

val intro_handler =
  addition ["rule"] true Itself matching_position (as_it_is matching_position)
    conclusion_matches_own_premise as_stated
    (fn _ => fn arg => no_premise_is_conclusion (#copy arg));

(*elim, dest: no matches_own_premise, as what they match is itself a premise*)
val elim_handler =
  addition ["rule"] true Itself matching_position (as_it_is matching_position) (K (K false))
    as_stated (fn _ => fn arg => Thm.nprems_of (#copy arg) > 0);

val dest_handler =
  addition ["rule"] true Itself first_premise (as_it_is first_premise) (K (K false)) as_stated
    (fn _ => fn arg => Thm.nprems_of (#copy arg) > 0 andalso no_premise_is_conclusion (#copy arg));

(*Whether a rule of Calculation in the context gives the conclusion of the copy from its part
  and has no other premise, under one-way matching.  Declared, such a copy would come before
  that rule, asking for its other premises, or give symmetric a second result.  A rule of the
  copy's own proposition does not count: the tool replaces it (Item_Net.update)*)
fun covered rules part ctxt copy =
  let
    val matched = part ctxt copy;
    val stated = Logic.list_implies (matched, Thm.concl_of copy);
  in
    rules ctxt |> exists (fn rule =>
      Thm.nprems_of rule = length matched andalso
      Pattern.matches (Proof_Context.theory_of ctxt) (Thm.prop_of rule, stated) andalso
      not (Thm.eq_thm_prop (rule, copy)))
  end;

(*the tools of Calculation: an addition adds nothing where the context covers the copy, also
  where the note is marked; tested where it is applied, so that a later copy is tested against
  the earlier ones*)
fun calculation_handler tool rules part =
  addition_by [tool]
    (fold (fn declaration as {copy, source, ...} => fn context =>
      if not (is_deletion source) andalso covered rules part (Context.proof_of context) copy
      then context else apply_attribute [declaration] context))
    false Itself part (as_it_is part) (K (K false)) as_stated (fn _ => fn arg =>
      no_premise_is_conclusion (#copy arg));

val trans_handler = calculation_handler "trans" Calculation.get_trans_rules first_two_premises;
val sym_handler = calculation_handler "sym" Calculation.get_sym_rules first_premise;

(*"rule del" only*)
val none_handler : handler =
  {needed = K (K false), declare = apply_attribute, gathered = false,
   part = K (K []), rules = K (K []), matches_own_premise = K (K false), known_by = as_stated,
   tools = ["rule"], at_own = Itself, at_sites = true,
   deletion_where_added = false, pruned_on_hold = false};

(*the relation of a theorem shaped as an extended cong rule, registered or not: it is read as
  [cong "R"] reads it (4.4 of CONCEPT_DESIGN_E_IMPORT.md); NONE: by the registered relations*)
fun written_relation ctxt th =
  (case Simplifier.rule_kind ctxt th of
    Simplifier.Extended_Rule (R, _) => SOME R
  | _ => NONE);

(*an extended cong rule, none for another theorem: a match binds its relation and its left side*)
fun cong_rules ctxt th =
  (case Simplifier.read_cong ctxt (written_relation ctxt th) th of
    Simplifier.Extended {thm, concl, lhs, ...} =>
      [{prems = Thm.prems_of thm, bound = [concl, lhs]}]
  | _ => []);

fun cong_left ctxt th = map (List.last o #bound) (cong_rules ctxt th);

(*An extended cong rule is imported where its copy is one too, and the general rule does not do
  at the left side of the copy what the copy does, or does it only on a structure where its
  concept does not hold.  So a plain cong rule never is, nor a theorem that registers a
  relation.  Each rule is read, declared and deleted by the relation of its shape, and the two
  are compared under the general rule's: a copy of a rule whose relation is not registered yet
  is kept, to act once it is*)
val cong_handler : handler =
  {needed = fn ctxt => fn arg =>
    not (is_deletion (#source arg)) andalso not (null (cong_left ctxt (#copy arg))) andalso
    (not
      (Simplifier.covers_extended_cong ctxt (written_relation ctxt (#general arg))
        (#general arg) (#copy arg)) orelse
      on_other_structure cong_left ctxt arg),
   declare =
    fold (fn {copy, source, ...} => fn context =>
      let val R = written_relation (Context.proof_of context) copy in
        if is_deletion source then Simplifier.del_extended_cong R copy context
        else the_default context (Simplifier.add_extended_cong R copy context)
      end),
   gathered = false, part = cong_left, rules = cong_rules, matches_own_premise = K (K false),
   known_by = as_stated, tools = ["cong"], at_own = Itself,
   at_sites = true, deletion_where_added = false, pruned_on_hold = false};

(*At sites only a note marked concept_export gets its concept_intro: deeper combinations
  than the completion of the intro table gives are made on request only.  In use_concept
  the handler judges on the form of the conclusion.  No rules for shows_structure*)
val concept_intro_handler : handler =
  {needed = fn ctxt => fn arg =>
    not (is_deletion (#source arg)) andalso needed_by_part conclusion_form ctxt arg,
   declare = fn declarations => fn context =>
    let
      val (deletions, additions) = List.partition (is_deletion o #source) declarations;
      (*without the name hint of the rule, which the attribute would record as the name of the
        copy*)
      fun unnamed ({copy, source, through_body}: declaration) =
        {copy = Thm.untag_rule Markup.nameN copy, source = source, through_body = through_body};
      fun safety source =
        if exists (fn tok => Token.content_of tok = "!") (Token.args_of_src source)
        then Concept_Reasoner.Safe_By_User else Concept_Reasoner.Unsafe;
      val put =
        (case context of
          Context.Theory _ =>
            Context.mapping
              (Concept_Reasoner.add_system_entries (Position.thread_data ())
                (map unnamed additions |> map (fn {copy, source, through_body} =>
                  {rule = copy, safety = safety source, through_body = through_body}))) I
        (*a level of an open block reads the part of the theory of the intro table*)
        | Context.Proof _ =>
            if Concept_Reasoner.on_level context then I
            else apply_attribute (map unnamed additions));
    in context |> not (null additions) ? put |> apply_attribute deletions end,
   gathered = true, part = conclusion_form, rules = K (K []), matches_own_premise = K (K false),
   known_by = fn _ => fn th => [Concept_Reasoner.rule_prop th], tools = ["concept_intro"],
   at_own = Nothing,
   at_sites = false, deletion_where_added = true, pruned_on_hold = false};

val _ =
  Theory.setup (Context.theory_map
    (add_handler "simp" simp_handler #>
     add_handler "iff" iff_handler #>
     add_handler "intro" intro_handler #>
     add_handler "elim" elim_handler #>
     add_handler "dest" dest_handler #>
     add_handler "trans" trans_handler #>
     add_handler "sym" sym_handler #>
     add_handler "rule" none_handler #>
     add_handler "cong" cong_handler #>
     add_handler "concept_intro" concept_intro_handler));


(* concept_import_simp *)

(*a rule added to the selector Simpset, or deleted from it, the fixed rules and the equations of
  the instances included (6.6), in the theory (Concept_Reasoner.on_theory), where the intro
  table follows an addition (Concept_Reasoner.add_selector_rule), and on a level of a block, that
  level's selector Simpset alone (33.6 of the reasoning design).  pos: where the attribute
  stands*)
val _ =
  Concept_Reasoner.setup_attribute \<^binding>\<open>concept_import_simp\<close>
    (fn pos =>
      let
        fun change deleted in_simpset in_theory =
          Thm.declaration_attribute (fn th => fn context =>
            if Concept_Reasoner.on_level context andalso not (Concept_Reasoner.speaks context)
            then Concept_Type.map_selector_simpset (in_simpset th) context
            else
              Concept_Reasoner.on_theory {kind = "concept_import_simp", deleted = deleted} pos
                (in_theory th) context)
      in
        Attrib.add_del
          (change false Simplifier.add_simp (Concept_Reasoner.add_selector_rule pos))
          (change true Simplifier.del_simp Concept_Reasoner.delete_selector_rule)
      end)
    "declaring a rule that rewrites a statement once the values of an instance are put into it";



(** the copy of a rule at a site **)

(*the concepts on the lookup chain of D, each with its structure term, t under views of major
  parents, and the steps to it; the root first*)
fun group_terms thy (D, t) =
  let val below = Concept_Type.below_major_views thy t in
    Concept_Package.along_parent_edges
      (fn u => Concept_Type.below_major_views thy u aconv below) thy (D, t)
    |> rev
  end;

(*the propositions that hold where props do without a search: each, and what a concept fact
  among them gives along its lookup chain*)
fun given_by thy props =
  props |> maps (fn prop =>
    prop ::
      (case dest_fact thy prop of
        SOME fact =>
          group_terms thy fact
          |> map (fn (A, u, _) => HOLogic.mk_Trueprop (Concept_Type.holds A u))
      | NONE => []));

(*theorems taken apart into a context plainly (no safe intro rules, no notation, no masks),
  at a kind of call of the reasoner (Concept_Reasoner.site)*)
val taking_apart =
  Concept_Reasoner.destruct_assms {safe_intro = false, notation = false, masked_entries = false};

(*Whether a concept fact holds at a place without a condition (5.3, "the criterion"), where
  props hold: it is among what they give without a search, up to the names of variables, or a
  search without conditions finds it in context, closed as Concept_Fact.bounded_simplifier
  closes.  A goal is searched once*)
fun holds_at thy (props: term list lazy) (context: Proof.context lazy) : term -> bool =
  let
    val canonical = Concept_Reasoner.canonical;
    val known = Lazy.lazy (fn () => map canonical (given_by thy (Lazy.force props)));
    val search = Termtab.term_cache (fn goal =>
      let val {context = ctxt, fix, ...} = Concept_Type.fix_schematics (Lazy.force context) [goal]
      in
        is_some
          (Concept_Search.search_unconditional (Concept_Fact.bounded_simplifier ctxt) ctxt
            (fix goal))
      end);
  in fn goal => member (op aconv) (Lazy.force known) (canonical goal) orelse search goal end;

(*of a copy made in a proof at the concept fact fact, which fills the general form: neither
  trivial nor empty, and changed, where a concept fact holds that fact gives or that a search
  without conditions finds in the context*)
fun says_something_new ctxt {general, copy, fact} =
  let val thy = Proof_Context.theory_of ctxt in
    not (is_trivial_or_empty copy) andalso
      is_changed thy
        {general = Thm.prop_of general, copy = Thm.prop_of copy,
         holds = holds_at thy (Lazy.value [Thm.concl_of fact]) (Lazy.value ctxt)}
  end;

(*What gives the concept fact of a site, or the concept fact that of_concept is given.
  theorem: prems ==> D t; a site has at most one premise, q.  view: the premise is that of the
  host, which is what is taken apart; ambient: see prepared*)
type place = {theorem: thm, view: bool, ambient: term option};

fun place_of_site ({theorem, kind, ...}: site) : place =
  {theorem = theorem, view = (case kind of View _ => true | _ => false),
   ambient = (case kind of Body (_, prem) => SOME prem | _ => NONE)};

(*A place as a call has prepared it, from the theory alone, where the schematic variables of
  the theorem are fixed and its premises assumed.  fact: D t there; discharge: the premises come
  back in front; in_front: the number of these premises; thaw, thaw_above: see
  Concept_Type.fixing; ambient: at an instance in a concept, the premise of the concept*)
type prepared =
 {concept: string, term: term, fact: thm, in_front: int, discharge: thm -> thm,
  thaw: term -> term, thaw_above: int -> (term -> term) * (thm -> thm), ambient: cterm option};

(*The place with the contexts in which copies are made (4.1 of the plan of the copy reuse).
  apart: the concept fact, at a view that of the host, is taken apart with the premises that
  are concept facts, so that what they give is in the intro table, and the other premises are
  premises of the rewriting; whole: neither.  holds: whether a concept fact holds there, in
  the variables of the place fixed: at a site from the theory, as in apart, with the premises
  in force and at an instance in a concept the premise of the concept taken apart; in a proof
  in its context (proof_parts)*)
type parts =
 {prepared: prepared, whole: Proof.context, apart: Proof.context lazy, holds: term -> bool};

(*declared: theorems besides that of the place, as a rule given in a proof*)
fun prepare_parts thy declared ({theorem, view, ambient}: place) : parts =
  let
    val theorem = Thm.transfer thy theorem;
    (*the fact that of_concept or use_concept gives, and a rule given in a proof, may have
      hypotheses: their free variables are declared, so that no variable of the fact or of a
      rule is fixed by the name of one*)
    val ctxt0 =
      Proof_Context.init_global thy |> fold Variable.declare_thm (theorem :: declared);
    val {context = ctxt1, fix, freeze, thaw, thaw_above, ...} =
      Concept_Type.fix_schematics ctxt0 [Thm.prop_of theorem];
    val theorem' = freeze theorem;
    val ambient' = Option.map fix ambient;
    val (D, t) =
      (case dest_fact thy (Thm.concl_of theorem') of
        SOME fact => fact
      | NONE => raise THM ("No concept fact to import at", 0, [theorem]));
    val cprems = Thm.cprems_of theorem';
    val (prems, ctxt2) = fold_map Thm.assume_hyps cprems ctxt1;
    val assumed = cprems ~~ prems;
    val fact = Drule.implies_elim_list theorem' prems;
    val base = Concept_Type.base_name thy;
    (*concept t itself is among what the fact gives*)
    val (concept_prems, other_prems) =
      map #2 assumed |> List.partition (fn th =>
        (case dest_fact thy (Thm.prop_of th) of
          SOME (C, u) => not (C = base andalso u aconv t)
        | NONE => false))
      ||> filter_out (is_some o dest_fact thy o Thm.prop_of);
    fun apart () =
      ctxt2
      |> taking_apart Concept_Reasoner.Theory_Level
          (if view then map #2 assumed else fact :: concept_prems)
      |> not (view orelse null other_prems) ? Simplifier.add_prems other_prems;
    val discharge = Drule.implies_intr_list (map #1 assumed);
    val prepared =
      {concept = D, term = t, fact = fact, in_front = length assumed, discharge = discharge,
       thaw = thaw, thaw_above = thaw_above,
       ambient = Option.map (Thm.cterm_of ctxt1) ambient'};
    val apart = Lazy.lazy apart;
    val holds =
      holds_at thy
        (Lazy.value (Thm.prop_of fact :: map (Thm.term_of o #1) assumed @ the_list ambient'))
        (Lazy.lazy (fn () =>
          let
            val ctxt' = Lazy.force apart;
            val (concept_prem, ctxt) =
              fold_map (Thm.assume_hyps o Thm.cterm_of ctxt') (the_list ambient') ctxt';
          in
            ctxt
            |> taking_apart Concept_Reasoner.Host_Premise concept_prem
            |> Concept_Search.with_premises (map #2 assumed @ concept_prem)
          end));
  in {prepared = prepared, whole = ctxt2, apart = apart, holds = holds} end;

(*The groups of a site, the root first: each concept on the lookup chain of D with its
  structure term, t under views of major parents, and its fact there*)
fun groups thy ({concept = D, term = t, fact, ...}: prepared) =
  group_terms thy (D, t) |> map (fn (A, u, steps) =>
    (A, u, Lazy.lazy (fn () => Concept_Package.by_steps thy steps fact)));

(*A filled rule that is an extended cong rule, with a premise a = ?X by which an argument a
  that the place has filled may change (the structure of the rule, its subscript): ?X becomes
  a with the variables of the place in it renamed, and the premise becomes an equation of each
  of them with its new name.  The rewriting then takes both sides of the conclusion alike, and
  the new names keep the subscript from being frozen (5.3, the subscript premise).  The rule,
  with the equations as (variable of the place, new variable), made when forced; none where
  there is no such premise*)
fun subscript_premises ctxt thaw th =
  let
    (*a = ?x, a without a variable of the rule*)
    fun equation (\<^Const_>\<open>Trueprop for \<^Const_>\<open>HOL.eq _ for a \<open>Var x\<close>\<close>\<close>) =
          if Term.exists_subterm is_Var a then NONE else SOME (a, x)
      | equation _ = NONE;
    (*premise k: a = ?x made a = a'' from equations of the variables of a*)
    fun renamed (k, (a, x)) (th, eqs) =
      let
        val frees = Term.add_frees a [];
        val idx = Thm.maxidx_of th + 1;
        (*the names that the place gives the variables, primed; free while the equation is
          proved*)
        val names =
          Name.variant_list (Term.add_free_names (Thm.prop_of th) [])
            (map (fn v => Term.term_name (thaw (Free v)) ^ "'") frees);
        val pairs = frees ~~ map2 (fn n => fn (_, T) => ((n, idx), T)) names frees;
        val a'' = Term.subst_free (map (fn (v, y) => (Free v, Var y)) pairs) a;
        val hyps =
          map2 (fn v => fn n => HOLogic.mk_Trueprop (HOLogic.mk_eq (Free v, Free (n, #2 v))))
            frees names
          |> map (Thm.cterm_of ctxt);
        val eq =
          fold (fn h => fn th' => Thm.combination th' (Thm.assume h RS @{thm eq_reflection}))
            hyps (Thm.reflexive (Thm.cterm_of ctxt (fold_rev (Term.lambda o Free) frees a)))
          |> Conv.fconv_rule (Thm.beta_conversion true)
          |> (fn th' => th' RS @{thm meta_eq_to_obj_eq})
          |> fold_rev Thm.implies_intr hyps
          |> Thm.adjust_maxidx_thm ~1
          |> Thm.generalize (Names.empty, Names.make_set names) idx;
        (*instantiated first, so that the resolution keeps the new variables at idx*)
        val th' = Thm.instantiate (TVars.empty, Vars.make [(x, Thm.cterm_of ctxt a'')]) th;
      in (eq RSN (k + 1, th'), pairs @ eqs) end;
  in
    (case
      map_index I (Thm.prems_of th)
      |> map_filter (fn (k, t) => Option.map (pair k) (equation t)) of
      [] => NONE
    | candidates =>
        (case Simplifier.read_cong ctxt (written_relation ctxt th) th of
          Simplifier.Extended {premises, ...} =>
            (case filter (fn (k, _) => exists (fn {index, ...} => index = k) premises) candidates of
              [] => NONE
            (*from the last, so that the numbers of the premises before stay*)
            | subscripts => SOME (Lazy.lazy (fn () => fold_rev renamed subscripts (th, []))))
        | _ => NONE))
  end;

(*after the rewriting, an equation of subscript_premises is discharged, its new variable being
  the old one: where that occurs nowhere else, or, with all, every equation*)
fun settled {all} eqs th =
  fold (fn (v, y) => fn th =>
    let
      val prems = Thm.prems_of th;
      val own = HOLogic.mk_Trueprop (HOLogic.mk_eq (Free v, Var y));
      fun has t = Term.exists_subterm (fn u => u = Var y) t;
    in
      (case find_index (fn t => t aconv own) prems of
        ~1 => th
      | k =>
          if not all andalso (has (Thm.concl_of th) orelse exists has (nth_drop k prems)) then th
          else @{thm refl} RSN (k + 1, th))
    end) eqs th;

(*the rule with premise i, from 0, in front, its tags kept: a stored count that does not reach it
  grows by one, also from 0 (7.2 of the fact plan): in front it is consumed, as a rule read
  without a count counts it (Rule_Cases.concept_get)*)
fun premise_in_front i rule =
  Drule.rearrange_prems [i] rule
  |> Rule_Cases.save rule
  |> i >= Rule_Cases.get_consumes rule ? Concept_Package.shift_consumes 1;

(*th with the n premises of the place in front and its tags for that: those premises moved behind
  the first m own and the first c concept premises after them, as OF puts a fact's premises, the
  tags kept (a count they store covers them all); then in forward format, which puts the own
  premises among the n in front of the concept premises*)
fun premises_in_place ctxt n (m, c) th =
  let
    val thy = Proof_Context.theory_of ctxt;
    val (concept, own) =
      List.partition (Concept_Reasoner.is_concept_premise thy o #2)
        (drop n (map_index I (Thm.prems_of th)));
  in
    Drule.rearrange_prems (map #1 (take m own @ take c concept)) th
    |> Thm.map_tags (K (Thm.get_tags th))
    |> Rule_Cases.in_forward_format ctxt
  end;

(*The copy of a rule (5.3, "the function"), made in the context ctxt of the place: its first
  concept premise filled by the fact of its group, its own variables fixed, rewritten once by
  the selector Simpset (for a cong rule with a subscript premise, the first form that is still a
  cong rule: see rewritten), True taken out of the inside of each premise and the premises then
  True pruned (6.4, step 3), exported.  The tags of the rule are kept as xOF keeps them, by
  Rule_Attributes.keep_cases on the rule with premise i in front, and so is its name
  hint.  Where the steps of the rewriting do not suffice it leaves the rule as filled.  i: the
  number of the concept premise that is filled, the first for a note.  u: the term on which the
  rule of the concept stands there; for a note made at a site it is given in the variables of
  the note, and goes with the rule as a premise in front, so that it is instantiated as the
  rule is.  terms: the values of the arguments of the declarations of the note (values_of),
  which go with the rule as premises in front in the same way, and are then rewritten in a pass
  of their own, under the premises of the rule as filled (2.3 of the plan of attribute
  arguments).  Where a variable of the place and one of the rule have one name, that of the rule
  keeps it, as in an export of Isabelle (Variable.export); the term and the terms are renamed
  with the copy.  Of a rule with the tag of forward_format the copy has the premises of the place
  where the filled premise stands in the rule in forward format (premises_in_place).  fixed: the
  copy discharged but not exported, the premises of the place in front and its variables still
  fixed.  hosted: what a note of the host has, with the term and the terms in its variables: the
  copy with the premises of the place in front, at an instance in a concept under the premise of
  the concept too.  pruned: the own premises of the rule that the copy has lost, by their
  positions among them.  None where the fact does not fill the premise*)
type made =
 {copy: thm, terms: term list, fixed: unit -> thm, hosted: (thm * term * term list) lazy,
  pruned: int list};

fun make_copy ctxt ({in_front, discharge, thaw, thaw_above, ambient, ...}: prepared)
    i (u, in_note, fact) terms rule : made option =
  let
    val thy = Proof_Context.theory_of ctxt;
    val in_front_of = Thm.implies_intr o Thm.cterm_of ctxt o Logic.mk_term;
    val carried =
      rule
      |> in_note ? in_front_of u
      |> fold_rev in_front_of terms;
    (*the first premise, a term, taken off, and the term as instantiated*)
    fun take_off th =
      let val l = Thm.dest_arg (Thm.cprem_of th 1)
      in (Thm.term_of l, Thm.implies_elim th (Drule.mk_term l)) end;
  in
  Concept_Package.fill_concept_premise ctxt ((if in_note then i + 1 else i) + length terms)
    carried fact
  |> Option.map (fn filled'' =>
    let
      val (terms', filled') = fold_map (K take_off) terms filled'';
      val (u', filled) = if in_note then take_off filled' else (u, filled');
      (*the variables of the place stay fixed; the pass is silent, a loop warning included, and
        hands every concept fact that is a condition to the search (6.4)*)
      val rewrite = Concept_Type.selector_simplify_fixed ctxt;
      (*the pass of the terms: the premises of the rule as filled, then the terms*)
      val rewritten_terms =
        Concept_Type.selector_simplify_terms ctxt (Thm.cprems_of filled) terms';
      val subscripted = subscript_premises ctxt thaw filled;
      fun is_cong th = not (null (cong_left ctxt th));
      (*a rule with a subscript premise: the first form that is an extended cong rule, of the
        rule as filled, its subscript premises made equations (5.3), and those equations
        discharged; else the first.  All carry the same premises of the place, so they are
        judged alike before the export*)
      val rewritten =
        let val first = rewrite filled in
          (case subscripted of
            NONE => first
          | SOME stepped =>
              if is_cong first then first
              else
                let
                  val (th, eqs) = Lazy.force stepped;
                  val th' = rewrite th;
                in
                  map (fn all => settled {all = all} eqs th') [false, true]
                  |> distinct Thm.eq_thm_prop |> find_first is_cong |> the_default first
                end)
        end;
      val (within, true_at) = Concept_Type.prune_true_premises ctxt rewritten;
      (*the premises are those of the rule but premise i, the own ones in the same order (but
        where a subscript premise has become equations)*)
      val own = map (not o Concept_Reasoner.is_concept_premise thy) (Thm.prems_of rewritten);
      val pruned = filter (nth own) true_at |> map (fn k => length (filter I (take k own)));
      (*the rule with premise i in front, as concept_premise_in_front moves it: the copy fills it
        with the premises in front, the pruned ones by TrueI*)
      val rule' = premise_in_front (i - 1) rule;
      fun tagged front =
        Rule_Attributes.keep_cases ctxt rule' ((1, front - 1) :: map (fn k => (k + 2, ~1)) true_at)
        #> Concept_Package.save_hint rule;
      (*of a rule with the tag of forward_format, the premises that the copy keeps in front of the
        filled premise in the rule in forward format: its major premises and the concept premises
        in front of premise i, but the pruned ones*)
      val in_place =
        if Rule_Cases.is_forward_format rule then
          let
            val major = concept_premise thy (Rule_Cases.in_forward_format ctxt rule') - 1;
            val ahead = subtract (op =) true_at (0 upto i - 2);
          in
            premises_in_place ctxt in_front
              (major - length (filter (fn j => j < major) pruned),
               length (filter_out (nth own) ahead))
          end
        else I;
      (*exported, the variables of the place above those of the rule, and then the variables from
        zero, those of the term and of the terms with them; the tags*)
      fun normal front th =
        let
          val vs = u' :: rewritten_terms;
          val (thaw, thaw_thm) = thaw_above (fold Term.maxidx_term vs (Thm.maxidx_of th) + 1);
          val term_of = Thm.term_of o Drule.dest_term;
        in
          (case
            Drule.zero_var_indexes_list
              (thaw_thm th :: map (Drule.mk_term o Thm.cterm_of ctxt o thaw) vs)
           of
            th' :: tm :: tms => (tagged front th', term_of tm, map term_of tms)
          | _ => raise Match)
        end;
      val discharged = discharge within;
      val (in_front_form, landing, terms'') = normal in_front discharged;
    in
      {copy = in_place in_front_form, terms = terms'',
       fixed = fn () => tagged in_front discharged,
       hosted =
        (case ambient of
          NONE => Lazy.value (in_front_form, landing, terms'')
        | SOME prem =>
            Lazy.lazy (fn () => normal (in_front + 1) (Thm.implies_intr prem discharged))),
       pruned = pruned}
    end)
  end;


(* the arguments of the declarations, carried with a copy *)

(*the values that the tokens of sources hold, nested sources included; none of a deletion
  (2.6 of the plan of attribute arguments)*)
fun fold_values add_value =
  let
    fun add tok =
      (case Token.get_value tok of
        SOME (Token.Source source) => fold add source
      | SOME value => add_value value
      | NONE => I);
  in fold (fn source => not (is_deletion source) ? fold add source) end;

(*the terms and types (as TYPE) that sources hold, each once*)
fun values_of sources =
  rev (fold_values
    (fn Token.Term t => insert (op aconv) t
      | Token.Typ T => insert (op aconv) (Logic.mk_type T)
      | _ => I) sources []);

(*the theorems that sources hold, each once*)
fun theorems_of sources =
  rev (fold_values (fn Token.Fact (_, ths) => fold (insert Thm.eq_thm_strict) ths | _ => I)
    sources []);

(*A source as it goes with a copy (2.3, 2.4 of that plan): each term and type replaced by its
  image, each theorem by its copy at the place; a deletion, or a source without such values, as
  it is.  images: the values that values_of gives with their images, made when needed*)
fun carried_source images copy_of source =
  if not (fold_values (fn Token.Term _ => K true | Token.Typ _ => K true
      | Token.Fact _ => K true | _ => I) [source] false)
  then source
  else
    let
      val image = AList.lookup (op aconv) (images ());
      val phi =
        Morphism.morphism "Concept_Import.carried_source"
         {binding = [], fact = [],
          typ = [K (fn T => the_default T (Option.map Logic.dest_type (image (Logic.mk_type T))))],
          term = [K (fn t => the_default t (image t))]};
    in map (Token.map_facts (K (map copy_of)) o Token.transform phi) source end;

(*the forms of a made copy, each with the terms that go with it: at the place, which its
  declarations get; for the host, which the note for the host gets*)
fun at_place ({copy, terms, ...}: made) = (copy, terms);
fun for_host ({hosted, ...}: made) = let val (th, _, terms) = Lazy.force hosted in (th, terms) end;


(* the copies of a call in a proof (4 of the plan of the copy reuse) *)

(*Whether a concept fact holds at a fact in a proof, in the context of the proof: the variables
  of the fact fixed there anew; the fact and its premises taken apart together, in one internal
  call of the reasoner, as Concept_Fact takes apart the premises of a subgoal; the premises in
  force*)
fun proof_holds ctxt ({thaw, ...}: prepared) fact =
  let
    val fixing = Lazy.lazy (fn () => Concept_Type.fix_schematics ctxt [Thm.prop_of fact]);
    fun fix t = #fix (Lazy.force fixing) t;
    val holds =
      holds_at (Proof_Context.theory_of ctxt)
        (Lazy.lazy (fn () => map fix (Thm.concl_of fact :: Thm.prems_of fact)))
        (Lazy.lazy (fn () =>
          let
            val {context = ctxt', freeze, ...} = Lazy.force fixing;
            val fact' = freeze fact;
            val (prems, ctxt'') =
              fold_map (Thm.assume_hyps o Thm.cterm_of ctxt') (Thm.prems_of fact') ctxt';
          in
            ctxt''
            |> taking_apart Concept_Reasoner.Internal_Call
                (Drule.implies_elim_list fact' prems :: prems)
            |> Concept_Search.with_premises prems
          end));
  in holds o fix o thaw end;

(*The place of a fact in a proof: taken apart later where the fact has no premise and no
  schematic variable, else at once: a premise that is no concept fact is a premise of the
  rewriting only where the fact is taken apart, and is used there without a search*)
fun proof_parts ctxt declared fact =
  let
    val {prepared, whole, apart, ...} =
      prepare_parts (Proof_Context.theory_of ctxt) declared
        {theorem = fact, view = false, ambient = NONE};
    (*the maxidx of a theorem only bounds the indexes of its variables*)
    val later = Thm.nprems_of fact = 0 andalso Term.maxidx_of_term (Thm.prop_of fact) < 0;
  in
    (if later then () else ignore (Lazy.force apart);
     {prepared = prepared, whole = whole, apart = apart, holds = proof_holds ctxt prepared fact})
  end;

(*The copy of a rule for a call in a proof, at the concept's own structure variable, and for
  copy_at (3.4 of that plan).  What it makes (see made) needs no context, so that nothing made
  where the counter is leaves the step.  It is made where the fact is not taken apart; where a
  search starts there, the pass of the terms included, whatever the making ends with, it is made
  again where the fact is taken apart, as is every copy after it.  For a fact taken apart later,
  a making without a search is kept because within a making, outside a search, only the mksimps
  handler of the reasoner reads what taking the fact apart writes, and it writes only there (T2,
  4.2 of that plan)*)
fun proof_copy ({prepared, whole, apart, ...}: parts) i arg terms rule : made option =
  let fun made ctxt = make_copy ctxt prepared i arg terms rule in
    if Lazy.is_finished apart then made (Lazy.force apart)
    else
      let
        val counter = Unsynchronized.ref 0;
        val result = Exn.result made (Concept_Search.with_search_counter counter whole);
      in if ! counter = 0 then Exn.release result else made (Lazy.force apart) end
  end;



(** a call **)

(*An inner attribute as a site has judged it: one with a handler, which the handler declares on
  the theorem at hand; a deletion with a handler, with the copies held under the key that it
  reaches, which it is handed where the theorem at hand states the copy; one without a handler,
  applied itself*)
datatype inner_item =
  Declared of handler * Token.src |
  Deleted of handler * Token.src * thm list |
  Applied of Token.src;

(*what a call declares, in the order in which it takes effect: the declarations of a handler,
  one for a handler that is not gathered; or the attribute itself on a copy; or the inner
  attributes of a note on its copy, each on what the one before left (By_Inner).  Each goes with
  the rule of the concept that it imports, which an error names.  named: the note, where what
  its inner attributes leave is bound by the name of its fact.  By_Template: of the copy and its
  trigger premise, the template rules with the lists old are taken back, those with the lists new
  registered*)
datatype step =
  By_Handler of handler * (thm * declaration) list | By_Attribute of thm * declaration |
  By_Inner of
   {rule: thm, copy: thm, through_body: bool, items: inner_item list, named: id option} |
  By_Template of
   {rule: thm, copy: thm, binding: binding, trigger: int, old: Token.src list list,
    new: Token.src list list};

(*what a site does with a declaration of a note: an addition goes to its handler, a deletion
  to its handler on the copy that the site holds, an attribute without a handler is applied
  as it is.  Hold: an addition, also where the note is marked, not declared because the copy
  has lost every premise that its tool matches (matched_pruned), which were True (6.4, step 3),
  where the handler says so (pruned_on_hold): it would be tried on every goal or fact.  A view
  passes no such declaration to the host, as the premises are lost at every instance (5 of
  CONCEPT_DESIGN_E_IMPORT.md).  Unshown: an addition that the
  handler needs, not declared because a match shows no structure.  A host gets it all the same:
  its own instances may have no variable left in those premises.  Stay: an addition that is not
  declared, and that no host gets, a view's neither: the place has its own copy of a rule with
  which the site that made the note compares the rule of the note (has_own_copy).  Withheld: an
  addition that the handler needs, withheld.  stays: also once the structure variable of the host
  has a term; no host gets it then, since a site of the host puts nothing for another variable,
  so a judgement there could only repeat this one or miss it (3.4, 3.5 of
  CONCEPT_DESIGN_E_IMPORT.md); trigger: the trigger premise with which the site registers it as
  that of a template rule*)
datatype action =
  Add | Delete | Attribute | Hold | Unshown | Stay |
  Withheld of {stays: bool, trigger: int option} | Skip;

(*whether no host gets the addition*)
fun stays_here (Withheld {stays, ...}) = stays
  | stays_here action = action = Hold orelse action = Stay;

fun under (segments: (string * bool) list) b =
  fold_rev (fn (qualifier, mandatory) => Binding.qualify mandatory qualifier) segments b;

(*the structure term of a concept fact*)
fun structure_of thy prop = #2 (the (dest_fact thy prop));

(*the structure term of the first premise of a note*)
fun note_structure thy = structure_of thy o Thm.major_prem_of;

(*the term on which the rule of the concept stands for a note made at a site, where the first
  premise of the note is filled on the structure term u, in schematic variables: the landing of
  the note, its structure term s so instantiated, the variables of the note apart from those of u*)
fun landing_on thy (s, landing) u =
  let val apart = Logic.incr_indexes ([], Term.maxidx_of_term u + 1) in
    Envir.subst_term (Pattern.match thy (apart s, u) (Vartab.empty, Vartab.empty)) (apart landing)
  end;

(*the concept of the table of a rule: that of its first premise*)
fun table_concept thy rule = #1 (the (dest_fact thy (Thm.major_prem_of rule)));

(*the table of the note that an identity names, inside a note made of the rule original: that of
  the rule for a rule of the concept, the host of the site for a note made at a site*)
fun source_table thy original (Own _) = table_concept thy original
  | source_table thy _ (Made (name, _)) = the (host_of (#kind (the_site thy name)));

(*The last rule on the way to a note that a site could declare for the tool of h.  The way to a
  note: the rule of the concept that it comes from, then the rules of the notes made of that in
  turn at the sites that its identity names, its own the last.  rule: that of the note;
  compared: see compared_rules.  It is rule where that is the rule of the concept, or shows its
  structure and is not withheld against compared; else it is the first of compared*)
fun last_declarable _ _ [] rule = rule
  | last_declarable ctxt h (compared as general :: _) rule =
      if shows_structure ctxt h rule andalso not (withheld ctxt h [] compared rule)
      then rule else general;

(*The rules with which the site that made a note compares the rule of the note for the tool of
  h: what last_declarable gives for the note that it is made from, and the rule of the concept,
  original; none for a rule of the concept.  The note is given by its identity; the_note: see
  notes_by_id*)
fun compared_rules _ _ _ _ (Own _) = []
  | compared_rules ctxt the_note h original (Made (_, id)) =
      let
        val thy = Proof_Context.theory_of ctxt;
        val rule =
          (case id of
            Own _ => original
          | Made _ => Thm.transfer thy (#rule (the_note (source_table thy original id) id)));
        val general = last_declarable ctxt h (compared_rules ctxt the_note h original id) rule;
      in distinct Thm.eq_thm_prop [general, original] end;

(*What a call does with notes, at a site or at a fact in a proof.  prepared: the place; todo:
  the notes in the order of the tables, the root first, each with its concept, the structure
  term of its group and the fact of the group; concepts: those of the groups, the root first.
  A note gets a copy where it has an addition whose handler declares at the place (at a view,
  any addition with a handler), is marked, or has inner attributes; the copies are all made
  from the theory as it is, then the declarations follow in the order of the notes (5.3, "the
  order of the declarations of a call").  A trivial or empty copy is as none, also where it is
  marked: it gets no declaration and no name, and the host no note.  An addition may be on hold
  (Hold).  A deletion gets no copy: it acts on every copy held under its key, those that this
  call has declared before among them, or, for a handler with deletion_where_added, only where
  the key got its attribute.
  An addition is declared where its handler needs it, it is not withheld (withheld), no rule that
  the tool makes of the copy matches a premise of the copy's own unless one of the rule of the
  concept does (matches_own_premise), and the copy shows its structure (shows_structure).  One
  that is withheld makes the copy a template rule with that attribute (9 of
  CONCEPT_E_DIRECTION_PLAN.md): at the first site on the way of the note that withholds it, where
  a pattern does, or the copy shows its structure, or its handler needs it also beside the rule
  of the concept and the rules that the site of the note compared its rule with; and where the
  copy has a trigger premise (trigger_premise).  All that a site withholds from one copy with one
  trigger premise is the list of one template rule, registered after the notes.
  The inner attributes of a note follow its declarations, the first on the copy, each on what
  the one before left (2 of CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md); one with a handler is
  judged on the copy, as one beside a mark that is read, also in a call without names: neither
  its need nor whether it is withheld is asked; it is declared on the theorem at hand; a deletion
  among them is handed every copy held under the key where the theorem at hand states the copy,
  else that theorem.  Of the notes of a fact by one name, what the inner attributes of the one
  whose command states the fact leave is bound by the name, else the copy.
  prefix: the segments under which copies are bound by names; with it, a note marked by
  concept_export gets its copy whatever the handlers say, with every declaration of the note
  but those on hold, and the copies of a fact are bound together by its name, as full_name and
  stored_facts have names, where one of them is marked or earns the name; without it there are
  no names and the mark says nothing.  A copy earns it that is made for an addition anyway, is
  changed, and shows its structure to the tool of one of them, whether the addition is needed
  or not.  prefixes: see site_prefixes.
  kind: that of the site, No_Site or Own_Structure for a call with none; at Own_Structure nothing
  is withheld: such a copy is the author's own declaration in another writing of the structure.
  At a view every copy becomes a note of the host, whether declared there or not, without the
  declarations on hold and those that Stay, where an addition or an inner attribute is left, or it
  is marked; at an instance in a concept, what is declared there or only Unshown, with those
  declarations, has an inner attribute left, or is marked; at both a deletion becomes a note of
  the host where a note has been made under its key; a site of another kind makes no note.  It
  gives the steps, the facts to bind, what is held and made and named afterwards, and the notes
  for the host.  A declaration and the note for the host get the sources as they go with the
  copy, or with the rule of that note
  (carried_source).
  make: how a copy is made, as make_copy at the place, given the number of the premise, the
  term with whether it is that of a note, the fact, and the terms to carry.  holds: whether a
  concept fact holds at the place, for the handlers.  handler: that of a declaration at the
  place*)
fun import_notes thy
    {prepared: prepared, make: int -> term * bool * thm -> term list -> thm -> made option,
     holds: term -> bool, handler: Token.src -> handler option,
     todo: (string * term * thm lazy * note) list, concepts: string list,
     kind: kind, name, prefix: (string * bool) list option, prefixes: string list,
     stored_facts, full_name: binding -> string, named: (string * term list) Symtab.table,
     copies: site_copy Termtab.table, made: (thm * term) Termtab.table,
     templates: template Templates.table} =
  let
    val ctxt = Proof_Context.init_global thy;
    val the_note = notes_by_id thy;
    val at_view = (case kind of View _ => true | _ => false);
    val at_own = (case kind of Own_Structure => true | _ => false);
    val at_site = (case kind of No_Site => false | Own_Structure => false | _ => true);
    val lookup_chain =
      Lazy.lazy (fn () => map #1 (group_terms thy (#concept prepared, #term prepared)));
    val tools = these o Option.map #tools o handler;
    (*whether the handler of a declaration declares at this place*)
    fun declares_here source =
      (case handler source of
        SOME h => not at_site orelse #at_sites h
      | NONE => false);
    (*whether one of these declarations is an addition that gets a copy here: at a view any
      with a handler, as the view makes a note of the host from every copy*)
    fun adds_here sources =
      exists (fn source =>
          not (is_deletion source) andalso
          (if at_view then is_some (handler source) else declares_here source))
        sources;
    (*whether a copy has lost, pruned, every own premise of the rule that the tool of a handler
      matches, as its part gives them: those of elim and dest, and of intro where its
      conclusion is a variable alone (5 of CONCEPT_DESIGN_E_IMPORT.md)*)
    fun matched_pruned ({part, ...}: handler) rule pruned =
      let
        val parts = part ctxt rule;
        val matched =
          map_index I (own_prems thy rule)
          |> map_filter (fn (k, prem) => if member (op aconv) parts prem then SOME k else NONE);
      in not (null matched) andalso subset (op =) (matched, pruned) end;
    (*for each note: its key; whether it is marked here, and the name of its fact, none in a call
      without names; the rule of the concept; its copy here, none where it gets none or it is
      trivial or empty; whether the copy gives its fact the name; whether what it leaves is named:
      what its inner attributes leave, bound by that name as its command states the fact; what is
      done with each of its declarations and of its inner attributes, these judged as beside the
      mark.  At a site the notes are judged in parallel, an error coming out as map reports it,
      the first in the list; in a call with no site in order, as proof_copy makes the copies
      after the first that starts a search where the fact is taken apart*)
    val map_notes =
      if at_site then (fn f => Par_List.map (Exn.result f) #> map Exn.release) else map;
    val judged =
      todo |> map_notes (fn (A, u, fact, note as {id, rule, sources, inner, origin, ...}: note) =>
        let
          (*the rule of the concept, and the term on which it stands here: for a note made
            at a site, that of the note as the fact instantiates it*)
          val u0 = #thaw prepared u;
          val (original, u') =
            (case origin of
              NONE => (rule, u0)
            | SOME (original, landing) =>
                (original, landing_on thy (note_structure thy rule, landing) u0));
          val marked = is_some prefix andalso #marked note;
          val binding = if is_some prefix then #binding note else NONE;
          val written = sources @ inner;
          val terms = values_of written;
          val copy =
            if not (marked orelse adds_here sources orelse not (null inner)) then NONE
            else
              (case origin of
                NONE => make 1 (u, false, Lazy.force fact) terms rule
              | SOME (_, landing) => make 1 (landing, true, Lazy.force fact) terms rule)
              |> Option.mapPartial (fn made =>
                  if is_trivial_or_empty (#copy made) then NONE else SOME made);
          (*the theorems in the arguments, each with its copy, made once where asked for: its
            first concept premise filled by the fact of the group (2.4 of the plan of attribute
            arguments)*)
          val theorem_copies =
            Lazy.lazy (fn () =>
              theorems_of written |> map (fn th =>
                (th, Lazy.lazy (fn () =>
                  (case concept_premise thy th of
                    0 => NONE
                  | i => make i (u, false, Lazy.force fact) [] (Thm.transfer thy th))))));
          (*a source as it goes with the copy, in a form of the copy (at_place, for_host), the
            copies of its theorems in the same form*)
          fun carried form source =
            (case copy of
              SOME made =>
                let
                  fun copy_of th =
                    (case AList.lookup Thm.eq_thm_strict (Lazy.force theorem_copies) th of
                      SOME made_th => the_default th (Option.map (#1 o form) (Lazy.force made_th))
                    | NONE => th);
                in carried_source (fn () => terms ~~ #2 (form made)) copy_of source end
            | NONE => source);
          val shown =
            written |> map (fn source =>
              Lazy.lazy (fn () =>
                (case (handler source, copy) of
                  (SOME h, SOME {copy, ...}) => shows_structure ctxt h copy
                | _ => false)));
          (*a note made at a site whose copy says only what the rule of the concept says: it gets
            no declaration and no name but where it is marked*)
          val restates =
            Lazy.lazy (fn () =>
              (case (origin, copy) of
                (SOME _, SOME {fixed, ...}) =>
                  restates_original ctxt original note (#in_front prepared) fixed holds
              | _ => false));
          (*for each declaration, the rules with which the site that made the note compares the
            rule of the note*)
          val compared =
            written |> map (fn source =>
              Lazy.lazy (fn () =>
                (case handler source of
                  SOME h => compared_rules ctxt the_note h original id
                | NONE => [])));
          (*the rule that the tool of a declaration has, with which its copy is compared: the last
            on the way to the note that a site could declare*)
          val generals =
            written ~~ compared |> map (fn (source, compared) =>
              Lazy.lazy (fn () =>
                (case handler source of
                  SOME h => last_declarable ctxt h (Lazy.force compared) rule
                | NONE => rule)));
          (*whether the place has its own copy, by its lookup chain, of one of the rules compared,
            and the rule of the note is more general than that one (step 2 of the order in 5 of
            CONCEPT_DESIGN_E_IMPORT.md)*)
          fun has_own_copy h compared =
            compared |> exists (fn general =>
              member (op =) (Lazy.force lookup_chain) (table_concept thy general) andalso
              more_general ctxt h [] general rule);
          val (beside, within) = chop (length sources) (generals ~~ shown);
          val (compared_beside, compared_within) = chop (length sources) compared;
          fun decide as_marked source (compared, (general, shown)) =
            (case (handler source, is_deletion source, copy) of
              (SOME _, true, _) => Delete
            | (SOME (h as {needed, pruned_on_hold, matches_own_premise, ...}), false,
               SOME {copy, fixed, pruned, hosted, ...}) =>
                let
                  fun needed_against general =
                    needed ctxt
                      {general = general, original = original, copy = copy, source = source,
                       fixed = fixed, holds = holds};
                in
                  if not (as_marked orelse declares_here source) then Skip
                  else if pruned_on_hold andalso not (null pruned) andalso
                    matched_pruned h rule pruned
                  then Hold
                  else if as_marked then Add
                  else if has_own_copy h (Lazy.force compared) then Stay
                  else if Lazy.force restates then Skip
                  else if needed_against (Lazy.force general) then
                    let
                      val generals = distinct Thm.eq_thm_prop [Lazy.force general, original];
                      fun withheld_without left_out = withheld ctxt h left_out generals copy;
                      (*a site of the host puts its structure term for the structure variable of the
                        host, and nothing for another variable*)
                      fun withheld_at_host () =
                        let val ((x, _), _) = dest_Var (note_structure thy (#1 (Lazy.force hosted)))
                        in withheld_without [x] end;
                      (*what a pattern withholds, what shows its structure, or what is needed also
                        beside the rule of the concept and the rules that the site of the note
                        compared its rule with, at the first site on the way of the note that
                        withholds it*)
                      fun is_template () =
                        at_site andalso
                        (Lazy.force shown orelse too_general ctxt h [] copy orelse
                          forall needed_against
                            (insert Thm.eq_thm_prop original (Lazy.force compared))) andalso
                        (is_none origin orelse not (withheld ctxt h [] (Lazy.force compared) rule));
                    in
                      if not at_own andalso withheld_without [] then
                        Withheld
                         {stays = is_none (host_of kind) orelse withheld_at_host (),
                          trigger =
                            if is_template () then trigger_premise ctxt h generals copy else NONE}
                      (*step 4a: the tool, solving a premise of the copy's own, would try the copy
                        again; compared with the rule as it was written, which a user may write so*)
                      else if
                        not at_own andalso matches_own_premise ctxt copy andalso
                        not (matches_own_premise ctxt original)
                      then Skip
                      else if Lazy.force shown then Add
                      else Unshown
                    end
                  else Skip
                end
            | (NONE, _, SOME _) => if as_marked then Attribute else Skip
            | _ => Skip);
          val earns =
            (case (binding, copy) of
              (SOME _, SOME {fixed, ...}) =>
                marked orelse
                not (Lazy.force restates) andalso
                exists (fn (source, (general, shown)) =>
                    not (is_deletion source) andalso declares_here source andalso
                    is_changed thy
                      {general = Thm.prop_of (Lazy.force general), copy = Thm.prop_of (fixed ()),
                       holds = holds} andalso
                    Lazy.force shown)
                  (sources ~~ beside)
            | _ => false);
        in
          {concept = A, key = copy_key (u', Thm.prop_of original), note = note,
           marked = marked, binding = binding, original = original, copy = copy, earns = earns,
           left_named = is_some binding andalso #states note andalso not (null inner),
           decided = sources ~~ map2 (decide marked) sources (compared_beside ~~ beside),
           decided_inner = inner ~~ map2 (decide true) inner (compared_within ~~ within),
           carried = carried}
        end);

    (* the named copies *)

    (*Of several facts of a concept by one name, the copies of the one that the name means get
      it: a later fact by the same name hides an earlier one, whose copies have no name, and
      whose declarations stay (5.3, "the registration of copies").  A single fact gets its name
      whatever else has that name*)
    val global_facts = Global_Theory.facts_of thy;
    fun hint original =
      if Thm.has_name_hint original then SOME (Thm.get_name_hint original) else NONE;
    fun meant original =
      (case Option.map (Long_Name.explode o #1) (hint original) of
        SOME (segments as _ :: written :: more) =>
          Facts.intern global_facts (Long_Name.implode (written :: more)) =
            Long_Name.implode segments
      | _ => true);
    fun same_rule ((SOME h, _), (SOME h', _)) = h = h'
      | same_rule _ = false;
    (*the facts: the notes of a concept with a copy by the name of their fact, in the order of
      the notes, each with the copies that get the name, all or none, by their keys, and the
      note whose inner attributes give the theorem bound instead of the copy, and with the keys of
      the copies that the name is for, whether they get it or not; for a rule that is
      noted twice, the copy of the later note takes the place of the first, and that note stays
      the one whose command states the fact*)
    val facts =
      fold (fn {concept = A, key, note = {id, ...}: note, binding, original, copy, earns,
          left_named, ...} =>
        (case (binding, copy) of
          (SOME b, SOME {copy, ...}) =>
            AList.map_default (op =) ((A, Binding.long_name_of b), (b, []))
              (apsnd
                (AList.map_default same_rule
                  ((hint original, original), (copy, key, false, NONE))
                  (fn (_, _, earned, by) =>
                    (copy, key, earned orelse earns, if left_named then SOME id else by))))
        | _ => I)) judged []
      |> rev |> map (fn ((A, _), (b, rules)) =>
          let
            val rules' = rev rules;
            val several = length (distinct (op =) (map (Option.map #1 o #1 o #1) rules')) > 1;
            val named = map #2 (if several then filter (meant o #2 o #1) rules' else rules');
          in
            (A, b,
              if exists #3 named then map (fn (copy, key, _, by) => (copy, key, by)) named
              else [],
              map #2 named)
          end);
    fun position A = find_index (fn A' => A' = A) concepts;
    (*The segment of the concept must be written where the name without it means a fact of
      the instance itself, or a copy of this site of a concept that comes before in the
      lookup, or is taken in this call by such a copy (5.3, "the registration of copies"): so
      the concepts are judged the nearest first*)
    val (_, segments) =
      (facts |> sort (int_ord o apply2 (fn (A, _, _, _) => ~ (position A))), ([], []))
      |-> fold (fn (A, b, copies, _) => fn (taken, segments) =>
        let
          val under_prefix = Long_Name.implode (map #1 (the prefix));
          val short = Long_Name.append under_prefix (Binding.long_name_of b);
          fun means_another q =
            let
              val current =
                Facts.intern stored_facts (Long_Name.append q (Binding.long_name_of b));
            in
              Facts.defined stored_facts current andalso
                (case Symtab.lookup named current of
                  SOME (A', _) => position A' > position A
                | NONE => true)
            end;
          val mandatory =
            member (op =) taken short orelse exists means_another (under_prefix :: prefixes);
        in
          (*an entry without copies leaves the short name to the next*)
          ((not mandatory andalso not (null copies)) ? cons short) taken
          |> rpair (((A, Binding.long_name_of b), mandatory) :: segments)
        end);
    fun segment A b =
      (Long_Name.base_name A, the (AList.lookup (op =) segments (A, Binding.long_name_of b)));
    (*a name that is bound already stays as it is, and the copy has none.  Each copy bound
      with the note whose inner attributes give the theorem bound instead (bound_theorems)*)
    val (bound, named') =
      (facts, ([], named)) |-> fold (fn (A, b, copies, _) => fn (bound, named) =>
        let
          val binding = under (the prefix @ [segment A b]) b;
          val name = full_name binding;
        in
          if null copies orelse Facts.defined stored_facts name orelse Symtab.defined named name
          then (bound, named)
          else
            ((binding, map (fn (copy, _, by) => (mark_imported copy, by)) copies) :: bound,
              Symtab.update (name, (A, map #2 copies)) named)
        end);
    (*the names of the copies below the prefix of a place, as use_concept binds them there, for the
      instances of the template rules; of several by the name of one fact each with its number*)
    val names_below = Lazy.lazy (fn () =>
      Termtab.build (facts |> fold (fn (A, b, _, keys) =>
        keys |> fold_index (fn (i, key) =>
          Termtab.cons_list (key, ((A, Binding.long_name_of b),
            b
            |> length keys > 1 ? Binding.map_name (fn name => Thm_Name.short (name, i + 1))
            |> under [segment A b]))))));
    fun name_below A binding key =
      (case binding of
        NONE => Binding.empty
      | SOME b =>
          AList.lookup (op =) (Termtab.lookup_list (Lazy.force names_below) key)
            (A, Binding.long_name_of b)
          |> the_default Binding.empty);

    (* the declarations, and the notes for the host *)

    (*gathered: the additions that wait, by the name of the attribute with its handler, the
      latest first*)
    fun flush
        (gathered: (string * (handler * (thm * declaration) list)) list, steps: step list) =
      ([], fold (fn (_, (h, declarations)) => cons (By_Handler (h, rev declarations)))
        gathered steps);
    (*whether a deletion reaches the copies held under a key that got these declarations*)
    fun reaches source declarations =
      not (#deletion_where_added (the (handler source))) orelse
      exists (exists (fn src => #1 (Token.name_of_src src) = #1 (Token.name_of_src source)) o #2)
        declarations;
    fun declare original action source declaration (gathered, steps) =
      let val declaration' = (original, declaration) in
        (case action of
          Delete =>
            apsnd (cons (By_Handler (the (handler source), [declaration'])))
              (flush (gathered, steps))
        | Attribute => (gathered, By_Attribute declaration' :: steps)
        | _ =>
            let val h = the (handler source) in
              if #gathered h then
                (AList.map_default (op =) (#1 (Token.name_of_src source), (h, []))
                  (apsnd (cons declaration')) gathered, steps)
              else (gathered, By_Handler (h, [declaration']) :: steps)
            end)
      end;
    (*the template rules: a declaration that is withheld enters the list of its copy and trigger
      premise, a deletion changes every list with its key; touched: the rules concerned, in the
      order of the notes the latest first, each with the rule of the concept, and their set*)
    fun change original rule template (templates, (set, touched)) =
      (Templates.update (rule, trim_template template) templates,
        if Templates.defined set rule then (set, touched)
        else (Templates.insert_set rule set, (rule, original) :: touched));
    fun withhold original (copy, i) binding declaration (templates, touched) =
      let
        val rule = (Thm.prop_of copy, i);
        val {copy, binding = binding', withheld, registered} =
          the_default {copy = copy, binding = binding, withheld = [], registered = []}
            (Templates.lookup templates rule);
      in
        change original rule
          {copy = copy, binding = if Binding.is_empty binding' then binding else binding',
           withheld = after_declaration tools declaration withheld, registered = registered}
          (templates, touched)
      end;
    fun delete original (declaration as (key, _)) (templates, touched) =
      Templates.fold (fn (rule, {copy, binding, withheld, registered}) =>
          exists (fn ((key', _), _) => key aconv key') withheld ?
            change original rule
              {copy = copy, binding = binding, registered = registered,
               withheld = after_declaration tools declaration withheld})
        templates (templates, touched);
    val ((copies', made', withheld, rev_notes), (gathered, steps)) =
      ((copies, made, (templates, (Templates.empty, [])), []), ([], []))
      |> fold (fn {concept = A, key, note = {id, sources, inner, states, through_body, ...}: note,
          marked, binding, original, copy, left_named, decided, decided_inner, carried, ...} =>
        fn ((copies, made, withheld, rev_notes), pending) =>
          let
            val through_body' = at_body_instance kind orelse through_body;
            val additions =
              map_filter (fn (source, action) =>
                if action = Add orelse action = Attribute then SOME source else NONE)
                (decided @ decided_inner);
            (*the site holds what it declares, so that a deletion reaches it, and the copy of a
              note with inner attributes, on which an inner deletion acts; not what is only
              marked, on hold, or bound by a name.  Under the key every copy stays, the newest
              first, also when a later note of the same rule comes*)
            val copies' =
              (case (not (null additions) orelse not (null inner), copy) of
                (true, SOME {copy, ...}) =>
                  copies
                  |> Termtab.map_default (key, {held = [], declarations = []})
                    (fn {held, declarations} =>
                      trim_copy
                       {held = update Thm.eq_thm_prop copy held,
                        declarations = declarations @ [(id, additions)]})
              | _ => copies);
            (*the copies held under the key that a deletion reaches*)
            fun reached source =
              (case Termtab.lookup copies' key of
                SOME {held, declarations, ...} =>
                  if reaches source declarations then map (Thm.transfer thy) held else []
              | NONE => []);
            val pending' =
              pending |> fold (fn (source, action) =>
                (case action of
                  Skip => I
                | Hold => I
                | Unshown => I
                | Stay => I
                | Withheld _ => I
                | Delete =>
                    fold (fn th => declare original Delete source
                        {copy = th, source = source, through_body = through_body'})
                      (reached source)
                | _ =>
                    (case copy of
                      SOME {copy, ...} =>
                        declare original action source
                          {copy = mark_imported copy, source = carried at_place source,
                           through_body = through_body'}
                    | NONE => I))) decided;
            val withheld' =
              withheld |> fold (fn (source, action) =>
                (case (action, copy) of
                  (Withheld {trigger = SOME i, ...}, SOME {copy, ...}) =>
                    withhold original (copy, i) (name_below A binding key)
                      (key, carried at_place source)
                | (Delete, _) => delete original (key, source)
                | _ => I)) (decided @ decided_inner);
            (*the inner attributes on the copy, after its declarations; the additions that wait
              are handed over before inner attributes with a deletion*)
            val pending'' =
              (case (inner, copy) of
                (_ :: _, SOME {copy, ...}) =>
                  let
                    val items =
                      decided_inner |> map_filter (fn (source, action) =>
                        (case action of
                          Add => SOME (Declared (the (handler source), carried at_place source))
                        | Delete => SOME (Deleted (the (handler source), source, reached source))
                        | Attribute => SOME (Applied (carried at_place source))
                        | _ => NONE));
                    val step =
                      By_Inner
                       {rule = original, copy = mark_imported copy, through_body = through_body',
                        items = items, named = if left_named then SOME id else NONE};
                  in
                    pending'
                    |> exists (fn Deleted _ => true | _ => false) items ? flush
                    |> apsnd (cons step)
                  end
              | _ => pending');
            fun sources_but left_out =
              map_filter (fn (source, action) => if left_out action then NONE else SOME source);
            fun not_here action = action = Skip orelse stays_here action;
            (*what the note of the host has of the declarations and the inner attributes, and
              whether the site makes its rule now: a view from every copy where an addition is
              left that is not on hold and does not Stay, an inner attribute is left, or it is
              marked, an instance in a concept from a copy with an addition that it declares or
              that is Unshown, with an inner attribute left, or marked.  A note without a copy
              gives the host its deletions only*)
            val (kept, kept_inner, makes) =
              (case (kind, copy) of
                (View _, SOME _) =>
                  let
                    val kept = sources_but stays_here decided;
                    val kept_inner = sources_but stays_here decided_inner;
                  in (kept, kept_inner, marked orelse adds_here kept orelse not (null kept_inner))
                  end
              | (View _, NONE) => (filter is_deletion sources, [], false)
              | (Body _, _) =>
                  let
                    val kept = sources_but not_here decided;
                    val kept_inner =
                      if is_some copy then sources_but not_here decided_inner else [];
                  in
                    (kept, kept_inner,
                      marked orelse exists (not o is_deletion) kept orelse not (null kept_inner))
                  end
              | _ => ([], [], false));
            val made' =
              (case (makes, copy) of
                (true, SOME {hosted, ...}) =>
                  let val (th, landing, _) = Lazy.force hosted
                  in Termtab.update (key, (Thm.trim_context th, landing)) made end
              | _ => made);
            (*the name of the fact below the host: below the site, without the segment of
              the host*)
            val binding' =
              (case (binding, copy) of
                (SOME b, SOME _) => SOME (under (tl (the prefix) @ [segment A b]) b)
              | _ => NONE);
            (*the note for the host, its sources as they go with its rule; for a note of
              deletions alone its rule is that of the note that the site has made under the key*)
            val rev_notes' =
              (case
                (not (null kept) orelse not (null kept_inner) orelse marked andalso is_some copy,
                  Termtab.lookup made' key)
               of
                (true, SOME (th, landing)) =>
                  trim_note
                   {id = Made (name, id), rule = th, sources = map (carried for_host) kept,
                    through_body = through_body',
                    binding = binding', marked = marked,
                    inner = map (carried for_host) kept_inner, states = states,
                    origin = SOME (original, landing)} :: rev_notes
              | _ => rev_notes);
          in ((copies', made', withheld', rev_notes'), pending'') end) judged;
    (*after the notes, the template rules that they concern: the lists that no longer stand are
      taken back and the one that stands is registered, also where it was before: its name may
      be new, or the user may have deleted the rule*)
    val (template_steps, templates') =
      withheld |> (fn (templates, (_, touched)) =>
        (rev touched, templates) |-> fold_map (fn (rule as (_, i), original) => fn templates =>
          let
            val template as {copy, binding, withheld, registered} =
              the (Templates.lookup templates rule);
            val lists = filter_out null [template_list template];
            val template' =
              {copy = copy, binding = binding, withheld = withheld, registered = lists};
          in
            (By_Template
              {rule = original, copy = Thm.transfer thy copy, binding = binding, trigger = i,
               old = subtract (eq_list same_source) lists registered, new = lists},
             if null lists then Templates.delete rule templates
             else Templates.update (rule, template') templates)
          end));
  in
    {steps = rev (#2 (flush (gathered, steps))) @ template_steps, bound = rev bound,
     copies = copies', made = made', templates = templates', named = named',
     notes = rev rev_notes}
  end;

(*whether the notes of a recorded group have been through an instance in a concept: its term,
  in the variable of the host, has the constant of one*)
fun through_body thy g =
  Term.exists_Const (fn (c, _) => is_some (Concept_Package.ambient_of thy c)) g;

(*The notes of a concept that a site has not been through, and those of them that it takes: an
  instance in a concept takes no note that has been through such an instance.  waits: there is
  a note to take in the groups of the site, which are the concepts of its lookup chain: a call
  takes the site through exactly these, so that nothing waits after it.  Whether a note is new
  or taken is read from the note as it is stored; only the notes given are transferred*)
fun waiting thy (site: site) =
  let
    val at_body = at_body_instance (#kind site);
    fun is_new ({id, ...}: note) =
      not (Idtab.defined (#processed site) id orelse Idtab.defined (#passed site) id);
    fun is_todo (note: note) = is_new note andalso not (at_body andalso #through_body note);
    fun those pred A = map (transfer_note thy) (filter pred (stored_notes thy A));
    val concepts =
      (case dest_fact thy (Thm.concl_of (#theorem site)) of
        SOME group => map #1 (group_terms thy group)
      | NONE => []);
  in
    {notes_new = those is_new, notes_todo = those is_todo,
     waits = exists (exists is_todo o stored_notes thy) concepts}
  end;

(*the group of a note at a place: the concept of the rule of the concept, and the term on
  which it stands there*)
fun group_of thy (prepared: prepared) (A, u, _: thm lazy, {rule, origin, ...}: note) =
  (case origin of
    NONE => (A, #thaw prepared u)
  | SOME (original, landing) =>
      (table_concept thy original,
        landing_on thy (note_structure thy rule, landing) (#thaw prepared u)));

fun find_group thy groups (A, u) =
  find_first (fn (A', u', _: way) => A = A' andalso Pattern.equiv thy (u', u)) groups;

(*the groups that a destination has, for a concept with the structure on_host of the host*)
fun recorded_at thy taken dest on_host =
  these (Symtab.lookup taken dest) |> map (fn (A, g, way) => (A, group_on thy on_host g, way));

(*Whether a note of the table of the concept C is valid (5.3, "kept complete", what is
  recorded): a rule of the concept is; a note made at a site is where the way by which it has
  come into the table, which is that site and the table of the note that it is made from, is
  the one that C has for its group, and the note that it is made from is valid in its own
  table.  Every step is judged on the note in its own table and in its own variables, so a note
  is valid or not for every reader alike.  taken: the groups of every destination*)
fun valid_notes thy taken =
  let
    val the_note = notes_by_id thy;
    fun valid (_, {id = Own _, ...}: note) = true
      | valid (C, {id = Made (maker, id'), rule, origin, ...}) =
          let
            val (original, landing) = the origin;
            val A = table_concept thy original;
            val g = mk_group (SOME (note_structure thy rule), landing);
            (*the table of the note that it is made from*)
            val B = source_table thy original id';
            val way: way = (maker, B);
          in
            (case
              these (Symtab.lookup taken ("concept " ^ C))
              |> find_first (fn (A', g', _) => A' = A andalso Pattern.equiv thy (g', g))
             of
              SOME (_, _, way') => way' = way
            | NONE => true) andalso
            (case id' of
              Made _ => valid (B, the_note B id')
            | Own _ => true)
          end;
  in valid end;

(*The valid notes that reach a destination by one way (5.3, "not done twice").  held: the
  groups that the destination has, with their ways; blocked: those that a concept on the
  lookup chain of the host has, which is by another site.  A note of a group that is held is
  taken where it lies in the table of the way of the group; a note of a group that comes first
  is taken unless the group is blocked, and the group is then held by the table of the note.
  The notes come in the order of the tables, the root first, so that of two ways that come
  together the one through the table of the ancestor stays.  reader: the site that reads the
  notes.  It gives the notes taken, and the groups that are new with their ways*)
fun by_one_way thy {reader, held, blocked, group_of, valid} notes =
  let
    fun way (A, _, _, _: note) : way = (reader, A);
    val (rev_taken, new) =
      (filter (fn (A, _, _, note) => valid (A, note)) notes, ([], []))
      |-> fold (fn note => fn (rev_taken, new) =>
        let val group = group_of note in
          (case find_group thy (new @ held) group of
            SOME (_, _, way') =>
              if way' = way note then (note :: rev_taken, new) else (rev_taken, new)
          | NONE =>
              if is_some (find_group thy blocked group) then (rev_taken, new)
              else (note :: rev_taken, (#1 group, #2 group, way note) :: new))
        end);
  in (rev rev_taken, rev new) end;

(*the global instance without parameters that a structure term is below the views of major
  parents, if it is one*)
fun bare_instance thy t =
  (case Concept_Type.below_major_views thy t of
    t' as Const (c, _) => if is_some (Concept_Type.get_instance thy c) then SOME t' else NONE
  | _ => NONE);

(*whether that instance has a hidden field that is True: its copies have no premise*)
fun unconditional_instance thy t =
  (case bare_instance thy t of
    SOME t' => is_some (Concept_Type.concept_holds (Proof_Context.init_global thy) t')
  | NONE => false);

(*Whether a note that a structure t reads from the table of A comes from elsewhere, so that it
  is not imported (5.3, "how the two exclusions are judged").  For each view that provided_views
  gives at the constant at the head of t: where its path has views of major parents only, the
  notes read from a table of the lookup chain of its concept; where the path passes through
  views with a qualifier, the notes made at the sites of those views in turn, from a note of such
  a table.  A view that a clause walking the major chain alone gives counts only where the
  user's simp uses its source and that is an unconditional instance: there the notes are
  covered, by its own copies, without a premise and kept complete, where it is an import site,
  else by the rules as they are, as the user's simp changes nothing on it.  Where the user's
  simp does not use the source, the copies stay that the equations of the rewrites of the
  instance need.  The projection equations of a view have no premise*)
fun provided_elsewhere thy t =
  let
    val name = (case Term.head_of t of Const (c, _) => SOME c | _ => NONE);
    fun counts views =
      (case Option.mapPartial (Concept_Type.get_instance thy) name of
        NONE => true
      | SOME {sources, ...} =>
          (case
            find_first (fn {path, origin, ...} =>
              (case origin of Concept_Type.From_Major_Clause _ => path = views | _ => false))
              sources
           of
            SOME {term = s, in_simp, ...} => in_simp andalso unconditional_instance thy s
          | NONE => false));
    (*each view: the concepts of the lookup chain of its concept on it, and the views with a
      qualifier on its path, the one nearest the structure first*)
    val provided =
      (case name of SOME c => Concept_Type.provided_views thy c | NONE => [])
      |> filter (counts o #views)
      |> map (fn {views, concept = Q} =>
          (map #1 (group_terms thy (Q, Concept_Type.apply_views thy views t)),
           filter (is_none o Concept_Type.major_view thy) views));
    fun excluded (A, {id, origin, ...}: note) =
      let
        fun reaches chain [] B _ = member (op =) chain B
          | reaches chain (c :: cs) _ (Made (site, id')) =
              site = c andalso
                reaches chain cs (source_table thy (#1 (the origin)) id') id'
          | reaches _ _ _ _ = false;
      in exists (fn (chain, cs) => reaches chain cs A id) provided end;
  in excluded end;

(*The concepts and instances in whose blocks the names of the copies of a site are read, each
  with the path of its block, with which the prefix of the site begins: the concept of a view or
  of an instance in a concept; the instance in that concept, by its constant, which another
  theory may declare; a global instance itself*)
fun blocks_of_site ({name, kind, prefix, ...}: site) =
  let val path = map #1 prefix in
    (case kind of
      View C => [(C, [hd path])]
    | Body (C, _) => [(C, [hd path]), (name, path)]
    | _ => [(name, path)])
  end;

(*for the lookup chain of those blocks: copies by a name are bound in this theory (7.4 of
  CONCEPT_DESIGN_A_DECLARATION.md)*)
fun record_prefixes site thy =
  fold (uncurry Concept_Package.record_prefix) (blocks_of_site site) thy;

(*the prefix of the site as those blocks read it, in each theory that has stored under it*)
fun site_prefixes thy (site as {prefix, ...}: site) =
  blocks_of_site site |> maps (fn (x, path) =>
    Concept_Package.recorded_prefixes thy x |> map (fn q =>
      Long_Name.implode (q :: drop (length path) (map #1 prefix))));

(*A site is taken through the notes of its groups that it has not been through; an instance in
  a concept takes no note that has been through such an instance; of the ways by which the
  rules of one group come, one is taken, see by_one_way.  valid: see valid_notes; taken: the
  groups of every destination so far, see Groups.  It gives what import_notes gives, with the
  site as it is afterwards, as a call to be made later, and the groups taken*)
fun process thy valid (site: site) taken =
  let
    val at_body = at_body_instance (#kind site);
    val {notes_new, notes_todo, waits} = waiting thy site;
    (*the concept to which the notes of the site go, with its structure in the variables of
      the site*)
    val host =
      (case #kind site of
        Body (C, prem) => Option.map (pair C o #2) (dest_fact thy prem)
      | View C => Option.map (pair C o #2) (dest_fact thy (Thm.major_prem_of (#theorem site)))
      | _ => NONE);
    val destination =
      (case host of
        SOME (C, _) => "concept " ^ C
      | NONE => "site " ^ #name site);
    val held = recorded_at thy taken destination (Option.map #2 host);
    val blocked =
      (case host of
        SOME (C, S) =>
          group_terms thy (C, S) |> maps (fn (P, s, _) =>
            if P = C then [] else recorded_at thy taken ("concept " ^ P) (SOME s))
      | NONE => []);
    fun record new =
      if null new then I
      else
        Symtab.map_default (destination, []) (fn old =>
          old @ map (fn (A, u, way) => (A, mk_group (Option.map #2 host, u), way)) new);
    (*A site has its groups from its declaration, also while there is no rule: those of its
      lookup chain on its structure term, each through its table, and those that the tables of
      the chain have from their own sites; at an instance in a concept not those whose notes have
      been through such an instance.  So of two commands that reach one group the first holds
      it, whether or not a rule is there yet.  known: the groups that are there already*)
    fun own known =
      (case dest_fact thy (Thm.concl_of (#theorem site)) of
        SOME group =>
          group_terms thy group
          |> maps (fn (P, s, _) =>
              (P, s) ::
                (these (Symtab.lookup taken ("concept " ^ P))
                  |> map_filter (fn (A, g, _) =>
                      if at_body andalso through_body thy g then NONE
                      else SOME (A, group_on thy (SOME s) g)))
              |> map (fn (A, u) => (A, u, (#name site, P))))
          |> (fn entries => fold (fn entry as (A, u, _) => fn kept =>
              if is_some (find_group thy (known @ kept) (A, u)) then kept
              else kept @ [entry]) entries [])
      | NONE => []);
  in
    (*a site is prepared only where a note waits for it*)
    if not waits
    then (K {steps = [], bound = [], site = site, notes = []},
      record (own (held @ blocked)) taken)
    else
      let
        val {prepared, apart, holds, ...} = prepare_parts thy [] (place_of_site site);
        val groups = groups thy prepared;
        (*the notes offered to the ways: not those that come from elsewhere*)
        val elsewhere = provided_elsewhere thy (#thaw prepared (#term prepared));
        val offered =
          groups |> maps (fn (A, u, fact) => notes_todo A |> map (fn note => (A, u, fact, note)))
          |> filter_out (fn (A, _, _, note) => elsewhere (A, note));
        val (todo, new) =
          offered |> by_one_way thy
            {reader = #name site, held = held, blocked = blocked,
             group_of = group_of thy prepared, valid = valid};
        fun call () =
          let
            val {steps, bound, copies, made, templates, named, notes} =
              import_notes thy
               {prepared = prepared,
                (*the fact of the site is taken apart at the first copy of the call*)
                make = fn i => make_copy (Lazy.force apart) prepared i,
                holds = holds, handler = get_handler thy,
                todo = todo, concepts = map #1 groups,
                kind = #kind site, name = #name site, prefix = SOME (#prefix site),
                prefixes = site_prefixes thy site,
                stored_facts = Global_Theory.facts_of thy, full_name = Sign.full_name thy,
                named = #named site, copies = #copies site, made = #made site,
                templates = #templates site};
            (*the site has been through the notes of its groups: those offered to the ways that
              it has not taken are passed, every other one is processed, as is one that a fixed
              judgement leaves out*)
            fun ids notes = map (fn (_, _, _, note: note) => #id note) notes;
            val took = Idtab.make_set (ids todo);
            val declined = Idtab.make_set (filter_out (Idtab.defined took) (ids offered));
            val (processed, passed) =
              (groups, (#processed site, #passed site)) |-> fold (fn (A, _, _) =>
                fold (fn {id, ...}: note =>
                  if Idtab.defined declined id then apsnd (Idtab.update (id, ()))
                  else apfst (Idtab.update (id, ())))
                  (notes_new A));
            val site' : site =
              {name = #name site, theorem = #theorem site, kind = #kind site,
               prefix = #prefix site, processed = processed, passed = passed, copies = copies,
               made = made, templates = templates, named = named};
          in {steps = steps, bound = bound, site = site', notes = notes} end;
      in (call, record (new @ own (new @ held @ blocked)) taken) end
  end;

(* the line under an error *)

fun entry_pos space name =
  if Name_Space.declared space name then Name_Space.the_entry_pos space name else Position.none;

fun one_line ctxt t = Pretty.unformatted_string_of (Syntax.pretty_term ctxt t);

(*a rule of a concept by its name, else by its statement*)
fun rule_text ctxt th =
  if Thm.has_name_hint th then
    let val thm_name = Thm.get_name_hint th in
      quote (Global_Theory.print_thm_name ctxt thm_name) ^
        Position.here
          (entry_pos (Global_Theory.fact_space (Proof_Context.theory_of ctxt)) (#1 thm_name))
    end
  else quote (one_line ctxt (Thm.prop_of th));

(*a site: a view as a component of its concept; any other as an instance, by the name under
  which its named copies are bound, with the position of its declaration*)
fun site_text thy ({name, kind, prefix, ...}: site) ctxt =
  (case kind of
    View C =>
      "the component " ^ Long_Name.base_name name ^ ": " ^
        quote (Syntax.string_of_typ ctxt
          (Logic.unvarifyT_global (range_type (Sign.the_const_type thy name)))) ^
        Position.here (entry_pos (Sign.const_space thy) name) ^
        " of concept " ^ quote (Proof_Context.extern_type ctxt C)
  | _ =>
      let
        val {pos, ...} =
          the (find_first (fn declared => #name declared = name)
            (Concept_Instance.declared_instances thy));
      in "the instance " ^ quote (Long_Name.implode (map #1 prefix)) ^ Position.here pos end);

(*the line under an error of a step (10.1).  into: the place of its call*)
fun importing ctxt step into =
  let
    val rules =
      (case step of
        By_Handler (_, declarations) => map #1 declarations
      | By_Attribute (th, _) => [th]
      | By_Inner {rule, ...} => [rule]
      | By_Template {rule, ...} => [rule])
      |> distinct Thm.eq_thm_prop |> map (rule_text ctxt);
  in
    "The above error occurred while importing " ^
      (case rules of [rule] => "the rule " ^ rule | _ => "the rules " ^ commas rules) ^
      " into " ^ into ctxt
  end;

(*the inner attributes of a note as attributes on the theorem at hand: a deletion is handed the
  copies held where that theorem states the copy, else that theorem (5 of
  CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md)*)
fun inner_attribute copy through_body item : attribute =
  let fun declaration source th = {copy = th, source = source, through_body = through_body} in
    (case item of
      Declared ({declare, ...}, source) =>
        Thm.declaration_attribute (fn th => declare [declaration source th])
    | Deleted ({declare, ...}, source, held) =>
        Thm.declaration_attribute (fn th =>
          declare (map (declaration source) (if Thm.eq_thm_prop (th, copy) then held else [th])))
    | Applied source => fn (context, th) =>
        Attrib.attribute (Context.proof_of context) source (context, th))
  end;

(*The steps of calls on a theory, a level of an open block, or the context of a proof, each
  call with its place, as the line under an error names it; no position is shown, as where a
  locale is activated.  The line follows every failure of a step, an interrupt aside, under what
  the toplevel prints for it.  Not visible, the steps are also neither warned of nor refused
  where they take no effect (Concept_Reasoner.on_theory).  It gives, for each call, what the
  inner attributes of each named note have left*)
fun apply_steps (calls: ((Proof.context -> string) * step list) list) context =
  let
    fun run step context =
      (case step of
        By_Handler ({declare, ...}, declarations) => ([], declare (map #2 declarations) context)
      | By_Attribute (_, declaration) => ([], apply_attribute [declaration] context)
      | By_Inner {copy, through_body, items, named, ...} =>
          fold (uncurry o Thm.apply_attribute o inner_attribute copy through_body) items
            (copy, context)
          |>> (fn th => map (rpair th) (the_list named))
      | By_Template {copy, binding, trigger, old, new, ...} =>
          let
            fun registration list =
              {binding = binding, trigger = trigger, chain = NONE, list = list};
          in
            ([], context
              |> fold (fn list => Template_Rules.del_rule (registration list) copy) old
              |> fold (fn list => Template_Rules.add_rule (registration list) copy) new)
          end);
    fun apply into step (left, context) =
      (case Exn.result (run step) context of
        Exn.Res (left', context') => (left' @ left, context')
      | Exn.Exn exn =>
          let val ctxt = Context.proof_of context in
            cat_error (Runtime.exn_message (Runtime.exn_context (SOME ctxt) exn))
              (importing ctxt step into)
          end);
    fun is_template (By_Template _) = true
      | is_template _ = false;
    fun run_steps which =
      fold_map (fn (into, steps) => fn context' =>
        fold (apply into) (filter which steps) ([], context')) calls;
    (*registrations on a theory are completed: in one walk, so that each recorded fact is handed
      over once for all of them and a block is opened once*)
    val together = Context.cases (K Template_Rules.together) (K I) context;
  in
    context
    |> Context_Position.set_visible_generic false
    |> run_steps (not o is_template)
    ||> together (#2 o run_steps is_template)
    ||> Context_Position.restore_visible_generic context
  end;

(*the theorems of a name: each copy, or what the inner attributes of the note with it have left
  in the call (apply_steps)*)
fun bound_theorems left =
  map (fn (copy, NONE) => copy | (_, SOME id) => mark_imported (the (AList.lookup (op =) left id)));

fun number_of_groups taken = Symtab.fold (fn (_, groups) => fn n => n + length groups) taken 0;

(*Every site is taken through the notes that it has not been through, in the theory as it is,
  and what that declares is declared in the theory; the notes that the views have made go into
  the tables of their hosts, and the sites are taken through those in turn, until none is made
  and no group is recorded (5.3, "kept complete").  It gives the steps of the calls, for
  the levels of an open block*)
fun complete_sites thy : ((Proof.context -> string) * step list) list * theory =
  let
    (*the copies of a call are all made from the theory as it is; the groups taken go from
      site to site in the order of the sites, and the calls are then made in parallel, an error
      coming out as map reports it, the first in the list*)
    val (results0, taken) =
      (map (the_site thy) (site_names thy), Groups.get thy)
      |-> fold_map (process thy (valid_notes thy (Groups.get thy)))
      |>> (Par_List.map (Exn.result (fn call => call ())) #> map Exn.release);
    (*A name that several sites would bind, as two instances by one name do, is bound by the
      newest of them; the copies of the others have no name (7.4).  Where the name without the
      theory means what the site has bound for the same copies in an earlier theory, that stays,
      and no other site takes the name*)
    val name_of = Sign.full_name thy o #1;
    fun bound_before named name =
      let
        val current =
          Facts.intern (Global_Theory.facts_of thy)
            (Long_Name.implode (tl (Long_Name.explode name)));
      in
        (case (Symtab.lookup named current, Symtab.lookup named name) of
          (SOME (_, keys'), SOME (_, keys)) => subset (op aconv) (keys, keys')
        | _ => false)
      end;
    val results =
      #1 (fold (fn result as {steps, bound, site, notes} => fn (kept, claimed) =>
        if null bound then (result :: kept, claimed)
        else
          let
            val (dropped, free) =
              bound |> List.partition (fn b =>
                Symtab.defined claimed (name_of b) orelse
                  bound_before (#named site) (name_of b));
            val {name, theorem, kind, prefix, processed, passed, copies, made, templates, named} =
              site;
            val site' =
              {name = name, theorem = theorem, kind = kind, prefix = prefix,
               processed = processed, passed = passed, copies = copies, made = made,
               templates = templates, named = fold (Symtab.delete_safe o name_of) dropped named};
          in
            ({steps = steps, bound = free, site = site', notes = notes} :: kept,
             fold (Symtab.insert_set o name_of) bound claimed)
          end) (rev results0) ([], Symtab.empty));
    val calls = map (fn {site, steps, ...} => (site_text thy site, steps)) results;
    val made =
      results |> maps (fn {site = {kind, ...}: site, notes, ...} =>
        (case host_of kind of SOME C => map (pair C) notes | NONE => []));
    (*the Index entries of a name that a site binds: one under each key of its copies where the
      theorem bound states the copy, up to the names of schematic variables, as what the inner
      attributes of a note have left may not*)
    fun index_name ({name = site, named, ...}: site) (fact as (_, copies)) theorems =
      let val name = name_of fact in
        fold2 (fn key => fn ((copy, _), (thm_name, th)) =>
            if Pattern.equiv thy (Thm.prop_of copy, Thm.prop_of th) then
              let val (u, prop) = dest_key key
              in Termtab.cons_list (prop, (site, u, thm_name)) end
            else I)
          (#2 (the (Symtab.lookup named name))) (copies ~~ Thm_Name.make_list (name, theorems))
      end;
    (*the round is stored, its declarations take effect, and then its copies, or what their
      inner attributes have left, are bound; the notes made for the hosts go in after them and
      are left to the next round here, whose steps reach the levels of an open block*)
    val (left, thy0) =
      thy
      |> map_data (fn (handlers, tables, sites, order) =>
          (handlers, tables,
            fold (fn {site, ...} => Symtab.update (#name site, site)) results sites, order))
      |> Groups.put taken
      |> Context.Theory |> apply_steps calls ||> Context.the_theory;
    val thy' =
      thy0
      |> fold2 (fn {site, bound, ...} => fn left' =>
          not (null bound) ?
            (fold (fn fact as (binding, copies) =>
                let val theorems = bound_theorems left' copies in
                  Global_Theory.note_thms "" ((binding, []), [(theorems, [])]) #> #2
                  #> Index.map (index_name site fact theorems)
                end) bound
             #> record_prefixes site)) results left
      |> add_notes made;
  in
    if null made andalso number_of_groups taken = number_of_groups (Groups.get thy)
    then (calls, thy')
    else complete_sites thy' |>> append calls
  end;

(*the named copies are bound by the naming of the theory, whatever target the call comes from*)
fun complete_theory thy = complete_sites (Sign.local_path thy) ||> Sign.restore_naming thy;

(*the long name of the theory at whose beginning the sites have been caught up*)
structure Completed = Theory_Data
(
  type T = string;
  val empty = "";
  fun merge _ = "";
);

(*Where a theory begins on several parents, one may have notes that a site of another has not
  been through: they are caught up there (5.3, "kept complete"); stock locales do nothing
  here.  A theory on one parent has no note waiting.  Where no note waits nothing is done here:
  the groups that the merge has brought without a note are recorded by the next completion
  (process).  Once for a theory: only the merge leaves a site waiting, and what adds a note or a
  site later completes the sites in the same step; so where Theory.at_begin asks again, the
  answer is one look-up*)
val _ =
  Theory.setup (Theory.at_begin (fn thy =>
    let val name = Context.theory_long_name thy in
      if length (Theory.parents_of thy) < 2 orelse Completed.get thy = name then NONE
      else
        thy
        |> exists (fn site => #waits (waiting thy (the_site thy site))) (site_names thy) ?
            (#2 o complete_theory)
        |> Completed.put name
        |> SOME
    end));


(* the block imports into its own structure variable *)

(*What the concept's own structure variable holds of the rules of each concept, as a site holds
  its copies, so that a deletion reaches them: by the concept, then by the key of the copy*)
structure Own_Copies = Theory_Data
(
  type T = site_copy Termtab.table Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.join (K (Termtab.join (K merge_copies)));
);

fun copies_at_own thy C =
  held_copies thy (the_default Termtab.empty (Symtab.lookup (Own_Copies.get thy) C));

(*C ?S ==> C ?S, as the theorem of a view*)
fun own_place thy C : place =
  let
    val S = Var (("\<S>", 0), Logic.varifyT_global (#scheme (Concept_Type.the_info thy C)));
    val theorem =
      Thm.trivial (Thm.global_cterm_of thy (HOLogic.mk_Trueprop (Concept_Type.holds C S)));
  in {theorem = theorem, view = true, ambient = NONE} end;

(*the place, as the line under an error names it (10.2)*)
fun own_text thy C ctxt =
  "concept " ^ quote (Proof_Context.extern_type ctxt C) ^
    Position.here (entry_pos (Sign.type_space thy) C) ^ " itself";

(*The copies of the own notes that a command has recorded, at the concept's own structure
  variable, for the tools that use a rule as it is (5.3, "the block imports into its own
  structure variable"): at each concept one call, with no site, of its notes that have a
  declaration whose handler does something there and that an equation needing no context may
  rewrite (Concept_Type.has_concept_equation_redex); each declaration by the handler that it has
  there.  The copies are made as for a call in a proof, without the inner attributes of the notes,
  which act at sites and in proofs only.  No note, no name.  It gives the steps of the calls,
  which it has declared in the theory, for the levels of an open block*)
fun import_at_own (notes: (string * note) list) thy =
  let
    fun taken ({rule, sources, ...}: note) =
      exists (is_some o handler_at_own thy) sources andalso
      Concept_Type.has_concept_equation_redex thy (Thm.prop_of rule);
    fun without_inner ({id, rule, sources, through_body, binding, marked, states, origin, ...}:
        note) : note =
      {id = id, rule = rule, sources = sources, through_body = through_body, binding = binding,
       marked = marked, inner = [], states = states, origin = origin};
    val by_concept =
      fold (fn (C, note) => taken note ? AList.map_default (op =) (C, []) (cons note)) notes []
      |> rev |> map (apsnd rev);
    fun call (C, notes') =
      let
        val parts as {prepared, ...} = prepare_parts thy [] (own_place thy C);
        val fact = Lazy.value (#fact prepared);
        val {steps, copies, ...} =
          import_notes thy
           {prepared = prepared, make = proof_copy parts,
            holds = #holds parts, handler = handler_at_own thy,
            todo = map (fn note => (C, #term prepared, fact, without_inner note)) notes',
            concepts = [C],
            kind = Own_Structure, name = "", prefix = NONE, prefixes = [],
            stored_facts = Global_Theory.facts_of thy,
            full_name = Sign.full_name thy, named = Symtab.empty,
            copies = the_default Termtab.empty (Symtab.lookup (Own_Copies.get thy) C),
            made = Termtab.empty, templates = Templates.empty};
      in ((own_text thy C, steps), (C, copies)) end;
    val (calls, held) = split_list (map call by_concept);
  in
    if null calls then ([], thy)
    else
      (calls,
        thy
        |> Own_Copies.map (fold Symtab.update held)
        |> Context.theory_map (#2 o apply_steps calls))
  end;

(*after a command has recorded notes: their copies at the concept's own structure variable,
  then every site completed; what both declare reaches the levels of an open block, where what
  inner attributes leave is not bound*)
fun complete_recorded notes lthy =
  let
    val (calls, lthy') =
      lthy |> Local_Theory.background_theory_result (fn thy =>
        let val (own_calls, thy') = import_at_own notes thy
        in complete_theory thy' |>> append own_calls end);
  in
    lthy' |> exists (not o null o #2) calls ?
      Local_Theory.map_contexts (K (Context.proof_map (#2 o apply_steps calls)))
  end;

val complete = complete_recorded [];

fun add_site (site: site) =
  map_data (fn (handlers, tables, sites, order) =>
    (handlers, tables, Symtab.update (#name site, site) sites,
      order |> not (Symtab.defined sites (#name site)) ? cons (#name site)));

fun new_site name kind prefix theorem : site =
  {name = name, theorem = Thm.trim_context theorem, kind = kind, prefix = prefix,
   processed = Idtab.empty, passed = Idtab.empty, copies = Termtab.empty, made = Termtab.empty,
   templates = Templates.empty, named = Symtab.empty};



(** what brings a call **)

(* an instance is declared *)

(*The user's simp rewrites a field or a source, or the declaration kept an equation of
  rewrites. A member without a constant follows the member it continues.*)
fun is_site thy ({name, has_rewrites, ...}: Concept_Instance.declared) =
  has_rewrites orelse
  (case Concept_Type.get_member thy name of
    SOME {head = Concept_Type.Continued c, ...} => is_some (get_site thy c)
  | _ => Concept_Type.rewritten_by_simp thy name);

(*The theorem of the site of an instance in the concept C, concept t ==> D t, and the premise of
  C on the first argument of t, the structure of the block, in the variables of the theorem.
  That variable is named S, as the copies show it where the rule has no S*)
fun body_theorem thy C rule =
  let
    val ctxt = Proof_Context.init_global thy;
    val (xi, T) = dest_Var (hd (#2 (strip_comb (structure_of thy (Thm.concl_of rule)))));
    val S = Var (("S", Thm.maxidx_of rule + 1), T);
    val rule' = Thm.instantiate (TVars.empty, Vars.make [((xi, T), Thm.cterm_of ctxt S)]) rule;
  in
    (case
      Drule.zero_var_indexes_list
        [rule', Drule.mk_term (Thm.cterm_of ctxt (HOLogic.mk_Trueprop (Concept_Package.holds C S)))]
     of
      [th, tm] => (th, Thm.term_of (Drule.dest_term tm))
    | _ => raise Match)
  end;

(*An instance that is an import site is one from its declaration on, every kind alike (with or
  without parameters, conditions, polymorphic, in a concept), and is completed in the same
  command.  The theorem of the site is the rule of the context of the instance, without the
  premise concept t where the hidden field of t is True (zone C), its variables schematic
  again.  An instance in a concept is a site of the kind Body: what it declares goes into the
  notes of its concept*)
fun instance_declared (declared as {name, binding, ...}: Concept_Instance.declared) lthy =
  let val thy = Proof_Context.theory_of lthy in
    if not (is_site thy declared) then lthy
    else
      let
        val rule =
          Drule.export_without_context_open (#rule (Concept_Instance.instance_elements thy name));
        val prefix = Binding.path_of binding @ [(Binding.name_of binding, true)];
        val site =
          (case Concept_Instance.host_concept thy name of
            NONE => new_site name Global_Instance prefix rule
          | SOME C =>
              let val (theorem, ambient) = body_theorem thy C rule
              in new_site name (Body (C, ambient)) prefix theorem end);
      in lthy |> Local_Theory.background_theory (add_site site) |> complete end
  end;

val _ =
  Theory.setup (Context.theory_map (Concept_Instance.Declared.add 0 instance_declared));


(* the notes that a concept gets *)

(*concept_export marks the rules of the facts a concept stores: the attribute itself does
  nothing.  The attributes written inside it act at the copies (2 of
  CONCEPT_EXPORT_INNER_ATTRIBUTES_PLAN.md); here each is checked and applied once to the free
  dummy theorem: what it reads stays in the mark's tokens, which the application of the mark
  closes (in a block, partial evaluation; at theory level, rule 10); what it gives is not
  looked at*)
val export_name = Sign.full_name \<^theory> \<^binding>\<open>concept_export\<close>;

fun read_inner context src =
  ignore (Attrib.attribute_cmd (Context.proof_of context) src (context, Drule.free_dummy_thm));

val _ =
  Theory.setup
    (Attrib.setup \<^binding>\<open>concept_export\<close>
      (Scan.peek (fn context => Parse.opt_attribs >> List.app (read_inner context)) >>
        K (Thm.declaration_attribute (K I)))
      "A lemma with attribute [concept_export [attributes]] instructs the concept system to \
      \instantiate the lemma on the concept instances that need instantiations, apply the \
      \attributes to the result, and bind it to the name <instance>.<lemma>. A concept instance \
      \typically does not need an instantiation because the lemma should generally cover the \
      \instances. Example: a lemma about `monoid.mult ?S ?x ?y` covers an instance about \
      \`monoid.mult (group.monoid S) x y`. An exception is that an instance can declare \
      \transparent component definitions like `mult = a_const`, in which case \
      \`monoid.mult ?S ?x ?y` doesn't cover `a_const x y`, and this is where an instantiation \
      \is required to transform the original lemma about `monoid.mult ?S` into `a_const`.");

fun is_export (source: Token.src) = #1 (Token.name_of_src source) = export_name;

(*the attributes written inside a mark, as an application of the mark has read them*)
fun inner_of ctxt mark = Token.read ctxt Parse.opt_attribs mark;

(*The name of the fact of a theorem th of the concept C as it is stored: its binding; where that
  is empty, as in a later declare, the last segment of the name that the theorem has.  Of a fact
  that is not marked, the latter only where that name is the name of the fact declared: it means
  a fact with this theorem, all of whose theorems are among ths, those declared together, and
  lies directly below the theory or C.  So not for declare foo(2); nor for a rule that the
  package adds for an assumption of a header, or that of_concept or xOF has made, which have the
  name of another; nor for the copy at a view, add.foo, whose last segment names another fact*)
fun fact_binding thy C {marked} (b, ths) th =
  let
    val same = Thm.equiv_thm thy;
    fun names_fact name =
      (Long_Name.count name = 2 orelse
        member (op =) (Concept_Package.recorded_prefixes thy C) (Long_Name.qualifier name)) andalso
      (case Facts.lookup (Context.Theory thy) (Global_Theory.facts_of thy) name of
        SOME {thms, ...} =>
          member same thms th andalso subset same (remove same th thms, ths)
      | NONE => false);
  in
    if not (Binding.is_empty b) then SOME (Binding.reset_pos b)
    else
      (case try Thm.the_name_hint th of
        SOME (name, _) =>
          if marked orelse names_fact name
          then SOME (Binding.name (Long_Name.base_name name)) else NONE
      | NONE => NONE)
  end;

(*an own note of C; binding: the name of its fact; marked: by concept_export, only with a name;
  inner, states: see note*)
fun own_note C rule binding marked sources inner states =
  (C,
    trim_note
     {id = Own (serial ()), rule = rule, sources = sources, through_body = false,
      binding = binding, marked = marked andalso is_some binding, inner = inner, states = states,
      origin = NONE});

(*a theorem with the tag of forward_format with its first concept premise in front, where the
  export of a block put the premise of the block before in_forward_format moved it: a note so has
  the form of the theorem without the attribute (3.3); any other theorem as it is*)
fun first_concept_premise_in_front thy th =
  let
    val i = if Rule_Cases.is_forward_format th then concept_premise thy th - 1 else ~1;
  in if i > 0 then premise_in_front i th |> Concept_Package.save_hint th else th end;

(*The theorems of facts as they are stored that have a declaration or the mark concept_export,
  each with its fact (binding and theorems), its declarations and marks, and its note, if it is
  one: a note of the concept of its first premise (first_note_concept), with the attributes
  written inside the marks; of a theorem with the tag of forward_format, with its first concept
  premise in front*)
fun theorems_of_facts thy (facts: Attrib.fact list) =
  facts |> maps (fn ((b, sources), args) =>
    let val fact = (b, maps #1 args) in
      args |> maps (fn (ths, sources') =>
        let
          val (marks, declarations) = List.partition is_export (sources @ sources');
          val marked = not (null marks);
          val inner = if marked then maps (inner_of (Proof_Context.init_global thy)) marks else [];
        in
          if not marked andalso null declarations then []
          else
            ths |> map (fn th =>
              let val noted = first_concept_premise_in_front thy th in
                (fact, sources @ sources', th,
                  first_note_concept thy noted
                  |> Option.map (fn C =>
                    own_note C noted (fact_binding thy C {marked = marked} fact th) marked
                      declarations inner (not (Binding.is_empty b))))
              end)
        end)
    end);

fun notes_of_facts thy facts = map_filter #4 (theorems_of_facts thy facts);


(* a concept is declared *)

(*the attributes that the package attaches, checked in its own context*)
val simp_src = Attrib.check_src \<^context> (Token.make_src ("simp", Position.none) []);
val extract_src =
  Attrib.check_src \<^context> (Token.make_src ("extract_concepts", Position.none) []);

(*Its views with a qualifier are sites; that of the major parent is none.
  The assumptions of its header that have a declaration are notes of it, by the names written in
  the header, without the segment of the concept that their facts have, and so are the simp
  rules that the package has added for assumptions of the header: those the package has
  declared, here they are notes only.  The notes have their copies at its own structure
  variable.  It runs after the reasoner has put the rules of the views*)
fun concept_declared C thy =
  let
    val simp = simp_src;
    val assumes =
      Concept_Package.header_assumes thy C
      |> (map o apfst o apfst) (Binding.name o Binding.name_of);
    val notes =
      notes_of_facts thy
        (assumes @ [(Binding.empty_atts, [(Concept_Package.header_rules thy C, [simp])])]);
  in
    thy
    |> add_notes notes
    |> import_at_own notes |> #2
    |> fold (fn {kind, rule, ...}: Concept_Package.component =>
        (case kind of
          Concept_Package.View (v, _) =>
            if is_some (Concept_Type.major_view thy v) then I
            else
              add_site
                (new_site v (View C)
                  [(Long_Name.base_name C, true), (Long_Name.base_name v, true)] rule)
        | _ => I)) (#components (Concept_Package.the_concept thy C))
    |> complete_theory |> #2
  end;

val _ = Theory.setup (Context.theory_map (Concept_Package.Declared.add 10 concept_declared));


(* the notes that a deletion takes back *)

(*A rule written in a theory with its one concept premise C ?x moved to the front, and C
  (5.3, "the rules written in a theory"): what it consumes counts the moved premise as xOF
  counts a premise put in front, its other tags and its name stay.  None for a rule with no
  concept premise or with several, or whose concept premise gives no note (note_concept)*)
fun concept_premise_in_front thy th =
  let val prems = Thm.prems_of th in
    (case filter (Concept_Reasoner.is_concept_premise thy o #2) (map_index I prems) of
      [(i, prem)] =>
        (case note_concept thy prem of
          SOME C =>
            SOME (C, if i = 0 then th else premise_in_front i th |> Concept_Package.save_hint th)
        | NONE => NONE)
    | _ => NONE)
  end;

(*a rule as its note has it: with its concept premise in front where that gives one; with the tag
  of forward_format, its first*)
fun as_noted thy th =
  (case concept_premise_in_front thy th of
    SOME (_, r) => r
  | NONE => first_concept_premise_in_front thy th);

(*The own notes that a deletion, written in a theory or in the context of a concept, takes
  back: in the first concept among those of its concept premises that has one, the own notes
  that the tool of the deletion knows by a proposition of its rule, taken with its concept
  premise in front where that gives one; of each proposition of a note the latest.  No shape is
  asked of the rule*)
fun deleted_notes thy ctxt ({known_by, ...}: handler) th =
  let
    val props = known_by ctxt (as_noted thy th);
    val concepts =
      Thm.prems_of th
      |> map_filter (fn prem =>
        if Concept_Reasoner.is_concept_premise thy prem then Option.map #1 (dest_fact thy prem)
        else NONE)
      |> distinct (op =);
    fun known ({rule, origin, ...}: note) =
      is_none origin andalso exists (member (op aconv) props) (known_by ctxt rule);
    fun latest C =
      fold (fn note as {rule, ...}: note =>
          known note ? AList.update (op aconv) (Thm.full_prop_of rule, note))
        (notes_of thy C) []
      |> rev |> map #2;
  in
    concepts |> get_first (fn C => (case latest C of [] => NONE | notes => SOME (C, notes)))
  end;

(*the notes of the deletions among the declarations of a theorem: for each that has a handler,
  a note of every rule that it takes back, with that deletion alone*)
fun deletion_notes thy th sources =
  let val ctxt = Proof_Context.init_global thy in
    sources |> maps (fn source =>
      (case (is_deletion source, get_handler thy source) of
        (true, SOME handler) =>
          (case deleted_notes thy ctxt handler th of
            SOME (C, notes) =>
              map (fn {rule, ...}: note => own_note C rule NONE false [source] [] false) notes
          | NONE => [])
      | _ => []))
  end;


(* a theory states rules *)

(*whether the variable of the first premise of a rule is in the part that a tool matches:
  where it is not, no site needs the declaration on its copy*)
fun in_part ctxt part rule =
  #1 (marked_parts part ctxt rule)
  |> exists (Term.exists_subterm (fn Var ((x, 0), _) => x = structure_marker | _ => false));

(*an addition that a concept has already: of the own notes of the proposition of the rule, the
  last declaration that is a deletion or of this attribute is this addition.  So a deletion by
  any attribute, rule del after intro, iff del after simp, ends it*)
fun added_already thy C rule source =
  let
    val prop = Thm.full_prop_of rule;
    val name = #1 (Token.name_of_src source);
    fun last_of ({rule = r, sources, origin, ...}: note) =
      if is_some origin orelse not (Thm.full_prop_of r aconv prop) then NONE
      else
        find_first (fn src => is_deletion src orelse #1 (Token.name_of_src src) = name)
          (rev sources);
  in
    (case get_first last_of (rev (notes_of thy C)) of
      SOME src => same_source (src, source)
    | NONE => false)
  end;

(*a theorem that is already an own note, as it is, of the concept of its first premise, and that
  concept: the block has settled it, whatever other concept premises the rule has (3.7); with the
  tag of forward_format, as its note has it*)
fun note_already thy th =
  let val th' = first_concept_premise_in_front thy th in
    (case first_note_concept thy th' of
      SOME C =>
        if notes_of thy C |> exists (fn {rule, origin, ...}: note =>
          is_none origin andalso Thm.full_prop_of rule aconv Thm.full_prop_of th')
        then SOME (C, th') else NONE
    | NONE => NONE)
  end;

(*The notes of one theorem written in a theory, or stored as it is by a block that has no note of
  it (3.3), with its fact (binding and theorems) and its declarations and marks concept_export: a
  deletion, a note of each rule that it takes back; the additions and the mark, a note of the rule
  with its concept premise in front, or, where it is an own note already, of the rule as it is
  (note_already), with the name of its fact, the mark, and the additions that a copy can take and
  that the concept does not have already, every addition where the note is marked, and the
  attributes written inside the marks.  The notes, and the theory with them*)
fun theorem_notes fact sources th thy =
  let
    val ctxt = Proof_Context.init_global thy;
    val (marks, declarations) = List.partition is_export sources;
    val inner = maps (inner_of ctxt) marks;
    val additions = filter_out is_deletion declarations;
    val taken_back = deletion_notes thy th declarations;
    val thy' = add_notes taken_back thy;
    val placed =
      (case concept_premise_in_front thy' th of
        NONE => note_already thy' th
      | placed => placed);
    val added =
      (case placed of
        SOME (C, rule) =>
          let
            val binding = fact_binding thy' C {marked = not (null marks)} fact th;
            val marked = not (null marks) andalso is_some binding;
            (*a marked note keeps every addition, as in the block: the site gives it them
              whatever the criterion says*)
            val kept =
              if marked then additions
              else
                additions |> filter (fn source =>
                  (case get_handler thy source of
                    SOME (handler: handler) =>
                      in_part ctxt (#part handler) rule andalso
                      not (added_already thy' C rule source)
                  | NONE => false));
          in
            if null kept andalso not marked andalso null inner then []
            else [own_note C rule binding marked kept inner (not (Binding.is_empty (#1 fact)))]
          end
      | NONE => []);
  in (taken_back @ added, add_notes added thy') end;

(*At the hook of the theory target: the notes of the theorems that a theory states, as it stores
  them, for their declarations that have a handler and for the mark concept_export (5.3, "the
  rules written in a theory"); then their copies at the concept's own structure variable, and
  every site is completed, in the same command.  The mark as the store has read it, the other
  sources as written*)
fun theory_noted {kind = _, facts, stored, read} lthy =
  let
    val thy = Proof_Context.theory_of lthy;
    fun counted source = is_export source orelse is_some (get_handler thy source);
    fun as_read source source' = if is_export source then source' else source;
    val facts' =
      map2 (fn ((b, sources), args) => fn ((_, sources'), args') =>
          ((b, map2 as_read sources sources'),
            map2 (fn (ths, srcs) => fn (_, srcs') => (ths, map2 as_read srcs srcs')) args args'))
        facts read;
    val items =
      Concept_Package.as_stored facts' stored |> maps (fn ((b, sources), args) =>
        args |> map_filter (fn (ths, sources') =>
          (case filter counted (sources @ sources') of
            [] => NONE
          | counted' => SOME ((b, maps #1 args), ths, counted'))));
    fun item_notes (fact, ths, sources) =
      fold (fn th => fn (notes, thy') =>
        theorem_notes fact sources (Thm.transfer thy' th) thy' |>> append notes) ths;
  in
    if null items then lthy
    else
      (case
        Local_Theory.background_theory_result (fn thy' => fold item_notes items ([], thy')) lthy
       of
        ([], lthy') => lthy'
      | (notes, lthy') => complete_recorded notes lthy')
  end;

val _ = Theory.setup (Context.theory_map (Generic_Target.Theory_Noted.add 0 theory_noted));


(* a concept notes facts *)

(*The notes of the facts that a block stores.  A theorem that is a note: a deletion among its
  declarations takes back the own notes that its tool knows as the same rule, as in a theory
  (deletion_notes), those of the facts before it included, and the note is itself the deletion
  note of its own proposition; the notes taken back come before it, so that at a site it acts
  last on what they share, as in the theory.  A theorem that is no note, stored as it is: the
  notes of a theorem written in a theory (theorem_notes, 3.3).  Then their copies at the
  concept's own structure variable, and every site is completed, in the same command*)
fun noted ({facts, ...}: Concept_Package.noted) lthy =
  let
    fun theorem_notes' (fact, sources, th, note) thy =
      let val th' = Thm.transfer thy th in
        (case note of
          SOME own =>
            let
              val notes =
                filter_out (fn (_, {rule, ...}: note) => Thm.eq_thm_prop (rule, #rule (#2 own)))
                  (deletion_notes thy th' sources) @ [own];
            in (notes, add_notes notes thy) end
        | NONE => theorem_notes fact sources th' thy)
      end;
  in
    (case theorems_of_facts (Proof_Context.theory_of lthy) facts of
      [] => lthy
    | theorems =>
        (case
          Local_Theory.background_theory_result (fold_map theorem_notes' theorems #>> flat) lthy
         of
          ([], lthy') => lthy'
        | (notes, lthy') => complete_recorded notes lthy'))
  end;

val _ = Theory.setup (Context.theory_map (Concept_Package.Noted.add 0 noted));




(** of_concept **)

(*whether the copies of a site are under its premise*)
fun under_premise theorem = Thm.nprems_of theorem > 0;

(*Where a concept fact, of the proposition fact, fills premise i of a rule, a concept on a
  variable: the concept A of the premise, the concept D of the fact, and the structure term of A
  that the lookup chain of the fact gives*)
fun filled_by thy i rule fact =
  (case (dest_fact thy (Thm.prem_of rule i), dest_fact thy (Logic.strip_imp_concl fact)) of
    (SOME (A, Var _), SOME (D, t)) =>
      find_first (fn (A', _, _) => A' = A) (group_terms thy (D, t))
      |> Option.map (fn (_, u, _) => (A, D, u))
  | _ => NONE);

(*The name of the copy of a rule that a concept fact, of the proposition fact, means at a site
  that has it by a name, the rule taken as its note has it: a copy of the rule on one of the
  structure terms that the concept fact of the site gives for its concept along parent edges,
  also one that came through a view with a qualifier.  A copy without the premise of its site,
  where the fact has no premise and its structure term is an instance of that of the copy; a copy
  under the premise of its site, where the fact is the theorem of the site, its type variables
  schematic: one that came through an instance in a concept has the premise of that instance and
  does not count.  Of several, those of a site of the concept of the fact, and of these the one
  whose structure term is an instance of the others; none where there is no such one*)
fun name_of_copy thy rule fact =
  let val rule = as_noted thy rule in
    (case Termtab.lookup (Index.get thy) (Thm.prop_of rule) of
      SOME candidates =>
        (*the concept premise of a note is its first premise*)
        (case filled_by thy 1 rule fact of
          NONE => NONE
        | SOME (A, D, u) =>
            let
              (*a copy that the fact means is on a term of which u is an instance: that is
                matched first, as it rules out most sites at little cost*)
              val fits =
                candidates
                |> filter (fn (_, u', _) => Pattern.matches thy (u', u))
                |> map_filter (fn (name, u', thm_name) =>
                  let
                    val theorem = Thm.transfer thy (#theorem (the_site thy name));
                    val (D', t') = the (dest_fact thy (Thm.concl_of theorem));
                    val on_given =
                      Concept_Package.along_parent_edges_to thy A (D', t')
                      |> exists (fn (A', u'', _) =>
                        A' = A andalso Concept_Reasoner.canonical u'' aconv u');
                    val meant =
                      if under_premise theorem
                      then Pattern.equiv thy (fact, Thm.prop_of theorem)
                      else Logic.count_prems fact = 0;
                  in if on_given andalso meant then SOME (D', u', thm_name) else NONE end);
              val nearest =
                (case filter (fn (D', _, _) => D' = D) fits of
                  [] => fits
                | of_concept => of_concept);
            in
              nearest |> find_first (fn (_, u', _) =>
                forall (fn (_, u'', _) => Pattern.matches thy (u'', u')) nearest)
              |> Option.map #3
            end)
    | NONE => NONE)
  end;

(*The copy of a rule at a concept fact that fills its concept premise i, for of_concept and
  xOF: the copy made now, by the function that makes every copy, never one that a site holds; it
  is not judged.  None where the fact does not fill the premise.  fact: in HHF normal form.  The
  rule may come with hypotheses*)
fun made_at ctxt i rule fact =
  let
    val parts = proof_parts ctxt [rule] fact;
    val {term, fact = fact', ...} = #prepared parts;
  in Option.map #copy (proof_copy parts i (term, false, fact') [] rule) end;

(*the same; where the fact does not fill the premise, the approved text where it applies (first:
  in the words of of_concept)*)
fun copy_at ctxt first pos i rule fact =
  let
    (*of_concept proves P as it is written, perhaps with outer quantifiers*)
    val fact = Raw_Simplifier.norm_hhf ctxt fact;
  in
    (case made_at ctxt i rule fact of
      NONE => (Concept_Package.refuse_fill ctxt first pos i rule fact; NONE)
    | copy => copy)
  end;

(*premise i of rule discharged by the theorem fact, where the copy function makes nothing: where
  fact states the premise, by composition, its conditions kept as premises in the place of
  premise i (as Proof_Context.fact_tac closes a goal); else, as OF, by resolution with its
  conclusion.  The case tags kept as xOF keeps them*)
fun discharged ctxt i rule fact =
  let
    val conditions = Thm.nprems_of fact - Logic.count_prems (Thm.prem_of rule i);
    val th =
      Drule.comp_no_flatten (fact, conditions) i rule
      handle THM _ => Raw_Simplifier.norm_hhf ctxt fact RSN (i, rule);
  in Rule_Attributes.keep_cases ctxt rule [(i, Thm.nprems_of th - Thm.nprems_of rule)] th end;

(*r[of_concept "P"] for a theorem of P, and r[of_concept _] for the fact of premise_fact: the copy
  at its first concept premise, else the premise discharged by the theorem*)
fun of_concept_copy ctxt pos fact rule =
  let
    val i = concept_premise (Proof_Context.theory_of ctxt) rule;
    val _ = i > 0 orelse Concept_Package.no_concept_premise ctxt rule;
  in
    (case copy_at ctxt {first = true} pos i rule fact of
      SOME th => th
    | NONE => discharged ctxt i rule fact)
  end;

(*A proof text has used the copy of a rule at the concept fact that fills its premise i.  It is
  recorded where the tools would not find the copy: not one that has a name at a site, or that
  says nothing new.  Only for the first concept premise of a rule that the text names, perhaps
  instantiated, on a structure that is no variable; not where a proof is tried out of sight.  Not
  is_really_visible: the facts after simp add: and the like are evaluated once, and not really.
  rule: as it is given to the attribute; its first concept premise, on a variable, and the name of
  the copy are read from it, as xOF may instantiate that variable by filling another premise first.
  Where an attribute before of_concept has instantiated that variable and kept the name of the
  rule, they are read from the rule that the text names.  filled: as it is where the fact fills
  its premise i*)
fun record_use ctxt {rule, filled, i, fact} copy =
  let
    val thy = Proof_Context.theory_of ctxt;
    val fact = Raw_Simplifier.norm_hhf ctxt fact;  (*as copy_at reads it*)
    val prop = Thm.prop_of fact;
    val name = Concept_Package.name_hint rule;
    val j = concept_premise thy rule;
    (*the rule that the text names, where rule is an instance of it*)
    fun named () =
      (case try (Global_Theory.get_thm_name thy) (name, Position.none) of
        SOME general =>
          if Pattern.matches thy (apply2 Thm.prop_of (general, rule)) then SOME general else NONE
      | NONE => NONE);
    (*with the named rule where the premise is read from it*)
    val given =
      if Config.get ctxt Concept_Import_Cache.enabled andalso
        Context_Position.is_visible ctxt andalso
        j > 0 andalso i > 0 andalso i = concept_premise thy filled
      then
        (case filled_by thy j rule prop of
          SOME found => SOME (found, NONE)
        | NONE =>
            named () |> Option.mapPartial (fn general =>
              if concept_premise thy general = j
              then Option.map (rpair (SOME general)) (filled_by thy j general prop)
              else NONE))
      else NONE;
  in
    (case given of
      SOME ((A, _, u), general) =>
        if not (Concept_Type.skeleton_is_variable thy u) andalso
          says_something_new ctxt {general = filled, copy = copy, fact = fact} andalso
          is_none (name_of_copy thy (the_default rule general) prop) andalso
          (is_some general orelse is_some (named ()))
        then
          Concept_Import_Cache.record_use ctxt
            {rule = name, concept = A, term = Concept_Type.selector_form ctxt u}
        else ()
    | NONE => ())
  end;

(*The concept fact that r[of_concept _] tries first for the first concept premise of r, whose
  concept is C (5.3, "sites and triggers"): in the block of a concept its assumption.  In the
  context of an instance with the term t: where C is concept, concept t, which the context
  assumes, or the type layer gives where the hidden field of t is True; else D t, by the rule of
  the instance and the condition that the context assumes, not by the name of a fact, which a
  fact of the proof may shadow.  None elsewhere*)
fun own_fact ctxt C =
  let val thy = Proof_Context.theory_of ctxt in
    (case Concept_Package.place_of ctxt of
      Concept_Package.In_Concept A =>
        (case
          Assumption.all_prems_of ctxt |> find_first (fn th =>
            (case dest_fact thy (Thm.prop_of th) of SOME (A', Free _) => A' = A | _ => false))
         of
          SOME th => SOME th
        | NONE => raise Fail ("of_concept: no assumption of the block of " ^ A))
    | Concept_Package.In_Instance x =>
        let
          val base = Concept_Type.base_name thy;
          val {rule = instance_rule, ...} = Concept_Instance.instance_elements thy x;
          val given =
            (case Thm.prems_of instance_rule of
              [] => instance_rule
            | A :: _ =>
                Thm.implies_elim instance_rule
                  (the (find_first (fn th => Thm.prop_of th aconv A)
                    (Assumption.all_prems_of ctxt))));
          val t = structure_of thy (Thm.prop_of given);
          fun assumed () =
            Assumption.all_prems_of ctxt |> find_first (fn th =>
              (case dest_fact thy (Thm.prop_of th) of
                SOME (C', u) => C' = base andalso u aconv t
              | NONE => false));
        in
          if C <> base then SOME given
          else
            (case assumed () of
              NONE => Concept_Type.concept_holds ctxt t
            | assumed => assumed)
        end
    | Concept_Package.Outside => NONE)
  end;

(*r[of_concept _] by the fact of the block or of the instance context (10.5 step 1), made from
  the theory and that fact, so the same theorem at every place in the block: the copy where the
  fact fills the first concept premise, number i, else where what it gives along parent edges
  and views does, fewer rules first; else what OF gives.  The concept of the premise is read
  once, from its conclusion.  With the fact used; none where nothing fills the premise, and
  outside*)
fun by_own_fact ctxt i rule =
  let
    val thy = Proof_Context.theory_of ctxt;
    val C = #1 (the (dest_fact thy (Logic.strip_assums_concl (Thm.prem_of rule i))));
  in
    own_fact ctxt C |> Option.mapPartial (fn fact =>
      let
        val fact' = Raw_Simplifier.norm_hhf ctxt fact;
        fun made th = Option.map (pair th) (made_at ctxt i rule th);
        fun given () =
          Concept_Fact.given_facts thy C [fact']
          |> Seq.filter (fn th => not (Thm.eq_thm_prop (th, fact')))
          |> Seq.map_filter made |> Seq.pull |> Option.map #1;
      in
        (case made fact' of
          SOME res => SOME res
        | NONE =>
            (case given () of
              SOME res => SOME res
            | NONE => (SOME (fact, discharged ctxt i rule fact) handle THM _ => NONE)))
      end)
  end;

(*The fact that r[of_concept _] fills the first concept premise P of r, number i, with where the
  fact of the context does not fill it (10.5 step 2): P proved by concept_fact in the context, as
  the proof method proves a goal.  P with a schematic variable, in design B 8.2's order: by the
  tactic, P as it stands where the search leaves no condition, else the first values that a fact
  at hand gives; failing that, and for P without one, as r[of_concept "P"] proves P, with the
  conditions left and its texts.  The tactic says nothing at its goal limit: prove_prop tells the
  user, in the attribute's words (10.6).  Here are the three choices of 10.5: the conditions left
  (prove_prop), the first of several values (Seq.pull), P as it stands before the values (the
  order of the tactic)*)
fun premise_fact ctxt pos i rule =
  let
    val prem = Thm.transfer_cterm' ctxt (Thm.cprem_of rule i);
    fun proved () = Concept_Fact.prove_prop ctxt (Thm.term_of prem, pos);
    val tac =
      Concept_Fact.concept_fact_tac
        {instantiate = true, conditions = false, max_distance = NONE, warn_goal_limit = false}
        ctxt 1;
  in
    if Concept_Fact.has_schematic_fact (Proof_Context.theory_of ctxt) (Thm.term_of prem) then
      (case Seq.pull (tac (Goal.init prem)) of
        SOME (st, _) => Goal.conclude st
      | NONE => proved ())
    else proved ()
  end;

(*whether a rule is a copy that the instance of the context has by a name, at a site whose
  copies have no premise: a concept premise left in it is of another structure*)
fun is_own_copy ctxt rule =
  (case Concept_Package.place_of ctxt of
    Concept_Package.In_Instance x =>
      (case get_site (Proof_Context.theory_of ctxt) x of
        SOME {theorem, named, ...} =>
          not (under_premise theorem) andalso
            Symtab.defined named (#1 (Concept_Package.name_hint rule))
      | NONE => false)
  | _ => false);

val _ =
  Theory.setup
    (Attrib.define_global \<^binding>\<open>of_concept\<close>
      (fn src =>
        Attrib.attribute_syntax
          (Scan.lift (Scan.option (Parse.underscore >> K NONE || Parse.embedded_input >> SOME))
            >> (fn arg =>
              Thm.rule_attribute [] (fn context => fn rule =>
                let
                  val ctxt = Context.proof_of context;
                  val i = concept_premise (Proof_Context.theory_of ctxt) rule;
                  (*a use of the rule: its copy at the fact*)
                  fun used fact =
                    tap (record_use ctxt {rule = rule, filled = rule, i = i, fact = fact});
                  fun copy pos fact = used fact (of_concept_copy ctxt pos fact rule);
                in
                  (case arg of
                    SOME (SOME source) =>
                      copy (Input.pos_of source)
                        (Concept_Fact.prove_proposition ctxt
                          (Syntax.implode_input source, Input.pos_of source))
                  (*r[of_concept _] (10.5).  A rule without a concept premise, or a copy that the
                    instance has by a name, is in the form of this context already; like every
                    copy that of_concept gives, it has no mark*)
                  | _ =>
                      let val pos = #2 (Token.name_of_src src) in
                        if i = 0 orelse is_own_copy ctxt rule
                        then Thm.untag_rule importedN rule
                        else
                          (case by_own_fact ctxt i rule of
                            SOME (fact, th) => used fact th
                          | NONE => copy pos (premise_fact ctxt pos i rule))
                      end)
                end))) src)
      "the copy of a rule of a concept at a concept fact" #> #2);

(** use_concept **)

(*What use_concept has done in a proof block.  groups: the groups taken, each a concept with
  its structure term and the way by which it is taken, with no site; read: the tables read, each
  a concept of the lookup chain of a fact with its structure term*)
structure Taken = Proof_Data
(
  type T = {groups: (string * term * way) list, read: (string * term) list};
  fun init _ = {groups = [], read = []};
);

fun same_group thy ((A, u), (A', u')) = A = A' andalso Pattern.equiv thy (u, u');

(*the sites of the theory that reach a group: each has the concept on the structure term of
  the group, or, where its copies are without a premise, on a term of which that one is an
  instance; with that term and whether it is the term of the group itself*)
fun sites_of_group thy (A, u) =
  let
    fun head t =
      (case Term.head_of (Concept_Type.below_major_views thy t) of Const (c, _) => c | _ => "");
    val c = head u;
  in
    if c = "" then []
    else
      site_names thy |> maps (fn name =>
        let
          val site = the_site thy name;
          val theorem = Thm.transfer thy (#theorem site);
        in
          (case dest_fact thy (Thm.concl_of theorem) of
            SOME (D', t') =>
              if head t' <> c then []
              else
                group_terms thy (D', t') |> map_filter (fn (A', u', _) =>
                  if A' <> A then NONE
                  else if Pattern.equiv thy (u', u) then SOME (site, u', true)
                  else if Pattern.matches thy (u', u) andalso not (under_premise theorem)
                  then SOME (site, u', false)
                  else NONE)
          | _ => [])
        end)
  end;

(*Whether a call in a proof leaves a note out because a site above has declared it (5.3, "the
  import in a proof", what is not taken, the second case): the site holds the copy of the note
  with every declaration of the note that a handler adds, the inner ones among them.  What the
  site has declared applies on the instance.  A declaration
  that the site has not made is one that its handler did not need there: judged with the
  parameters as variables (a copy that is no simp rule in that form may be one on the
  instance), one that is withheld or Unshown there, or one that the handler makes at no such
  site; such a note is taken.  A note with a deletion is taken, so that the deletion acts on what
  the call has declared before it; in a call with a name a marked note is taken, for its name.
  above: sites with their terms, see sites_of_group*)
fun declared_above thy named above ({id, rule, sources, inner, marked, origin, ...}: note) =
  let
    val handled = filter (is_some o get_handler thy) (sources @ inner);
    (*the key under which a site on the term u' holds the copy: for a note made at a site the
      term of its origin there, the variables of the note apart from those of u'*)
    fun key u' =
      (case origin of
        NONE => copy_key (u', Thm.prop_of rule)
      | SOME (original, landing) =>
          copy_key (landing_on thy (note_structure thy rule, landing) u', Thm.prop_of original));
  in
    not (exists is_deletion handled) andalso not (named andalso marked) andalso
    above |> exists (fn (site: site, u') =>
      (case Termtab.lookup (#copies site) (key u') of
        SOME {declarations, ...} =>
          (case AList.lookup (op =) declarations id of
            SOME added => length (filter (is_some o get_handler thy) added) = length handled
          | NONE => false)
      | NONE => false))
  end;

(*The rules of the concept of a fact, with those of its lookup chain, in a proof, to the end
  of the block (5.3, "the import in a proof"): one call, with no site.  Nothing for a
  structure term that is a variable, where the rules apply as they are; nor for a group that
  a site of the theory has on the term itself or that an earlier call in the proof has taken.
  Of the notes that come by the way of their group, those that a site above the term has
  declared are left out, see declared_above.  Every other note is taken, also one that has
  been through an instance in a concept (owner, 2026-12-06).  prefix: the name of the fact, under
  which copies are bound, see import_notes; pos: where the proposition is written.  It gives the
  bound copies, as Proof_Context.note_thms gives them*)
fun import_at (prefix, pos, fact) ctxt =
  let
    val thy = Proof_Context.theory_of ctxt;
    val {groups = taken, read} = Taken.get ctxt;
    (*the groups that wait, each with the sites above its term*)
    fun waiting (D, t) =
      (case Concept_Type.below_major_views thy t of
        Free _ => []
      | Var _ => []
      | _ =>
          group_terms thy (D, t) |> map_filter (fn (A, u, _) =>
            if member (same_group thy) read (A, u) then NONE
            else
              let val sites = sites_of_group thy (A, u) in
                if exists #3 sites then NONE
                else SOME ((A, u), map (fn (site, u', _) => (site, u')) sites)
              end));
  in
    (case Option.map waiting (dest_fact thy (Thm.concl_of fact)) of
      NONE => ([], ctxt)
    | SOME [] => ([], ctxt)
    | SOME waiting =>
        let
          val parts = proof_parts ctxt [] fact;
          val prepared = #prepared parts;
          fun above (A, u) = AList.lookup (same_group thy) waiting (A, #thaw prepared u);
          val groups =
            groups thy prepared |> filter (fn (A, u, _) => is_some (above (A, u)));
          (*of the ways by which the rules of one group come, the first, as at a site, also
            over the calls of the block; what a site above has declared is left out of the
            notes so taken, so that the way of a group does not depend on it*)
          val elsewhere = provided_elsewhere thy (#thaw prepared (#term prepared));
          val (by_way, new) =
            groups |> maps (fn (A, u, fact) =>
              notes_of thy A |> map (fn note => (A, u, fact, note)))
            |> filter_out (fn (A, _, _, note) => elsewhere (A, note))
            |> by_one_way thy
                {reader = "", held = taken, blocked = [], group_of = group_of thy prepared,
                 valid = valid_notes thy (Groups.get thy)};
          val todo =
            by_way |> filter_out (fn (A, u, _, note) =>
              declared_above thy (is_some prefix) (the (above (A, u))) note);
          val {steps, bound, ...} =
            import_notes thy
             {prepared = prepared, make = proof_copy parts,
              holds = #holds parts, handler = get_handler thy, todo = todo,
              concepts = map #1 groups, kind = No_Site, name = "",
              prefix = Option.map (fn b => [(Binding.name_of b, true)]) prefix, prefixes = [],
              (*as with have, a later fact hides an earlier one by the same name*)
              stored_facts = Facts.empty,
              full_name = Proof_Context.full_name ctxt, named = Symtab.empty,
              copies = Termtab.empty, made = Termtab.empty, templates = Templates.empty};
          fun into ctxt' =
            "the fact " ^ quote (one_line ctxt' (Thm.prop_of fact)) ^
              Position.here pos;
          val (left, ctxt') =
            Context.Proof ctxt |> apply_steps [(into, steps)] ||> Context.the_proof;
        in
          ctxt'
          |> fold_map (fn (binding, copies) =>
              Proof_Context.note_thms "" ((binding, []), [(bound_theorems (flat left) copies, [])]))
            bound
          ||> Taken.put {groups = taken @ new, read = read @ map #1 waiting}
        end)
  end;

(*The imports at facts that the context has, in their order: each exported to it, noted, and
  put through concept extraction.  What the attribute concept_intro has taken out of the copies
  is put into the lookup once, at the end, since the declarations note no fact*)
fun import_facts facts =
  fold_map import_at facts #>> flat ##> Concept_Reasoner.extract_concepts [];

(*the approved text*)
val use_syntax =
  Concept_Package.bad_syntax "use_concept"
   ["  use_concept \"group (G.sub H)\"",
    "  use_concept K: \"group (G.sub H)\"",
    "  use_concept K1: \"group (G.sub H)\" and K2: \"group (G.sub J)\"",
    "Every name is followed by exactly one proposition"];

(*have with the attribute extract_concepts, then the import at each fact that is proved.  The marks
  of the statement, which the context of its goal has between those of the block and those outside,
  also govern the text after it, to the end of the block*)
fun gen_use_concept have prep_att pos_of items state =
  let
    val extract = prep_att (Proof.context_of state) extract_src;
    val shows =
      items |> map (fn (b, prop) => ((the_default Binding.empty b, [extract]), [(prop, [])]));
    fun after_qed (result_ctxt, results) state' =
      let
        val facts =
          burrow (Proof_Context.export result_ctxt (Proof.context_of state')) results
          |> map the_single;
        val {block, outer, ...} = Proof_Context.marks_of (Proof.context_of state');
        val {outer = goal_marks, ...} = Proof_Context.marks_of result_ctxt;
        val marks = goal_marks |> take (length goal_marks - length outer) |> drop (length block);
      in
        state' |> Proof.map_context
          (import_facts
            (map2 (fn (b, prop) => fn fact => (b, pos_of prop, fact)) items facts) #> #2 #>
            fold (Variable.declare_term o #term) marks #>
            Proof_Context.store_marks (map (fn {term, pos, ...} => (term, pos)) marks))
      end;
    val (_, state') = have false NONE after_qed [] [] shows state;
  in state' end;

val use_concept = gen_use_concept Proof.have Attrib.attribute_cmd (K Position.none);
val use_concept_cmd = gen_use_concept Proof.have_cmd (K I) Syntax.read_input_pos;

val _ =
  let
    fun cut parser = Concept_Package.cut_with use_syntax parser;
    val ending = Scan.ahead (Parse.$$$ "and" || Parse.eof);
    val named =
      Parse.binding --| Parse.$$$ ":" -- cut Parse.prop --| cut ending
        >> (fn (b, prop) => [(SOME b, prop)]);
    val unnamed = Scan.repeat1 Parse.prop >> map (pair NONE);
    val item = named || unnamed;
    val statement =
      ((cut item ::: Scan.repeat (Parse.$$$ "and" |-- cut item)) --|
        cut (Scan.ahead Parse.eof)) >> flat;
  in
    Outer_Syntax.command \<^command_keyword>\<open>use_concept\<close>
      "prove a concept fact and import the rules of its concept, to the end of the block"
      (statement >> (Toplevel.proof o use_concept_cmd))
  end;



(** xOF **)

(*the copy of a rule at the concept fact that fills its premise i, which is a use of the rule as it
  was given*)
val _ =
  Theory.setup
    (Context.theory_map
      (Concept.Copy_Rule.add 0 (fn {context, rule, fact, i, pos} => fn filled =>
        (case copy_at context {first = false} pos i filled fact of
          SOME copy =>
            (record_use context {rule = rule, filled = filled, i = i, fact = fact} copy;
             raise Concept.Copy_Rule.Success copy)
        | NONE => filled))));


end;
